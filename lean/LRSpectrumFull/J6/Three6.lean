/- J(6), three big speeds, `m ≥ 66`. -/
import LRSpectrumFull.J6.W3

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

theorem w3_poly4 {n : ℝ} (n73 : 73 ≤ n) :
    0 < (4 * (n ^ 2 - 15 * n + 48) - 2 * ((n - 4) * (n - 3))) * (n - 6) * (n - 5)
      - 48 * (n - 4) * (n ^ 2 - 15 * n + 48) := by
  obtain ⟨u, hu, hn⟩ : ∃ u : ℝ, 0 ≤ u ∧ n = u + 73 := ⟨n - 73, by linarith, by ring⟩
  rw [hn]; ring_nf; positivity

theorem w3_polyA {n : ℝ} (n73 : 73 ≤ n) :
    0 < 12 * (n - 4) * (n ^ 2 - 15 * n + 48) - 8 * n * ((n - 7) * (n - 5)) := by
  obtain ⟨u, hu, hn⟩ : ∃ u : ℝ, 0 ≤ u ∧ n = u + 73 := ⟨n - 73, by linarith, by ring⟩
  rw [hn]; ring_nf; positivity

theorem w3_polyB {n : ℝ} (n73 : 73 ≤ n) :
    0 ≤ 4 * (n * ((n - 6) ^ 2 - 1)) - 48 * (n ^ 2 - 15 * n + 48) := by
  obtain ⟨u, hu, hn⟩ : ∃ u : ℝ, 0 ≤ u ∧ n = u + 73 := ⟨n - 73, by linarith, by ring⟩
  rw [hn]; ring_nf; positivity

theorem w3_cases (b0 b1 b2 : ℤ) (r0 : b0 = 0 ∨ b0 = 2 ∨ b0 = -1)
    (r1 : b1 = 0 ∨ b1 = 2 ∨ b1 = -1) (r2 : b2 = 0 ∨ b2 = 2 ∨ b2 = -1)
    (n01 : b0 ≠ b1) (n02 : b0 ≠ b2) (n12 : b1 ≠ b2) :
    (0 - b0 = 0 ∧ 1 - b1 = -1 ∧ -3 - b2 = -2) ∨
      (0 - b0 = 0 ∧ 1 - b1 = 2 ∧ -3 - b2 = -5) ∨
      (0 - b0 = -2 ∧ 1 - b1 = 1 ∧ -3 - b2 = -2) ∨
      (0 - b0 = -2 ∧ 1 - b1 = 2 ∧ -3 - b2 = -3) ∨
      (0 - b0 = 1 ∧ 1 - b1 = 1 ∧ -3 - b2 = -5) ∨
      (0 - b0 = 1 ∧ 1 - b1 = -1 ∧ -3 - b2 = -3) := by
  rcases r0 with h0 | h0 | h0 <;> rcases r1 with h1 | h1 | h1 <;> subst h0 h1 <;>
    first
    | exact absurd rfl n01
    | (rcases r2 with h2 | h2 | h2 <;> subst h2 <;>
        first
        | exact absurd rfl n02
        | exact absurd rfl n12
        | decide)

set_option maxHeartbeats 1600000 in
/-- **Lemma W3.** -/
theorem w3 {m : ℕ} (hm : 66 ≤ m) (v : Fin 3 → ℕ) (hbig : ∀ i, m * (m + 5) < 6 * v i) :
    ∃ t : ℝ, (Hole (m + 7) (m + 3) 4 t ∨ Hole (m + 7) (m + 1) 6 t) ∧
      ∀ i, Good (m + 7) (v i * t) := by
  by_contra hno
  have hmr : (66 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = m + 7 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) + 7 := ⟨_, rfl⟩
  rw [← hNdef, ← hn] at hno
  have eN : (N : ℝ) = n := by rw [hNdef, hn]; push_cast; ring
  have e3 : (m : ℝ) + 3 = n - 4 := by rw [hn]; ring
  have e1 : (m : ℝ) + 1 = n - 6 := by rw [hn]; ring
  rw [e3, e1] at hno
  have n73 : 73 ≤ n := by rw [hn]; linarith
  have n0 : 0 < n := by linarith
  have e4 : (((m + 3 : ℕ)) : ℝ) = n - 4 := by rw [hn]; push_cast; ring
  have e6 : (((m + 1 : ℕ)) : ℝ) = n - 6 := by rw [hn]; push_cast; ring
  have vpos : ∀ i, 0 < v i := fun i => by have := hbig i; omega
  have bigr : ∀ i, (n - 7) * (n - 2) < 6 * (v i : ℝ) := by
    intro i
    have : (m : ℝ) * ((m : ℝ) + 5) < 6 * (v i : ℝ) := by exact_mod_cast hbig i
    have e : (n - 7) * (n - 2) = (m : ℝ) * ((m : ℝ) + 5) := by rw [hn]; ring
    linarith
  have cov4 : ∀ t, Hole n (n - 4) 4 t → ∃ i, ¬ Good N (v i * t) := by
    intro t ht
    by_contra h
    push Not at h
    exact hno ⟨t, Or.inl ht, h⟩
  have cov6 : ∀ t, Hole n (n - 6) 6 t → ∃ i, ¬ Good N (v i * t) := by
    intro t ht
    by_contra h
    push Not at h
    exact hno ⟨t, Or.inr ht, h⟩
  -- Step 1: every speed meets the hole 6
  have meet6 : ∀ i, ∃ z : ℤ, Rep N n (n - 6) 6 (v i) z := by
    intro i
    obtain ⟨j, k, hjk⟩ : ∃ j k : Fin 3, ∀ l, l = i ∨ l = j ∨ l = k :=
      ⟨i + 1, i + 2, fun l => by revert l i; decide⟩
    obtain ⟨t, ht, g1, g2⟩ := lx6 (m := m) (by omega) (hbig j) (hbig k)
    rw [← hNdef] at g1 g2
    rw [← hn, e1] at ht
    obtain ⟨l, hl⟩ := cov6 t ht
    have : l = i := by
      rcases hjk l with h | h | h
      · exact h
      · exact absurd (h ▸ g1) hl
      · exact absurd (h ▸ g2) hl
    rw [this] at hl
    obtain ⟨z, hz⟩ := bad_abs hl
    exact ⟨z, t, ht, hz⟩
  -- integer identities
  have id46 : ∀ (w z4 z6 : ℤ), 2 * w = (z6 - z4) * (((m : ℤ) + 3) * ((m : ℤ) + 1))
      + ((m : ℤ) + 3) * (w - z6 * ((m : ℤ) + 1)) - ((m : ℤ) + 1) * (w - z4 * ((m : ℤ) + 3)) := by
    intro w z4 z6; ring
  have rb4 : ∀ i (z : ℤ), Rep N n (n - 4) 4 (v i) z → (v i : ℝ) < n * (n - 7) / 2 →
      -2 ≤ (v i : ℤ) - z * ((m : ℤ) + 3) ∧ (v i : ℤ) - z * ((m : ℤ) + 3) ≤ 2 := by
    intro i z ⟨t, ht, hb⟩ hreg
    rw [eN] at hb
    have h := rep_bound (n := n) (q := n - 4) (a := 4) n0 (by linarith) (by linarith)
      (by norm_num) (w := v i) (Nat.cast_nonneg _) ht hb
    have h3 : 4 * (v i : ℝ) / (n * (n - 4 - 1)) < 2 := by
      rw [div_lt_iff₀ (mul_pos n0 (by linarith))]
      nlinarith
    have h4 : |(v i : ℝ) - z * (n - 4)| < 3 := by linarith
    have ec : (((v i : ℤ) - z * ((m : ℤ) + 3) : ℤ) : ℝ) = (v i : ℝ) - z * (n - 4) := by
      rw [hn]; push_cast; ring
    rw [← ec] at h4
    have h5 : |(v i : ℤ) - z * ((m : ℤ) + 3)| < 3 := by exact_mod_cast h4
    have := abs_lt.1 h5
    omega
  have rb6 : ∀ i (z : ℤ), Rep N n (n - 6) 6 (v i) z → (v i : ℝ) < n * (n - 7) / 2 →
      -3 ≤ (v i : ℤ) - z * ((m : ℤ) + 1) ∧ (v i : ℤ) - z * ((m : ℤ) + 1) ≤ 3 := by
    intro i z ⟨t, ht, hb⟩ hreg
    rw [eN] at hb
    have h := rep_bound (n := n) (q := n - 6) (a := 6) n0 (by linarith) (by linarith)
      (by norm_num) (w := v i) (Nat.cast_nonneg _) ht hb
    have h3 : 6 * (v i : ℝ) / (n * (n - 6 - 1)) < 3 := by
      rw [div_lt_iff₀ (mul_pos n0 (by linarith))]
      have : n * (n - 6 - 1) = n * (n - 7) := by ring
      linarith
    have h4 : |(v i : ℝ) - z * (n - 6)| < 4 := by linarith
    have ec : (((v i : ℤ) - z * ((m : ℤ) + 1) : ℤ) : ℝ) = (v i : ℝ) - z * (n - 6) := by
      rw [hn]; push_cast; ring
    rw [← ec] at h4
    have h5 : |(v i : ℤ) - z * ((m : ℤ) + 1)| < 4 := by exact_mod_cast h4
    have := abs_lt.1 h5
    omega
  -- Step 2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (n ^ 2 - 15 * n + 48) / 2 := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; nlinarith
  have step2 : ∀ i (z4 : ℤ), Rep N n (n - 4) 4 (v i) z4 → W ≤ v i := by
    intro i z4 h4
    by_cases hreg : (v i : ℝ) < n * (n - 7) / 2
    swap
    · rw [hW]; nlinarith [not_lt.1 hreg]
    obtain ⟨z6, h6⟩ := meet6 i
    have a := rb4 i z4 h4 hreg
    have b := rb6 i z6 h6 hreg
    have idn := id46 (v i) z4 z6
    set R4 : ℤ := (v i : ℤ) - z4 * ((m : ℤ) + 3) with hR4
    set R6 : ℤ := (v i : ℤ) - z6 * ((m : ℤ) + 1) with hR6
    set V : ℤ := z6 - z4 with hV
    have idr : 2 * (v i : ℝ) = V * ((n - 4) * (n - 6)) + (n - 4) * R6 - (n - 6) * R4 := by
      have h := congrArg (fun x : ℤ => (x : ℝ)) idn
      push_cast at h
      rw [show (m : ℝ) + 3 = n - 4 from e3, show (m : ℝ) + 1 = n - 6 from e1] at h
      exact h
    have a1 : (-2 : ℝ) ≤ R4 := by exact_mod_cast a.1
    have a2 : (R4 : ℝ) ≤ 2 := by exact_mod_cast a.2
    have b1 : (-3 : ℝ) ≤ R6 := by exact_mod_cast b.1
    have b2 : (R6 : ℝ) ≤ 3 := by exact_mod_cast b.2
    have m4 : 0 ≤ n - 4 := by linarith
    have m6 : 0 ≤ n - 6 := by linarith
    have pp : 0 ≤ (n - 4) * (n - 6) := mul_nonneg m4 m6
    have u1 := mul_le_mul_of_nonneg_left b2 m4
    have u2 := mul_le_mul_of_nonneg_left b1 m4
    have u3 := mul_le_mul_of_nonneg_left a2 m6
    have u4 := mul_le_mul_of_nonneg_left a1 m6
    have V1 : V = 1 := by
      have lo : 0 < V := by
        by_contra h
        have h' : (V : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
        have := mul_nonpos_of_nonpos_of_nonneg h' pp
        have := bigr i
        nlinarith
      have hi : V < 2 := by
        by_contra h
        have h' : (2 : ℝ) ≤ V := by exact_mod_cast not_lt.1 h
        have := mul_le_mul_of_nonneg_right h' pp
        nlinarith
      omega
    rw [V1] at idr
    push_cast at idr
    rw [hW]; nlinarith
  -- Step 3: roles at the hole 4
  have lam6 : hdm n (n - 6) 6 + hdp n (n - 6) 6 = 12 / (n * ((n - 6) ^ 2 - 1)) := by
    rw [hlam n0 (by linarith)]; ring
  have lam4 : hdm n (n - 4) 4 + hdp n (n - 4) 4 = 8 / (n * ((n - 4) ^ 2 - 1)) := by
    rw [hlam n0 (by linarith)]; ring
  have q6p : 0 < (n - 6) ^ 2 - 1 := by nlinarith
  have q4p : 0 < (n - 4) ^ 2 - 1 := by nlinarith
  have Wp : 0 < n ^ 2 - 15 * n + 48 := by nlinarith
  have eW : 1 / (n * W) = 2 / (n * (n ^ 2 - 15 * n + 48)) := by
    rw [hW]; field_simp
  have rho4 : 1 / (n * W) < hdm n (n - 4) 4 := by
    rw [eW]; unfold hdm
    rw [div_lt_div_iff₀ (mul_pos n0 Wp)
      (mul_pos (mul_pos n0 (by linarith)) (by linarith))]
    have h : 0 < n * (n ^ 2 - 23 * n + 84) := mul_pos n0 (by nlinarith)
    nlinarith
  have rho6 : 1 / (n * W) < hdm n (n - 6) 6 := by
    rw [eW]; unfold hdm
    rw [div_lt_div_iff₀ (mul_pos n0 Wp)
      (mul_pos (mul_pos n0 (by linarith)) (by linarith))]
    have h : 0 < n * (4 * n ^ 2 - 68 * n + 228) := mul_pos n0 (by nlinarith)
    nlinarith
  have big4 : 6 * (hdm n (n - 4) 4 + hdp n (n - 4) 4)
      < (hdm n (n - 4) 4 - 1 / (n * W)) * (n - 6) := by
    rw [lam4, eW]
    have e : hdm n (n - 4) 4 = 4 / (n * (n - 4) * (n - 3)) := by
      unfold hdm
      rw [show n - 4 + 1 = n - 3 by ring]
    rw [e]
    have p4 : 0 < n - 4 := by linarith
    have p3 : 0 < n - 3 := by linarith
    have p5 : 0 < n - 5 := by linarith
    have e8 : 8 / (n * ((n - 4) ^ 2 - 1)) = 8 / (n * ((n - 5) * (n - 3))) := by
      rw [show (n - 4) ^ 2 - 1 = (n - 5) * (n - 3) by ring]
    rw [e8]
    have key : (4 / (n * (n - 4) * (n - 3)) - 2 / (n * (n ^ 2 - 15 * n + 48))) * (n - 6)
        - 6 * (8 / (n * ((n - 5) * (n - 3))))
        = ((4 * (n ^ 2 - 15 * n + 48) - 2 * ((n - 4) * (n - 3))) * (n - 6) * (n - 5)
            - 48 * (n - 4) * (n ^ 2 - 15 * n + 48))
          / (n * (n - 4) * (n - 3) * (n - 5) * (n ^ 2 - 15 * n + 48)) := by
      obtain ⟨D, hD⟩ : ∃ D : ℝ, D = n ^ 2 - 15 * n + 48 := ⟨_, rfl⟩
      have D0 : D ≠ 0 := hD ▸ Wp.ne'
      rw [← hD]
      field_simp
      ring
    have num : 0 < (4 * (n ^ 2 - 15 * n + 48) - 2 * ((n - 4) * (n - 3))) * (n - 6) * (n - 5)
            - 48 * (n - 4) * (n ^ 2 - 15 * n + 48) := by
      exact w3_poly4 n73
    have : 0 < ((4 * (n ^ 2 - 15 * n + 48) - 2 * ((n - 4) * (n - 3))) * (n - 6) * (n - 5)
            - 48 * (n - 4) * (n ^ 2 - 15 * n + 48))
          / (n * (n - 4) * (n - 3) * (n - 5) * (n ^ 2 - 15 * n + 48)) :=
      div_pos num (mul_pos (mul_pos (mul_pos (mul_pos n0 p4) p3) p5) Wp)
    linarith
  have R4 := roles (N := N) (q := m + 3) (by omega) (by omega) (by omega) 4 (by norm_num)
    v vpos W (hdm n (n - 4) 4 + hdp n (n - 4) 4) W0
  rw [eN, e4] at R4
  obtain ⟨c4, l4, r4, d1, d2, d3, hc4, hl4, hr4⟩ :=
    R4 rfl cov4 step2 rho4 (Or.inr big4)
  have perm3 : ∀ c l r : Fin 3, c ≠ l → c ≠ r → l ≠ r → ∀ i, i = c ∨ i = l ∨ i = r := by
    decide
  have allW : ∀ i, W ≤ v i := by
    intro i
    rcases perm3 c4 l4 r4 d1 d2 d3 i with h | h | h <;> rw [h]
    · obtain ⟨k, _, hk⟩ := hc4; exact step2 _ _ hk
    · obtain ⟨k, _, hk⟩ := hl4; exact step2 _ _ hk
    · obtain ⟨k, _, hk⟩ := hr4; exact step2 _ _ hk
  -- Step 4: every speed is small at the hole 6
  set lam : ℝ := hdm n (n - 6) 6 + hdp n (n - 6) 6 with hlamdef
  have lamv : lam = 12 / (n * ((n - 6) ^ 2 - 1)) := lam6
  have lam0 : 0 < lam := by rw [lamv]; exact div_pos (by norm_num) (mul_pos n0 q6p)
  set t6 : ℝ := 1 / (n - 6) with ht6
  set lo : ℝ := t6 - hdm n (n - 6) 6 with hlo
  set hi : ℝ := t6 + hdp n (n - 6) 6 with hhi
  have len : hi - lo = lam := by rw [hlamdef, hhi, hlo]; ring
  have hole : ∀ t ∈ Icc lo hi, Hole n (n - 6) 6 t := fun t ht => ht
  set beta : ℝ := 2 / (n * W) with hbeta
  have beta0 : 0 ≤ beta := by rw [hbeta]; exact div_nonneg (by norm_num) (mul_pos n0 W0).le
  have ebeta : beta = 4 / (n * (n ^ 2 - 15 * n + 48)) := by
    rw [hbeta, hW]; field_simp; ring
  have n67 : 0 < n - 7 := by linarith
  have n65 : 0 < n - 5 := by linarith
  have lamv2 : lam = 12 / (n * ((n - 7) * (n - 5))) := by
    rw [lamv, show (n - 6) ^ 2 - 1 = (n - 7) * (n - 5) by ring]
  have sum_lt : 4 * lam / n + 2 * beta < lam := by
    have h1 : 2 * beta < lam * (1 - 4 / n) := by
      rw [ebeta, lamv2]
      have e : 12 / (n * ((n - 7) * (n - 5))) * (1 - 4 / n)
          = 12 * (n - 4) / (n * n * ((n - 7) * (n - 5))) := by field_simp
      rw [e, ← mul_div_assoc, div_lt_div_iff₀ (mul_pos n0 Wp)
        (mul_pos (mul_pos n0 n0) (mul_pos n67 n65))]
      have h : 0 < n * (12 * (n - 4) * (n ^ 2 - 15 * n + 48)
          - 8 * n * ((n - 7) * (n - 5))) := by
        refine mul_pos n0 ?_
        exact w3_polyA n73
      linear_combination h
    have e : lam * (1 - 4 / n) = lam - 4 * lam / n := by ring
    linarith
  have alpha_le : 4 * lam / n ≤ beta := by
    rw [ebeta, lamv]
    have e : 4 * (12 / (n * ((n - 6) ^ 2 - 1))) / n = 48 / (n * n * ((n - 6) ^ 2 - 1)) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (mul_pos (mul_pos n0 n0) q6p) (mul_pos n0 Wp)]
    have h : 0 ≤ n * (4 * (n * ((n - 6) ^ 2 - 1)) - 48 * (n ^ 2 - 15 * n + 48)) := by
      refine mul_nonneg n0.le ?_
      exact w3_polyB n73
    linear_combination h
  have N2 : 2 ≤ N := by omega
  have cover6 : ∀ t ∈ Icc lo hi, ∃ i, ¬ Good N (v i * t) := fun t ht => cov6 t (hole t ht)
  have allSmall : ∀ i, (v i : ℝ) * lam + 2 / n < 1 := by
    by_contra h
    push Not at h
    obtain ⟨i0, h0⟩ := h
    -- bounds for the three bad sets
    have sets : ∀ i, ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal
        (if i = i0 then 4 * lam / n else beta) ∧
        ∀ t ∈ Icc lo hi, ¬ Good N (v i * t) → t ∈ E := by
      intro i
      have vr : (0 : ℝ) < v i := by exact_mod_cast vpos i
      have large : 1 ≤ (v i : ℝ) * lam + 2 / n →
          ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (4 * lam / n) ∧
            ∀ t ∈ Icc lo hi, ¬ Good N (v i * t) → t ∈ E := by
        intro hl
        obtain ⟨E, e1, e2⟩ := lemma5S (N := N) N2 (vpos i) lo lam lam0.le
        refine ⟨E, le_trans e1 (ENNReal.ofReal_le_ofReal ?_), fun t ht hb => e2 t ?_ hb⟩
        · unfold BndS
          rw [eN]
          have : 2 * (n - 2) / (n ^ 2 * (v i : ℝ)) ≤ 2 * lam / n := by
            rw [div_le_div_iff₀ (mul_pos (pow_pos n0 2) vr) n0]
            have h3 : (n - 2) / n ≤ v i * lam := by
              have e : 1 - 2 / n = (n - 2) / n := by field_simp
              linarith
            rw [div_le_iff₀ n0] at h3
            have h4 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 2 * n by linarith)
            linear_combination h4
          have e : 4 * lam / n = 2 * lam / n + 2 * lam / n := by ring
          linarith
        · rwa [← len, add_sub_cancel]
      by_cases hi0 : i = i0
      · rw [if_pos hi0]
        exact large (hi0 ▸ h0)
      · rw [if_neg hi0]
        by_cases hs : (v i : ℝ) * lam + 2 / n < 1
        · obtain ⟨E, e1, e2⟩ := small_set (N := N) (w := v i) (by omega) (vpos i)
            (lo := lo) (hi := hi) (by rw [len, eN]; exact hs)
          refine ⟨E, le_trans e1 (ENNReal.ofReal_le_ofReal ?_), e2⟩
          rw [eN, hbeta]
          exact div_le_div_of_nonneg_left (by norm_num) (mul_pos n0 W0)
            (mul_le_mul_of_nonneg_left (allW i) n0.le)
        · obtain ⟨E, e1, e2⟩ := large (not_lt.1 hs)
          exact ⟨E, le_trans e1 (ENNReal.ofReal_le_ofReal alpha_le), e2⟩
    choose E hE1 hE2 using sets
    have a0 : 0 ≤ 4 * lam / n := div_nonneg (by linarith) n0.le
    have h := three_sets (lo := lo) (hi := hi) v (fun i => if i = i0 then 4 * lam / n else beta)
      (fun i => by dsimp only; split_ifs <;> assumption) E hE1 (by
        intro t ht
        obtain ⟨i, hb⟩ := cover6 t ht
        exact ⟨i, hE2 i t ht hb⟩)
    rw [len] at h
    have : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
    have f01 : ¬ (0 : Fin 3) = 1 := by decide
    have f02 : ¬ (0 : Fin 3) = 2 := by decide
    have f12 : ¬ (1 : Fin 3) = 2 := by decide
    have f10 : ¬ (1 : Fin 3) = 0 := by decide
    have f20 : ¬ (2 : Fin 3) = 0 := by decide
    have f21 : ¬ (2 : Fin 3) = 1 := by decide
    rcases this with e | e | e <;> rw [e] at h <;>
      simp only [if_true, f01, f02, f12, f10, f20, f21, if_false] at h <;> linarith
  have R6 := roles (N := N) (q := m + 1) (by omega) (by omega) (by omega) 6 (by norm_num)
    v vpos W lam W0
  rw [eN, e6] at R6
  obtain ⟨c6, l6, r6, g1, g2, g3, hc6, hl6, hr6⟩ :=
    R6 rfl cov6 (fun i _ _ => allW i) rho6 (Or.inl allSmall)
  -- Step 5
  have total : 6 / ((n - 7) * (n - 5)) ≤ 1 / (v 0 : ℝ) + 1 / (v 1 : ℝ) + 1 / (v 2 : ℝ) := by
    have sets : ∀ i, ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2 / (n * (v i : ℝ))) ∧
        ∀ t ∈ Icc lo hi, ¬ Good N (v i * t) → t ∈ E := by
      intro i
      obtain ⟨E, a, b⟩ := small_set (N := N) (w := v i) (by omega) (vpos i)
        (lo := lo) (hi := hi) (by rw [len, eN]; exact allSmall i)
      rw [eN] at a
      exact ⟨E, a, b⟩
    choose E hE1 hE2 using sets
    have h := three_sets (lo := lo) (hi := hi) v (fun i => 2 / (n * (v i : ℝ)))
      (fun i => div_nonneg (by norm_num) (mul_nonneg n0.le (Nat.cast_nonneg _))) E hE1 (by
        intro t ht
        obtain ⟨i, hb⟩ := cover6 t ht
        exact ⟨i, hE2 i t ht hb⟩)
    rw [len, lamv2] at h
    dsimp only at h
    have e : 12 / (n * ((n - 7) * (n - 5))) = 2 / n * (6 / ((n - 7) * (n - 5))) := by
      field_simp; ring
    have e' : ∀ x : ℝ, 2 / (n * x) = 2 / n * (1 / x) := by intro x; ring
    rw [e, e', e', e', ← mul_add, ← mul_add] at h
    exact le_of_mul_le_mul_left h (div_pos (by norm_num) n0)
  -- role values
  have val : ∀ i (a b : ℤ), -5 ≤ a - b →
      (∃ z4 : ℤ, Rep N n (n - 4) 4 (v i) z4 ∧
        ((v i : ℝ) < n * (n - 7) / 2 → (v i : ℤ) - z4 * ((m : ℤ) + 3) ≤ b)) →
      (∃ z6 : ℤ, Rep N n (n - 6) 6 (v i) z6 ∧
        ((v i : ℝ) < n * (n - 7) / 2 → a ≤ (v i : ℤ) - z6 * ((m : ℤ) + 1))) →
      a - b ≤ 2 →
      1 / (v i : ℝ) ≤ 2 / (n ^ 2 - 10 * n + 20 + (n - 4) * ((a - b : ℤ) : ℝ)) := by
    intro i a b hlo5 ⟨z4, h4, k4⟩ ⟨z6, h6, k6⟩ hup
    have l5 : (-5 : ℝ) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast hlo5
    have l2 : ((a - b : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hup
    have m4 : 0 ≤ n - 4 := by linarith
    have u5 := mul_le_mul_of_nonneg_left l5 m4
    have u2 := mul_le_mul_of_nonneg_left l2 m4
    have den : 0 < n ^ 2 - 10 * n + 20 + (n - 4) * ((a - b : ℤ) : ℝ) := by nlinarith
    have vr : (0 : ℝ) < v i := by exact_mod_cast vpos i
    have main : n ^ 2 - 10 * n + 20 + (n - 4) * ((a - b : ℤ) : ℝ) ≤ 2 * (v i : ℝ) := by
      by_cases hreg : (v i : ℝ) < n * (n - 7) / 2
      swap
      · have := not_lt.1 hreg
        nlinarith
      have x := rb4 i z4 h4 hreg
      have y := rb6 i z6 h6 hreg
      have k4' := k4 hreg
      have k6' := k6 hreg
      have idn := id46 (v i) z4 z6
      set P : ℤ := (v i : ℤ) - z4 * ((m : ℤ) + 3) with hP
      set Q : ℤ := (v i : ℤ) - z6 * ((m : ℤ) + 1) with hQ
      set V : ℤ := z6 - z4 with hV
      have idr : 2 * (v i : ℝ) = V * ((n - 4) * (n - 6)) + (n - 4) * Q - (n - 6) * P := by
        have h := congrArg (fun x : ℤ => (x : ℝ)) idn
        push_cast at h
        rw [show (m : ℝ) + 3 = n - 4 from e3, show (m : ℝ) + 1 = n - 6 from e1] at h
        exact h
      have a1 : (-2 : ℝ) ≤ P := by exact_mod_cast x.1
      have a2 : (P : ℝ) ≤ 2 := by exact_mod_cast x.2
      have b1 : (-3 : ℝ) ≤ Q := by exact_mod_cast y.1
      have b2 : (Q : ℝ) ≤ 3 := by exact_mod_cast y.2
      have m6 : 0 ≤ n - 6 := by linarith
      have pp : 0 ≤ (n - 4) * (n - 6) := mul_nonneg m4 m6
      have w1 := mul_le_mul_of_nonneg_left b2 m4
      have w2 := mul_le_mul_of_nonneg_left b1 m4
      have w3 := mul_le_mul_of_nonneg_left a2 m6
      have w4 := mul_le_mul_of_nonneg_left a1 m6
      have V1 : V = 1 := by
        have lo' : 0 < V := by
          by_contra h
          have h' : (V : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
          have := mul_nonpos_of_nonpos_of_nonneg h' pp
          have := bigr i
          nlinarith
        have hi' : V < 2 := by
          by_contra h
          have h' : (2 : ℝ) ≤ V := by exact_mod_cast not_lt.1 h
          have := mul_le_mul_of_nonneg_right h' pp
          nlinarith
        omega
      rw [V1] at idr
      push_cast at idr
      have hab : ((a - b : ℤ) : ℝ) ≤ (Q : ℝ) - P := by
        have : a - b ≤ Q - P := by omega
        exact_mod_cast this
      have := mul_le_mul_of_nonneg_left hab m4
      nlinarith
    rw [div_le_div_iff₀ vr den]
    linarith
  have role4 : ∀ i, ∃ b : ℤ, ((i = c4 ∧ b = 0) ∨ (i = l4 ∧ b = 2) ∨ (i = r4 ∧ b = -1)) ∧
      ∃ z4 : ℤ, Rep N n (n - 4) 4 (v i) z4 ∧
        ((v i : ℝ) < n * (n - 7) / 2 → (v i : ℤ) - z4 * ((m : ℤ) + 3) ≤ b) := by
    intro i
    rcases perm3 c4 l4 r4 d1 d2 d3 i with h | h | h
    · obtain ⟨k, hk, hr⟩ := hc4
      refine ⟨0, Or.inl ⟨h, rfl⟩, k, h ▸ hr, fun _ => ?_⟩
      rw [h, hk]; push_cast; omega
    · obtain ⟨z, _, hr⟩ := hl4
      refine ⟨2, Or.inr (Or.inl ⟨h, rfl⟩), z, h ▸ hr, fun hreg => ?_⟩
      exact (rb4 i z (h ▸ hr) hreg).2
    · obtain ⟨z, hz, hr⟩ := hr4
      refine ⟨-1, Or.inr (Or.inr ⟨h, rfl⟩), z, h ▸ hr, fun _ => ?_⟩
      rw [h]; push_cast at hz; exact hz
  have role6 : ∀ i, ∃ a : ℤ, ((i = c6 ∧ a = 0) ∨ (i = l6 ∧ a = 1) ∨ (i = r6 ∧ a = -3)) ∧
      ∃ z6 : ℤ, Rep N n (n - 6) 6 (v i) z6 ∧
        ((v i : ℝ) < n * (n - 7) / 2 → a ≤ (v i : ℤ) - z6 * ((m : ℤ) + 1)) := by
    intro i
    rcases perm3 c6 l6 r6 g1 g2 g3 i with h | h | h
    · obtain ⟨k, hk, hr⟩ := hc6
      refine ⟨0, Or.inl ⟨h, rfl⟩, k, h ▸ hr, fun _ => ?_⟩
      rw [h, hk]; push_cast; omega
    · obtain ⟨z, hz, hr⟩ := hl6
      refine ⟨1, Or.inr (Or.inl ⟨h, rfl⟩), z, h ▸ hr, fun _ => ?_⟩
      rw [h]; push_cast at hz; exact hz
    · obtain ⟨z, _, hr⟩ := hr6
      refine ⟨-3, Or.inr (Or.inr ⟨h, rfl⟩), z, h ▸ hr, fun hreg => ?_⟩
      exact (rb6 i z (h ▸ hr) hreg).1
  -- the three speeds in the order of their roles at the hole 6
  obtain ⟨a0, ra0, x6⟩ := role6 c6
  obtain ⟨a1, ra1, y6⟩ := role6 l6
  obtain ⟨a2, ra2, z6⟩ := role6 r6
  have ea0 : a0 = 0 := by
    rcases ra0 with h | h | h
    exacts [h.2, absurd h.1 g1, absurd h.1 g2]
  have ea1 : a1 = 1 := by
    rcases ra1 with h | h | h
    exacts [absurd h.1.symm g1, h.2, absurd h.1 g3]
  have ea2 : a2 = -3 := by
    rcases ra2 with h | h | h
    exacts [absurd h.1.symm g2, absurd h.1.symm g3, h.2]
  rw [ea0] at x6
  rw [ea1] at y6
  rw [ea2] at z6
  obtain ⟨b0, rb0, x4⟩ := role4 c6
  obtain ⟨b1, rb1, y4⟩ := role4 l6
  obtain ⟨b2, rb2, z4⟩ := role4 r6
  have rng : ∀ (i : Fin 3) (b : ℤ),
      ((i = c4 ∧ b = 0) ∨ (i = l4 ∧ b = 2) ∨ (i = r4 ∧ b = -1)) → b = 0 ∨ b = 2 ∨ b = -1 := by
    intro i b h
    rcases h with h | h | h
    exacts [Or.inl h.2, Or.inr (Or.inl h.2), Or.inr (Or.inr h.2)]
  have inj : ∀ (i j : Fin 3) (b b' : ℤ),
      ((i = c4 ∧ b = 0) ∨ (i = l4 ∧ b = 2) ∨ (i = r4 ∧ b = -1)) →
      ((j = c4 ∧ b' = 0) ∨ (j = l4 ∧ b' = 2) ∨ (j = r4 ∧ b' = -1)) → i ≠ j → b ≠ b' := by
    intro i j b b' h h' ne e
    rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h' with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩ <;>
      first
      | exact ne (p.trans p'.symm)
      | omega
  have n01 := inj _ _ _ _ rb0 rb1 g1
  have n02 := inj _ _ _ _ rb0 rb2 g2
  have n12 := inj _ _ _ _ rb1 rb2 g3
  have r0 := rng _ _ rb0
  have r1 := rng _ _ rb1
  have r2 := rng _ _ rb2
  have V0 := val c6 0 b0 (by omega) x4 x6 (by omega)
  have V1 := val l6 1 b1 (by omega) y4 y6 (by omega)
  have V2 := val r6 (-3) b2 (by omega) z4 z6 (by omega)
  have cases6 := w3_cases b0 b1 b2 r0 r1 r2 n01 n02 n12
  have R := recip6 n73 _ _ _ cases6
  have reorder : 1 / (v 0 : ℝ) + 1 / (v 1 : ℝ) + 1 / (v 2 : ℝ)
      = 1 / (v c6 : ℝ) + 1 / (v l6 : ℝ) + 1 / (v r6 : ℝ) := by
    have h := Fin.sum_univ_three (fun i => 1 / (v i : ℝ))
    have hu : (Finset.univ : Finset (Fin 3)) = {c6, l6, r6} := by
      symm
      apply Finset.eq_univ_of_forall
      intro i
      simpa using perm3 c6 l6 r6 g1 g2 g3 i
    rw [← h, hu, Finset.sum_insert (by simp [g1, g2]), Finset.sum_insert (by simp [g3]),
      Finset.sum_singleton, add_assoc]
  rw [reorder] at total
  linarith

/-- Closed forms of the ends of a full hole (`n = q + a`). -/
theorem hole_ends {n q a t : ℝ} (hn : 0 < n) (hq : 1 < q) (e : n = q + a) (h : Hole n q a t) :
    (n + 1) / (n * (q + 1)) ≤ t ∧ t ≤ (n - 1) / (n * (q - 1)) := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q + 1 ≠ 0 := by linarith
  have h3 : q ≠ 0 := by linarith
  have a' : a = n - q := by linarith
  have e1 : 1 / q - hdm n q a = (n + 1) / (n * (q + 1)) := by
    unfold hdm; rw [a']; field_simp; ring
  have e2 : 1 / q + hdp n q a = (n - 1) / (n * (q - 1)) := by
    unfold hdp; rw [a']; field_simp; ring
  exact ⟨e1 ▸ h.1, e2 ▸ h.2⟩

theorem hole_inW {m : ℕ} (hm : 0 < m) {q t : ℝ} (hq : (m : ℝ) + 1 ≤ q) (hq' : q ≤ m + 6)
    (h : ((m : ℝ) + 7 + 1) / (((m : ℝ) + 7) * (q + 1)) ≤ t ∧
      t ≤ ((m : ℝ) + 7 - 1) / (((m : ℝ) + 7) * (q - 1))) : InW m t := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  constructor
  · refine le_trans ?_ h.1
    rw [div_le_div_iff₀ n0 (mul_pos n0 (by linarith))]
    have := mul_le_mul_of_nonneg_left (show q + 1 ≤ (m : ℝ) + 7 + 1 by linarith) n0.le
    linarith
  · refine le_trans h.2 ?_
    have e : (m : ℝ) + 7 - 1 = (m : ℝ) + 6 := by ring
    rw [e]
    refine div_le_div_of_nonneg_left (by linarith) (mul_pos hmr n0) ?_
    rw [mul_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) n0.le

/-- `s = q - 1` and `q + 1 ≤ s ≤ q + 5` are good on the full hole at `q`. -/
theorem hole_good {m s : ℕ} {q t : ℝ} (hq : 7 ≤ q)
    (hs : (s : ℝ) = q - 1 ∨ (q + 1 ≤ s ∧ (s : ℝ) ≤ q + 5))
    (h : ((m : ℝ) + 7 + 1) / (((m : ℝ) + 7) * (q + 1)) ≤ t ∧
      t ≤ ((m : ℝ) + 7 - 1) / (((m : ℝ) + 7) * (q - 1))) : Good (m + 7) ((s : ℝ) * t) := by
  set n : ℝ := (m : ℝ) + 7 with hn
  have n7 : 7 ≤ n := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have n0 : 0 < n := by linarith
  have q1 : 0 < q - 1 := by linarith
  have q1' : 0 < q + 1 := by linarith
  have t0 : 0 ≤ t := le_trans (div_nonneg (by linarith) (mul_pos n0 q1').le) h.1
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases hs with hs | ⟨hs1, hs2⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [cast7, ← hn, Int.cast_zero, zero_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 s0)
      rw [hs, ← mul_div_assoc, div_le_div_iff₀ n0 (mul_pos n0 q1')]
      have h1 : q + 1 ≤ (q - 1) * (n + 1) := by
        have := mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ n + 1 by linarith) q1.le
        linarith
      have := mul_le_mul_of_nonneg_left h1 n0.le
      linarith
    · rw [cast7, ← hn, Int.cast_zero, zero_add]
      refine le_trans (mul_le_mul_of_nonneg_left h.2 s0) (le_of_eq ?_)
      have := q1.ne'
      rw [hs]; field_simp
  · refine ⟨1, ?_, ?_⟩
    · rw [cast7, ← hn, Int.cast_one]
      refine le_trans (le_of_eq ?_) (mul_le_mul hs1 h.1
        (div_nonneg (by linarith) (mul_pos n0 q1').le) s0)
      have := q1'.ne'
      field_simp
    · rw [cast7, ← hn, Int.cast_one]
      refine le_trans (mul_le_mul hs2 h.2 t0 (by linarith)) ?_
      have e : (1 : ℝ) + 1 - 1 / n - (q + 5) * ((n - 1) / (n * (q - 1)))
          = (n * q - 7 * n + 6) / (n * (q - 1)) := by
        have := q1.ne'
        field_simp; ring
      have : 0 ≤ (n * q - 7 * n + 6) / (n * (q - 1)) := by
        refine div_nonneg ?_ (mul_pos n0 q1).le
        have := mul_le_mul_of_nonneg_left hq n0.le
        linarith
      linarith

/-- **Three big speeds**, `m ≥ 66`. -/
theorem three_big6 {m : ℕ} (hm : 66 ≤ m) (S C : List ℕ) (hS3 : S.length = 3)
    (hC3 : C.length = 3) (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5))
    (hC : ∀ w ∈ C, m * (m + 5) < 6 * w) : Wit6 m (S ++ C) := by
  by_contra hno
  have S3 := three_big_S3 hm S C hS3 hC3 hS hC hno
  match C, hC3 with
  | [x, y, z], _ =>
    obtain ⟨t, ht, hg⟩ := w3 hm ![x, y, z] (by
      intro i
      fin_cases i
      exacts [hC x (by simp), hC y (by simp), hC z (by simp)])
    have hmr : (66 : ℝ) ≤ m := by exact_mod_cast hm
    have data : InW m t ∧ ∀ s ∈ S, Good (m + 7) ((s : ℝ) * t) := by
      rcases ht with ht | ht
      · have h := hole_ends (n := (m : ℝ) + 7) (q := (m : ℝ) + 3) (a := 4) (by linarith)
          (by linarith) (by ring) ht
        refine ⟨hole_inW (by omega) (by linarith) (by linarith) h, fun s hs => ?_⟩
        refine hole_good (m := m) (q := (m : ℝ) + 3) (by linarith) ?_ h
        rcases (S3 s).1 hs with rfl | rfl | rfl
        · left; push_cast; ring
        · right; push_cast; constructor <;> linarith
        · right; push_cast; constructor <;> linarith
      · have h := hole_ends (n := (m : ℝ) + 7) (q := (m : ℝ) + 1) (a := 6) (by linarith)
          (by linarith) (by ring) ht
        refine ⟨hole_inW (by omega) (by linarith) (by linarith) h, fun s hs => ?_⟩
        refine hole_good (m := m) (q := (m : ℝ) + 1) (by linarith) ?_ h
        right
        rcases (S3 s).1 hs with rfl | rfl | rfl <;> push_cast <;> constructor <;> linarith
    refine hno ⟨t, data.1, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact data.2 w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hg 0, hg 1, hg 2]

end LRSpectrumFull.J6
