/- J(5) for every `m ≥ 104`: assembly of the hand part. -/
import LRSpectrumFull.J56.Hand5B
import LRSpectrumFull.J56.Check

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Three simple speeds `m+e1`, `m+e2`, `κ m + o`: either some uncovered pivot has a side with
no blocker, or this is one of the seven configurations A, B, C, D, E, F, G. -/
theorem skel5 : ∀ e1 e2 : Fin 7, ∀ κ : Fin 3, ∀ o : Fin 13,
    1 ≤ e1.val → e1.val < e2.val → 1 ≤ κ.val → 1 ≤ o.val →
    (κ.val = 1 → e2.val < o.val ∧ o.val ≤ 6) →
    (∃ j : Fin 7, 2 ≤ j.val ∧ e1.val ≠ j.val ∧ e2.val ≠ j.val ∧ o.val ≠ κ.val * j.val ∧
      e1.val + 1 ≠ j.val ∧ e2.val + 1 ≠ j.val ∧ o.val + 1 ≠ κ.val * j.val) ∨
    (∃ j : Fin 6, 1 ≤ j.val ∧ e1.val ≠ j.val ∧ e2.val ≠ j.val ∧ o.val ≠ κ.val * j.val ∧
      e1.val ≠ j.val + 1 ∧ e2.val ≠ j.val + 1 ∧ o.val ≠ κ.val * j.val + 1) ∨
    (e1.val = 1 ∧ e2.val = 3 ∧ κ.val = 1 ∧ o.val = 5) ∨
    (e1.val = 2 ∧ e2.val = 3 ∧ κ.val = 1 ∧ o.val = 5) ∨
    (e1.val = 2 ∧ e2.val = 4 ∧ κ.val = 1 ∧ o.val = 5) ∨
    (e1.val = 2 ∧ e2.val = 4 ∧ κ.val = 1 ∧ o.val = 6) ∨
    (e1.val = 2 ∧ e2.val = 4 ∧ κ.val = 2 ∧ o.val = 11) ∨
    (e1.val = 2 ∧ e2.val = 5 ∧ κ.val = 2 ∧ o.val = 7) ∨
    (e1.val = 3 ∧ e2.val = 5 ∧ κ.val = 2 ∧ o.val = 3) := by
  decide +kernel

theorem blk_mk {m j sm sp s : ℕ} (κ o : ℕ) (hs : s = κ * m + o) (hκ : κ = 1 ∨ κ = 2)
    (o1 : 1 ≤ o) (o12 : o ≤ 12) (nc : o ≠ κ * j) (l : o = κ * j + 1 → s ≤ sm)
    (r : o + 1 = κ * j → s ≤ sp) : Blk m j sm sp s := ⟨κ, o, hs, hκ, o1, o12, nc, l, r⟩

theorem blk3 {m j sm sp x y z : ℕ} (hx : Blk m j sm sp x) (hy : Blk m j sm sp y)
    (hz : Blk m j sm sp z) : ∀ s ∈ [x, y, z], Blk m j sm sp s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- A speed `κ m + o` with offsets as in the configurations. -/
macro "blk" κ:num o:num : tactic =>
  `(tactic| exact blk_mk $κ $o (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))

theorem not_dvd6 {m e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 5) : ¬ (m + 6) ∣ (m + e) :=
  Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem n_dvd {m a b x y z : ℕ} (hm : 0 < m) (hx : ¬ (m + 6) ∣ x) (hy : ¬ (m + 6) ∣ y)
    (hz : ¬ (m + 6) ∣ z) (hno : ¬ Wit5 m ([x, y, z] ++ [a, b])) :
    (m + 6) ∣ a ∨ (m + 6) ∣ b := by
  by_contra h
  rw [not_or] at h
  have e : (1 : ℝ) / ((m : ℝ) + ((6 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 6) := by norm_num
  refine hno ⟨_, pivot_inW (j := 6) hm (by omega) le_rfl, fun w hw => ?_⟩
  refine pivot6_good hm le_rfl ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  exacts [hx, hy, hz, h.1, h.2]

theorem sorted_three {m a b e1 e2 κ o x y z : ℕ} (hm : 104 ≤ m) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) (hx : x = m + e1) (hy : y = m + e2) (hz : z = κ * m + o)
    (h1 : 1 ≤ e1) (h12 : e1 < e2) (h26 : e2 ≤ 6) (hκ : κ = 1 ∨ κ = 2) (o1 : 1 ≤ o)
    (o12 : o ≤ 12) (hκ1 : κ = 1 → e2 < o ∧ o ≤ 6)
    (hno : ¬ Wit5 m ([x, y, z] ++ [a, b])) : False := by
  have hm0 : 0 < m := by omega
  rcases skel5 ⟨e1, by omega⟩ ⟨e2, by omega⟩ ⟨κ, by omega⟩ ⟨o, by omega⟩ h1 h12
    (show 1 ≤ κ by omega) o1 hκ1 with
    ⟨j, hj⟩ | ⟨j, hj⟩ | c | c | c | c | c | c | c
  · -- the right side of pivot `j` is free
    obtain ⟨j2, a1, a2, a3, b1, b2, b3⟩ := hj
    have hj6 : j.val ≤ 6 := by have := j.isLt; omega
    simp only at a1 a2 a3 b1 b2 b3
    refine open_right (j := j.val) hm j2 hj6 ha hb [x, y, z] (blk3 ?_ ?_ ?_) hno
    · exact blk_mk 1 e1 (by omega) (Or.inl rfl) h1 (by omega) (by omega)
        (fun _ => by omega) (fun h => by omega)
    · exact blk_mk 1 e2 (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun h => by omega)
    · refine blk_mk κ o hz hκ o1 o12 a3 (fun _ => ?_) (fun h => absurd h b3)
      rcases hκ with rfl | rfl <;> omega
  · -- the left side of pivot `j` is free
    obtain ⟨j1, a1, a2, a3, b1, b2, b3⟩ := hj
    have hj5 : j.val ≤ 5 := by have := j.isLt; omega
    simp only at a1 a2 a3 b1 b2 b3
    refine open_left (j := j.val) hm j1 hj5 ha hb [x, y, z] (blk3 ?_ ?_ ?_) hno
    · exact blk_mk 1 e1 (by omega) (Or.inl rfl) h1 (by omega) (by omega)
        (fun h => by omega) (fun _ => by omega)
    · exact blk_mk 1 e2 (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
        (fun h => by omega) (fun _ => by omega)
    · refine blk_mk κ o hz hκ o1 o12 a3 (fun h => absurd h b3) (fun _ => ?_)
      rcases hκ with rfl | rfl <;> omega
  · -- A
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 2 (m + 3) (m + 1) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 1) (by blk 1 3) (by blk 1 5)) hno
    have Q : Piv m 4 (m + 5) (m + 3) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 1) (by blk 1 3) (by blk 1 5)) hno
    refine cfg_A hm ha hb P Q (n_dvd hm0 ?_ ?_ ?_ hno)
    · rw [hx]; exact not_dvd6 (by omega) (by omega)
    · rw [hy]; exact not_dvd6 (by omega) (by omega)
    · rw [hz, one_mul]; exact not_dvd6 (by omega) (by omega)
  · -- B
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (m + 2) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 3) (by blk 1 5)) hno
    have Q : Piv m 4 (m + 5) (m + 3) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 3) (by blk 1 5)) hno
    exact cfg_two hm ha hb P Q (Or.inr rfl)
  · -- C
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (m + 2) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 1 5)) hno
    have Q : Piv m 3 (m + 4) (m + 2) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 1 5)) hno
    exact cfg_two hm ha hb P Q (Or.inl rfl)
  · -- D
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (m + 2) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 1 6)) hno
    have Q : Piv m 3 (m + 4) (m + 2) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 1 6)) hno
    exact cfg_two hm ha hb P Q (Or.inl rfl)
  · -- E
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (m + 2) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 2 11)) hno
    have Q : Piv m 3 (m + 4) (m + 2) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 4) (by blk 2 11)) hno
    exact cfg_two hm ha hb P Q (Or.inl rfl)
  · -- F
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (m + 2) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 5) (by blk 2 7)) hno
    have Q : Piv m 3 (2 * m + 7) (m + 2) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 2) (by blk 1 5) (by blk 2 7)) hno
    exact cfg_two hm ha hb P Q (Or.inl rfl)
  · -- G
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only at c1 c2 c3 c4
    subst c1 c2 c3 c4
    have P : Piv m 1 (2 * m + 3) m a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 3) (by blk 1 5) (by blk 2 3)) hno
    have Q : Piv m 2 (m + 3) (2 * m + 3) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 3) (by blk 1 5) (by blk 2 3)) hno
    have R : Piv m 4 (m + 5) (m + 3) a b := mk_piv hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb [x, y, z]
      (blk3 (by blk 1 3) (by blk 1 5) (by blk 2 3)) hno
    refine cfg_G hm ha hb P Q R (n_dvd hm0 ?_ ?_ ?_ hno)
    · rw [hx]; exact not_dvd6 (by omega) (by omega)
    · rw [hy]; exact not_dvd6 (by omega) (by omega)
    · rintro ⟨k, hk⟩
      rcases Nat.lt_or_ge k 2 with h | h
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
      · have := Nat.mul_le_mul_left (m + 6) h
        omega

/-- **Two big speeds.** -/
theorem two_big5 {m a b x y z : ℕ} (hm : 104 ≤ m)
    (hx : m + 1 ≤ x ∧ 5 * x ≤ m * (m + 4)) (hy : m + 1 ≤ y ∧ 5 * y ≤ m * (m + 4))
    (hz : m + 1 ≤ z ∧ 5 * z ≤ m * (m + 4)) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) : Wit5 m ([x, y, z] ++ [a, b]) := by
  by_contra hno
  -- sorted version
  have core : ∀ x y z : ℕ, (m + 1 ≤ x ∧ 5 * x ≤ m * (m + 4)) →
      (m + 1 ≤ y ∧ 5 * y ≤ m * (m + 4)) → (m + 1 ≤ z ∧ 5 * z ≤ m * (m + 4)) →
      x < y → y < z → ¬ Wit5 m ([x, y, z] ++ [a, b]) → False := by
    intro x y z hx hy hz hxy hyz hno
    have sx := shape hm hx hy hz ha hb hno
    have sy := shape hm hy hz hx ha hb (fun h => hno (h.perm (List.Perm.append_right _
      (show [y, z, x].Perm [x, y, z] from
        (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])))))
    have sz := shape hm hz hx hy ha hb (fun h => hno (h.perm
      (List.Perm.append_right _ ((List.Perm.swap _ _ _).trans
        (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    have xs : x ≤ m + 6 := by
      rcases sx.1 with h | h
      · exact h
      · exact (sx.2.2 ⟨h.1, by omega⟩).elim
    have ys : y ≤ m + 6 := by
      rcases sy.1 with h | h
      · exact h
      · exact (sy.2.2 ⟨h.1, by omega⟩).elim
    have e1 : x = m + (x - m) := by omega
    have e2 : y = m + (y - m) := by omega
    rcases sz.1 with h | h
    · exact sorted_three (κ := 1) (o := z - m) hm ha hb e1 e2 (by omega) (by omega)
        (by omega) (by omega) (Or.inl rfl) (by omega) (by omega) (fun _ => by omega) hno
    · exact sorted_three (κ := 2) (o := z - 2 * m) hm ha hb e1 e2 (by omega) (by omega)
        (by omega) (by omega) (Or.inr rfl) (by omega) (by omega)
        (fun h => absurd h (by omega)) hno
  have d1 := shape hm hx hy hz ha hb hno
  have d2 := shape hm hy hz hx ha hb (fun h => hno (h.perm (List.Perm.append_right _
    (show [y, z, x].Perm [x, y, z] from
      (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])))))
  have d3 := shape hm hz hx hy ha hb (fun h => hno (h.perm
    (List.Perm.append_right _ ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))))))
  have nxy : x ≠ y := d1.2.1
  have nyz : y ≠ z := d2.2.1
  have nzx : z ≠ x := d3.2.1
  have go : ∀ p q r : ℕ, (m + 1 ≤ p ∧ 5 * p ≤ m * (m + 4)) →
      (m + 1 ≤ q ∧ 5 * q ≤ m * (m + 4)) → (m + 1 ≤ r ∧ 5 * r ≤ m * (m + 4)) →
      p < q → q < r → [p, q, r].Perm [x, y, z] → False := by
    intro p q r hp hq hr h1 h2 perm
    exact core p q r hp hq hr h1 h2
      (fun h => hno (h.perm (List.Perm.append_right _ perm)))
  have sw12 : ∀ p q r : ℕ, [q, p, r].Perm [p, q, r] := fun p q r => List.Perm.swap _ _ _
  have sw23 : ∀ p q r : ℕ, [p, r, q].Perm [p, q, r] := fun p q r =>
    List.Perm.cons _ (List.Perm.swap _ _ _)
  rcases Nat.lt_or_gt_of_ne nxy with a1 | a1 <;> rcases Nat.lt_or_gt_of_ne nyz with a2 | a2
    <;> rcases Nat.lt_or_gt_of_ne nzx with a3 | a3
  all_goals first
    | omega
    | exact go x y z hx hy hz (by omega) (by omega) (List.Perm.refl _)
    | exact go y x z hy hx hz (by omega) (by omega) (sw12 _ _ _)
    | exact go x z y hx hz hy (by omega) (by omega) (sw23 _ _ _)
    | exact go y z x hy hz hx (by omega) (by omega) ((sw23 _ _ _).trans (sw12 _ _ _))
    | exact go z x y hz hx hy (by omega) (by omega) ((sw12 _ _ _).trans (sw23 _ _ _))
    | exact go z y x hz hy hx (by omega) (by omega)
        ((sw12 _ _ _).trans ((sw23 _ _ _).trans (sw12 _ _ _)))

/-- J(5) in witness form for `m ≥ 104`, speeds `≥ m+1`. -/
theorem wit5_large {m : ℕ} (hm : 104 ≤ m) (ws : List ℕ) (hlen : ws.length = 5)
    (hge : ∀ w ∈ ws, m + 1 ≤ w) : Wit5 m ws := by
  have hm0 : 0 < m := by omega
  set p : ℕ → Bool := fun s => decide (5 * s ≤ m * (m + 4)) with hp
  set S := ws.filter p with hS
  set C := ws.filter (fun s => !p s) with hC
  have perm : (S ++ C).Perm ws := List.filter_append_perm p ws
  have hl : S.length + C.length = 5 := by
    have := perm.length_eq
    rw [List.length_append] at this; omega
  have sS : ∀ s ∈ S, m + 1 ≤ s ∧ 5 * s ≤ m * (m + 4) := by
    intro s hs
    rw [hS, List.mem_filter] at hs
    exact ⟨hge s hs.1, of_decide_eq_true hs.2⟩
  have sC : ∀ s ∈ C, m * (m + 4) < 5 * s := by
    intro s hs
    rw [hC, List.mem_filter] at hs
    have h := hs.2
    simp only [hp, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  have sS' : ∀ s ∈ S, 0 < s ∧ 5 * s ≤ m * (m + 4) := fun s hs =>
    ⟨by have := (sS s hs).1; omega, (sS s hs).2⟩
  refine Wit5.perm ?_ perm
  by_cases c0 : C.length = 0
  · have hCn : C = [] := List.length_eq_zero_iff.1 c0
    rw [hCn, List.append_nil]
    set f : ℕ → Option (Fin 6) := fun s =>
      if h : ∃ a : Fin 6, (m + (a.val + 1)) ∣ s then some h.choose else none with hf
    obtain ⟨i, hi⟩ := five_pivot (S.map f) (by rw [List.length_map]; omega)
    have h6 := i.isLt
    refine ⟨_, pivot_inW (j := i.val + 1) hm0 (by omega) (by omega), fun s hs => ?_⟩
    refine pivot6_good hm0 (by omega) (fun hd => hi ?_)
    refine List.mem_map.2 ⟨s, hs, ?_⟩
    have ex : ∃ a : Fin 6, (m + (a.val + 1)) ∣ s := ⟨i, hd⟩
    simp only [hf, dif_pos ex, Option.some.injEq]
    have hc := ex.choose_spec
    have h1 := ex.choose.isLt
    have s0 := (sS' s hs)
    rcases lt_trichotomy ex.choose.val i.val with g | g | g
    · exact (simple_one5 s0.1 s0.2 (i := ex.choose.val + 1) (j := i.val + 1) (by omega)
        (by omega) (by omega) hc hd).elim
    · exact Fin.ext g
    · exact (simple_one5 s0.1 s0.2 (i := i.val + 1) (j := ex.choose.val + 1) (by omega)
        (by omega) (by omega) hd hc).elim
  by_cases c1 : C.length = 1
  · obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 c1
    rw [hw]
    exact one_big5 hm S (by omega) sS' (sC w (by rw [hw]; simp))
  by_cases c2 : C.length = 2
  · obtain ⟨a, b, hab⟩ := List.length_eq_two.1 c2
    obtain ⟨x, y, z, hxyz⟩ := List.length_eq_three.1 (show S.length = 3 by omega)
    rw [hab, hxyz]
    exact two_big5 hm (sS x (by rw [hxyz]; simp)) (sS y (by rw [hxyz]; simp))
      (sS z (by rw [hxyz]; simp)) (sC a (by rw [hab]; simp)) (sC b (by rw [hab]; simp))
  -- three or more big speeds: measure
  by_contra hno
  have meas := measure5 hm0 S C sS' sC hno
  have sum : (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum ≤ (S.length : ℝ) * 2 := by
    have h := List.sum_le_card_nsmul (S.map (fun s : ℕ => 2 * (m : ℝ) / s)) 2 (by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
      exact ratio2 (sS' s hs).1 (by have := (sS s hs).1; omega))
    rwa [List.length_map, nsmul_eq_mul] at h
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have eS : (S.length : ℝ) = 5 - (C.length : ℝ) := by
    have : (S.length : ℝ) + C.length = 5 := by exact_mod_cast hl
    linarith
  have c3 : (3 : ℝ) ≤ C.length := by exact_mod_cast (show 3 ≤ C.length by omega)
  have c5 : (C.length : ℝ) ≤ 5 := by exact_mod_cast (show C.length ≤ 5 by omega)
  have frac : 20 * (C.length : ℝ) / ((m : ℝ) + 6) < 2 * (C.length : ℝ) - 5 := by
    rw [div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (110 : ℝ) ≤ m + 6 by linarith)
      (show (0:ℝ) ≤ 2 * (C.length : ℝ) - 5 by linarith)
    linarith
  rw [eS] at sum
  linarith

/-- The finite form of J(5) for every `m ≥ 104`, by hand. -/
theorem finOK5_large (m : ℕ) (hm : 104 ≤ m) : FinOK 5 m := by
  intro ws hlen hge
  obtain ⟨t, hI, hg⟩ := wit5_large hm ws hlen hge
  refine ⟨t, ⟨⟨1, m + 5 + 1, m + 5, m * (m + 5 + 1)⟩, by simp [window], ?_, ?_⟩, hg⟩
  · have e : (((1 : ℕ)) : ℝ) / (((m + 5 + 1 : ℕ)) : ℝ) = 1 / ((m : ℝ) + 6) := by
      push_cast; ring
    show (((1 : ℕ)) : ℝ) / (((m + 5 + 1 : ℕ)) : ℝ) ≤ t
    rw [e]; exact hI.1
  · have e : (((m + 5 : ℕ)) : ℝ) / (((m * (m + 5 + 1) : ℕ)) : ℝ)
        = ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) := by
      push_cast; ring
    show t ≤ (((m + 5 : ℕ)) : ℝ) / (((m * (m + 5 + 1) : ℕ)) : ℝ)
    rw [e]; exact hI.2

end LRSpectrumFull.J56
