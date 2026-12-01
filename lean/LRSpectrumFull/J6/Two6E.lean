/- J(6), two big speeds, `m ≥ 141`: the four coded speeds. -/
import LRSpectrumFull.J6.Two6D

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- Exceptional configuration `{m+1, m+4, m+6, 2m+5}`. -/
theorem exB_kill {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y)
    (s2 : Serves false m ⟨2, (2,5), (1,1)⟩ x ∨ Serves false m ⟨2, (2,5), (1,1)⟩ y)
    (s3 : Serves false m ⟨3, (1,4), (2,5)⟩ x ∨ Serves false m ⟨3, (1,4), (2,5)⟩ y)
    (s5 : Serves false m ⟨5, (1,6), (1,4)⟩ x ∨ Serves false m ⟨5, (1,6), (1,4)⟩ y)
    (s7 : (m + 7) ∣ x ∨ (m + 7) ∣ y)
    (cov : ∀ t, HoleSet m 2 (spd m (2,5)) (spd m (1,1)) t →
      ¬ (Good (m + 7) (x * t) ∧ Good (m + 7) (y * t))) : False := by
  have core : ∀ u v : ℕ, 0 < u → 0 < v →
      (∀ t, HoleSet m 2 (spd m (2,5)) (spd m (1,1)) t →
        ¬ (Good (m + 7) (u * t) ∧ Good (m + 7) (v * t))) →
      Serves false m ⟨5, (1,6), (1,4)⟩ v → Serves false m ⟨2, (2,5), (1,1)⟩ v →
      Serves false m ⟨3, (1,4), (2,5)⟩ u → (m + 7) ∣ u → False := by
    intro u v u0 v0 cuv v5 v2 u3 u7
    have t2 : ∀ w, Serves false m ⟨2, (2,5), (1,1)⟩ w → w * 5 ≤ (m + 2) * (2 * m + 5) := by
      intro w s
      have b : Tight m 2 (spd m (2,5)) (spd m (1,1)) w := s.2 rfl
      rcases b with b | b
      · exact b
      · refine le_trans b (Nat.mul_le_mul_left _ ?_)
        unfold spd; simp only; omega
    have t3 : ∀ w, Serves false m ⟨3, (1,4), (2,5)⟩ w → w * 4 ≤ (m + 3) * (2 * m + 5) := by
      intro w s
      have b : Tight m 3 (spd m (1,4)) (spd m (2,5)) w := s.2 rfl
      rcases b with b | b
      · refine le_trans b (Nat.mul_le_mul_left _ ?_)
        unfold spd; simp only; omega
      · exact b
    have v2d : (m + 2) ∣ v := v2.1
    have v5d : (m + 5) ∣ v := v5.1
    have u3d : (m + 3) ∣ u := u3.1
    have g1 := gcd_lower (q := m + 2) (p := m + 5) (g := Nat.gcd (m + 2) (m + 5))
      (A := (m + 5) * 5) (B := 2 * m + 5) (c := 5) (by omega) rfl v0 v2d v5d (t2 v v2) rfl
    have d1 : Nat.gcd (m + 2) (m + 5) ∣ 3 := gcd_mod (by omega) rfl
    have g13 : Nat.gcd (m + 2) (m + 5) = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).1 d1 with h | h
      · rw [h] at g1; omega
      · exact h
    have vlow : (m + 2) * (m + 5) ≤ 3 * v := g13 ▸ prod_le_gcd v0 v2d v5d
    have g2 := gcd_lower (q := m + 3) (p := m + 7) (g := Nat.gcd (m + 3) (m + 7))
      (A := (m + 7) * 4) (B := 2 * m + 5) (c := 4) (by omega) rfl u0 u3d u7 (t3 u u3) rfl
    have d2 : Nat.gcd (m + 3) (m + 7) ∣ 4 := gcd_mod (by omega) rfl
    have g24 : Nat.gcd (m + 3) (m + 7) = 4 := by
      have le := Nat.le_of_dvd (by norm_num) d2
      have : 3 ≤ Nat.gcd (m + 3) (m + 7) := by
        by_contra h
        have : Nat.gcd (m + 3) (m + 7) * (2 * m + 5) ≤ 2 * (2 * m + 5) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have : Nat.gcd (m + 3) (m + 7) = 3 ∨ Nat.gcd (m + 3) (m + 7) = 4 := by omega
      rcases this with h | h
      · rw [h] at d2; omega
      · exact h
    have four : 4 ∣ m + 3 := g24 ▸ Nat.gcd_dvd_left _ _
    have lcm4 : Nat.lcm (m + 3) (m + 7) * 4 = (m + 3) * (m + 7) := by
      rw [Nat.mul_comm, ← g24]; exact Nat.gcd_mul_lcm _ _
    have uexact : u * 4 = (m + 3) * (m + 7) := by
      obtain ⟨c, hc⟩ := Nat.lcm_dvd u3d u7
      have c1 : c = 1 := by
        have c0 : c ≠ 0 := by
          intro h; rw [h, Nat.mul_zero] at hc; omega
        by_contra hc1
        have h2 : Nat.lcm (m + 3) (m + 7) * 2 ≤ u := by
          rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
        have h3 := t3 u u3
        have h4 : (m + 3) * (2 * m + 5) < (m + 3) * (2 * (m + 7)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have h5 : (m + 3) * (2 * (m + 7)) = 2 * ((m + 3) * (m + 7)) := by ring
        omega
      rw [c1, Nat.mul_one] at hc
      rw [hc, lcm4]
    obtain ⟨f, hf⟩ := four
    obtain ⟨k, hk⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    have hmk : m = 4 * k + 1 := by omega
    have ur : (u : ℝ) * 4 = ((m : ℝ) + 3) * ((m : ℝ) + 7) := by exact_mod_cast uexact
    have good : ∀ t, HoleSet m 2 (spd m (2,5)) (spd m (1,1)) t →
        Good (m + 7) ((u : ℝ) * t) := by
      intro t ht
      refine fam_good (m := m) (j := 2) (sL := spd m (2,5)) (sR := spd m (1,1)) (u := u)
        (h := 4) (w := m + 7) (a := 5) (k := ((k + 2 : ℕ) : ℤ)) (c := 1 / 4)
        (e := 5 / (4 * ((m + 2 : ℕ) : ℝ))) hm (by norm_num) le_rfl
        (by unfold spd; simp only; omega) (by unfold spd; simp only; omega)
        (by unfold spd; simp only; omega) (by norm_num) le_rfl
        (by
          push_cast
          linear_combination ur) le_rfl ?_ (by positivity) ?_ (by norm_num) le_rfl ht
      · have mk : (m : ℝ) = 4 * (k : ℝ) + 1 := by exact_mod_cast hmk
        have eu : (u : ℝ) = ((m : ℝ) + 3) * ((m : ℝ) + 7) / 4 := by linarith
        push_cast
        rw [eu, mk]
        have : (4 : ℝ) * k + 1 + 2 ≠ 0 := by positivity
        field_simp
        ring
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (141 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 141 ≤ m + 2 by omega)
        linarith
    have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
    have eL : ((spd m (2,5) : ℕ) : ℝ) = 2 * m + 5 := by unfold spd; push_cast; ring
    have eR : ((spd m (1,1) : ℕ) : ℝ) = m + 1 := by unfold spd; push_cast; ring
    have e2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have e7 : ((m + 7 : ℕ) : ℝ) = (m : ℝ) + 7 := by push_cast; ring
    have m0 : (0 : ℝ) < m := by linarith
    have q0 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have q1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
    have L0 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by linarith
    have vr : ((m : ℝ) + 2) * ((m : ℝ) + 5) ≤ 3 * v := by exact_mod_cast vlow
    refine hole_kill (m := m) (j := 2) v0 cuv good _ _ rfl rfl ?_ ?_
    · have a : (0:ℝ) ≤ (7 - ((2:ℕ):ℝ)) /
          (((m + 7 : ℕ) : ℝ) * (m + 2 : ℕ) * (spd m (2,5) : ℕ)) :=
        div_nonneg (by norm_num) (by positivity)
      have b : (0:ℝ) ≤ (7 - ((2:ℕ):ℝ)) /
          (((m + 7 : ℕ) : ℝ) * (m + 2 : ℕ) * (spd m (1,1) : ℕ)) :=
        div_nonneg (by norm_num) (by positivity)
      linarith
    · rw [eL, eR, e2, e7]
      have e : (1 / ((m : ℝ) + 2) + (7 - ((2:ℕ):ℝ)) / (((m : ℝ) + 7) * (m + 2) * (m + 1))
            - (1 / ((m : ℝ) + 2)
              - (7 - ((2:ℕ):ℝ)) / (((m : ℝ) + 7) * (m + 2) * (2 * m + 5))))
            * (((m : ℝ) + 7) * v)
          = 15 * v / (((m : ℝ) + 1) * (2 * m + 5)) := by
        push_cast; field_simp; ring
      rw [e, le_div_iff₀ (mul_pos q1 L0)]
      nlinarith
  have cov' : ∀ t, HoleSet m 2 (spd m (2,5)) (spd m (1,1)) t →
      ¬ (Good (m + 7) (y * t) ∧ Good (m + 7) (x * t)) := fun t ht g => cov t ht ⟨g.2, g.1⟩
  have kill : ∀ (d : Dm) (o v : ℕ), 0 < v → viol false d o = true → Serves false m d v →
      (m + o) ∣ v → False := fun d o v v0 h a b => lin_dvd hm v0 h a b
  rcases s5 with s5 | s5 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
    rcases s7 with s7 | s7
  all_goals first
    | exact kill _ 3 _ (by assumption) (by decide) s2 s3.1
    | exact kill _ 2 _ (by assumption) (by decide) s3 s2.1
    | exact kill _ 5 _ (by assumption) (by decide) s2 s5.1
    | exact kill _ 2 _ (by assumption) (by decide) s5 s2.1
    | exact kill _ 7 _ (by assumption) (by decide) s2 s7
    | exact kill _ 5 _ (by assumption) (by decide) s3 s5.1
    | exact kill _ 3 _ (by assumption) (by decide) s5 s3.1
    | exact kill _ 7 _ (by assumption) (by decide) s3 s7
    | exact kill _ 7 _ (by assumption) (by decide) s5 s7
    | exact core y x hy hx cov' s5 s2 s3 s7
    | exact core x y hx hy cov s5 s2 s3 s7

/-- A hole and its two blockers give the geometric alternative. -/
theorem geo_hole {m x y : ℕ} {d : Dm} (hm : 141 ≤ m) (hj : 1 ≤ d.j) (hj6 : d.j ≤ 6)
    (hx : 0 < x) (hy : 0 < y)
    (hL : m ≤ spd m d.L ∧ spd m d.L ≤ 2 * m + 14)
    (hR : m ≤ spd m d.R ∧ spd m d.R ≤ 2 * m + 14)
    (cov : ∀ t, HoleSet m d.j (spd m d.L) (spd m d.R) t →
      ¬ (Good (m + 7) (x * t) ∧ Good (m + 7) (y * t))) : Geo m x y d := by
  refine Or.inl ⟨?_, hj6, hL.2, hR.2, hole_demand hm hj hj6 hL.1 hL.2 hR.1 hR.2 hx hy cov⟩
  unfold isHole
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  exact ⟨hj, hj6⟩

theorem elim_geo {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y) (ds : List Dm)
    (g : ∀ d ∈ ds, Geo m x y d) (e1 : elim false [] ds = true)
    (e2 : elim true [] ds = true) : False := by
  refine elim_sound (f := false) hm hx hy ds [] (by simp) (fun d hd => ?_) e1
  rcases geo_tight hm hx hy ds g e2 d hd with h | h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- **Four coded speeds**, at least two of multiplier one, and two big speeds. -/
theorem four_two {m x y : ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hcfg : cfg ∈ codes.sublistsLen 4) (h2 : 2 ≤ cfg.countP (fun p => p.1 == 1))
    (hbx : m * (m + 5) < 6 * x) (hby : m * (m + 5) < 6 * y) :
    Wit6 m (cfg.map (spd m) ++ [x, y]) := by
  by_contra hno
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hc : ∀ p ∈ cfg, p ∈ codes :=
    fun p hp => (List.mem_sublistsLen.1 hcfg).1.subset hp
  have ok := List.all_eq_true.1 table6 cfg hcfg
  have bl := cfg_blocked hm cfg hc hbx hby hno
  have seven : covered cfg 7 = false → (m + 7) ∣ x ∨ (m + 7) ∣ y := by
    intro h
    obtain ⟨w, hw, hd⟩ := covered_serve (m := m) (by omega) (cfg.map (spd m)) [x, y] hno
      (j := 7) (by norm_num) le_rfl
      (not_dvd_of_uncovered hm cfg hc (by norm_num) le_rfl h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [Or.inl hd, Or.inr hd]
  have geo : ∀ d ∈ dems6 cfg, Geo m x y d := by
    intro d hd
    unfold dems6 at hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 hd
      rw [List.mem_filter, List.mem_range'_1] at hj
      obtain ⟨⟨j1, j7⟩, hu⟩ := hj
      have hu' : covered cfg j = false := by simpa using hu
      unfold holeOf at h
      cases hl : lb cfg j with
      | none => rw [hl] at h; simp at h
      | some l =>
        cases hr : rb cfg j with
        | none => rw [hl, hr] at h; simp at h
        | some r =>
          rw [hl, hr] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨cv, a, b⟩ := cfg_hole hm cfg hc j1 (by omega) hu' hl hr hx hy hno
          exact geo_hole (d := ⟨j, l, r⟩) hm j1 (by show j ≤ 6; omega) hx hy a b cv
    · cases h : covered cfg 7
      swap
      · rw [h] at hd; simp at hd
      rw [h] at hd
      simp only [cond_false, List.mem_singleton] at hd
      subst hd
      exact Or.inr ⟨rfl, seven h⟩
  unfold okCfg at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true',
    beq_iff_eq] at ok
  rcases ok with (((ok | ok) | ok) | ok) | ok
  · omega
  · rw [bl] at ok; exact Bool.noConfusion ok
  · exact elim_geo hm hx hy _ geo ok.1 ok.2
  · subst ok
    have e : dems6 exA = [⟨1, (2,3), (1,0)⟩, ⟨2, (1,3), (2,3)⟩, ⟨5, (1,6), (1,4)⟩,
        ⟨7, (0,0), (0,0)⟩] := by rfl
    have et : elim true [] (dems6 exA) = true := by decide
    have s := geo_tight hm hx hy _ geo et
    rw [e] at s
    have s7 : (m + 7) ∣ x ∨ (m + 7) ∣ y := seven (by decide)
    have c1 := cfg_hole hm exA hc (j := 1) le_rfl (by norm_num) (by decide)
      (l := (2,3)) (r := (1,0)) (by rfl) (by rfl) hx hy hno
    exact exA_kill hm hx hy (s _ (by simp)) (s _ (by simp)) (s _ (by simp)) s7 c1.1
  · subst ok
    have e : dems6 exB = [⟨2, (2,5), (1,1)⟩, ⟨3, (1,4), (2,5)⟩, ⟨5, (1,6), (1,4)⟩,
        ⟨7, (0,0), (0,0)⟩] := by rfl
    have et : elim true [] (dems6 exB) = true := by decide
    have s := geo_tight hm hx hy _ geo et
    rw [e] at s
    have s7 : (m + 7) ∣ x ∨ (m + 7) ∣ y := seven (by decide)
    have c2 := cfg_hole hm exB hc (j := 2) (by norm_num) (by norm_num) (by decide)
      (l := (2,5)) (r := (1,1)) (by rfl) (by rfl) hx hy hno
    exact exB_kill hm hx hy (s _ (by simp)) (s _ (by simp)) (s _ (by simp)) s7 c2.1

end LRSpectrumFull.J6
