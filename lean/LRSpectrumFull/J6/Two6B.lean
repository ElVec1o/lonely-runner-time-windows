/- J(6), two big speeds, `m ≥ 141`: four distinct simple speeds with multipliers one or two. -/
import LRSpectrumFull.J6.Two6A

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

def codes : List (ℕ × ℕ) :=
  [(1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
   (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12),
   (2,13), (2,14)]

theorem codes_range : ∀ p ∈ codes, (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 7) ∨
    (p.1 = 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 14) := by decide

theorem codes_spd {m : ℕ} {p : ℕ × ℕ} (hm : 141 ≤ m) (h : p ∈ codes) :
    m + 1 ≤ spd m p ∧ spd m p ≤ 2 * m + 14 := by
  unfold spd
  rcases codes_range p h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a] <;> omega

def covered (cfg : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  cfg.contains (1, j) || cfg.contains (2, 2 * j)

/-- The largest right blocker (for `j = 1` the end of the window counts as `(1, 0)`). -/
def rb (cfg : List (ℕ × ℕ)) (j : ℕ) : Option (ℕ × ℕ) :=
  bif cfg.contains (2, 2 * j - 1) then some (2, 2 * j - 1)
  else bif cfg.contains (1, j - 1) || j == 1 then some (1, j - 1) else none

def lb (cfg : List (ℕ × ℕ)) (j : ℕ) : Option (ℕ × ℕ) :=
  bif cfg.contains (2, 2 * j + 1) then some (2, 2 * j + 1)
  else bif cfg.contains (1, j + 1) then some (1, j + 1) else none

def holeOf (cfg : List (ℕ × ℕ)) (j : ℕ) : Option Dm :=
  match lb cfg j, rb cfg j with
  | some l, some r => some ⟨j, l, r⟩
  | _, _ => none

def blocked (cfg : List (ℕ × ℕ)) : Bool :=
  (List.range' 1 6).all (fun j => covered cfg j || (holeOf cfg j).isSome)

def dems6 (cfg : List (ℕ × ℕ)) : List Dm :=
  ((List.range' 1 6).filter (fun j => !covered cfg j)).filterMap (holeOf cfg)
    ++ (bif covered cfg 7 then [] else [⟨7, (0, 0), (0, 0)⟩])

def exA : List (ℕ × ℕ) := [(1,3), (1,4), (1,6), (2,3)]
def exB : List (ℕ × ℕ) := [(1,1), (1,4), (1,6), (2,5)]

def okCfg (cfg : List (ℕ × ℕ)) : Bool :=
  Nat.ble (cfg.countP (fun p => p.1 == 1)) 1 || !blocked cfg || (elim false [] (dems6 cfg) && elim true [] (dems6 cfg))
    || cfg == exA || cfg == exB

theorem table6 : (codes.sublistsLen 4).all okCfg = true := by decide +kernel

/-- The pivot of index `j` is good for a speed not divisible by `m+j`. -/
theorem covered_serve {m : ℕ} (hm : 0 < m) (S C : List ℕ) (hno : ¬ Wit6 m (S ++ C)) {j : ℕ}
    (hj : 1 ≤ j) (hj7 : j ≤ 7) (hS : ∀ s ∈ S, ¬ (m + j) ∣ s) : ∃ w ∈ C, (m + j) ∣ w := by
  by_contra h
  push Not at h
  refine hno ⟨_, pivot_inW (j := j) hm hj hj7, fun w hw => pivot7_good hm hj7 ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact hS w hw
  · exact h w hw

/-- A speed of the list divisible by `m+j` has code `(1,j)` or `(2,2j)`. -/
theorem code_dvd {m j : ℕ} {p : ℕ × ℕ} (hm : 141 ≤ m) (hp : p ∈ codes) (hj : 1 ≤ j)
    (hj7 : j ≤ 7) (h : (m + j) ∣ spd m p) : p = (1, j) ∨ p = (2, 2 * j) := by
  obtain ⟨a, b⟩ := codes_spd hm hp
  obtain ⟨k, hk⟩ := h
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk; omega
    · exact h
  have k2 : k ≤ 2 := by
    by_contra hc
    have : (m + j) * 3 ≤ (m + j) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  unfold spd at hk
  obtain ⟨p1, p2⟩ := p
  simp only at hk
  have r := codes_range _ hp
  simp only at r
  rcases r with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h <;> subst h r1
    · left; exact Prod.ext rfl (by show p2 = j; omega)
    · omega
  · have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h <;> subst h r1
    · omega
    · right; exact Prod.ext rfl (by show p2 = 2 * j; omega)

theorem not_dvd_of_uncovered {m j : ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hc : ∀ p ∈ cfg, p ∈ codes) (hj : 1 ≤ j) (hj7 : j ≤ 7) (h : covered cfg j = false) :
    ∀ s ∈ cfg.map (spd m), ¬ (m + j) ∣ s := by
  intro s hs hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  unfold covered at h
  rw [Bool.or_eq_false_iff] at h
  rcases code_dvd hm (hc p hp) hj hj7 hd with e | e <;> rw [e] at hp
  · have := List.contains_iff_mem.2 hp
    rw [h.1] at this; exact Bool.noConfusion this
  · have := List.contains_iff_mem.2 hp
    rw [h.2] at this; exact Bool.noConfusion this

/-- Residues `±1` of a coded speed give the blocker codes. -/
theorem code_res {m j : ℕ} {p : ℕ × ℕ} (hm : 141 ≤ m) (hp : p ∈ codes) (hj : 1 ≤ j)
    (hj6 : j ≤ 6) :
    (spd m p % (m + j) = m + j - 1 → p = (2, 2 * j - 1) ∨ p = (1, j - 1)) ∧
      (spd m p % (m + j) = 1 → p = (2, 2 * j + 1) ∨ p = (1, j + 1)) := by
  obtain ⟨a, b⟩ := codes_spd hm hp
  have e := Nat.div_add_mod (spd m p) (m + j)
  have d3 : spd m p / (m + j) < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have r := codes_range _ hp
  obtain ⟨p1, p2⟩ := p
  simp only at r
  have : spd m (p1, p2) / (m + j) = 0 ∨ spd m (p1, p2) / (m + j) = 1
      ∨ spd m (p1, p2) / (m + j) = 2 :=
    (by omega : ∀ k : ℕ, k < 3 → k = 0 ∨ k = 1 ∨ k = 2) _ d3
  constructor <;> intro h <;> rw [h] at e <;> unfold spd at a b e this <;> simp only at a b e this
  · rcases r with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ <;> subst r1 <;>
      rcases this with q | q | q <;> rw [q] at e
    all_goals first
      | omega
      | (right; exact Prod.ext rfl (by show p2 = j - 1; omega))
      | (left; exact Prod.ext rfl (by show p2 = 2 * j - 1; omega))
  · rcases r with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ <;> subst r1 <;>
      rcases this with q | q | q <;> rw [q] at e
    all_goals first
      | omega
      | (right; exact Prod.ext rfl (by show p2 = j + 1; omega))
      | (left; exact Prod.ext rfl (by show p2 = 2 * j + 1; omega))

/-- A chosen blocker has size in `[m, 2m+14]` and dominates every blocker in the list. -/
theorem rb_spec {m j : ℕ} {r : ℕ × ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hc : ∀ p ∈ cfg, p ∈ codes) (hj : 1 ≤ j) (hj6 : j ≤ 6) (h : rb cfg j = some r) :
    (m ≤ spd m r ∧ spd m r ≤ 2 * m + 14) ∧
      ∀ p ∈ cfg, spd m p % (m + j) = m + j - 1 → spd m p ≤ spd m r := by
  have mem2 : cfg.contains (2, 2 * j - 1) = false → ∀ p ∈ cfg, p ≠ (2, 2 * j - 1) := by
    intro f p hp e
    have := List.contains_iff_mem.2 (e ▸ hp)
    rw [f] at this; exact Bool.noConfusion this
  unfold rb at h
  cases h2 : cfg.contains (2, 2 * j - 1)
  · rw [h2, cond_false] at h
    cases h1 : (cfg.contains (1, j - 1) || j == 1)
    · rw [h1] at h; simp at h
    rw [h1, cond_true, Option.some.injEq] at h
    subst h
    refine ⟨by unfold spd; simp only; omega, fun p hp e => ?_⟩
    rcases (code_res hm (hc p hp) hj hj6).1 e with q | q
    · exact absurd q (mem2 h2 p hp)
    · rw [q]
  · rw [h2, cond_true, Option.some.injEq] at h
    subst h
    refine ⟨by unfold spd; simp only; omega, fun p hp e => ?_⟩
    rcases (code_res hm (hc p hp) hj hj6).1 e with q | q
    · rw [q]
    · rw [q]; unfold spd; simp only; omega

theorem lb_spec {m j : ℕ} {l : ℕ × ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hc : ∀ p ∈ cfg, p ∈ codes) (hj : 1 ≤ j) (hj6 : j ≤ 6) (h : lb cfg j = some l) :
    (m ≤ spd m l ∧ spd m l ≤ 2 * m + 14) ∧
      ∀ p ∈ cfg, spd m p % (m + j) = 1 → spd m p ≤ spd m l := by
  have mem2 : cfg.contains (2, 2 * j + 1) = false → ∀ p ∈ cfg, p ≠ (2, 2 * j + 1) := by
    intro f p hp e
    have := List.contains_iff_mem.2 (e ▸ hp)
    rw [f] at this; exact Bool.noConfusion this
  unfold lb at h
  cases h2 : cfg.contains (2, 2 * j + 1)
  · rw [h2, cond_false] at h
    cases h1 : cfg.contains (1, j + 1)
    · rw [h1] at h; simp at h
    rw [h1, cond_true, Option.some.injEq] at h
    subst h
    refine ⟨by unfold spd; simp only; omega, fun p hp e => ?_⟩
    rcases (code_res hm (hc p hp) hj hj6).2 e with q | q
    · exact absurd q (mem2 h2 p hp)
    · rw [q]
  · rw [h2, cond_true, Option.some.injEq] at h
    subst h
    have jb : 2 * j + 1 ≤ 14 := by omega
    refine ⟨by unfold spd; simp only; omega, fun p hp e => ?_⟩
    rcases (code_res hm (hc p hp) hj hj6).2 e with q | q
    · rw [q]
    · rw [q]; unfold spd; simp only; omega

/-- The hole of index `j` lies in the window. -/
theorem holeSet_inW {m j sL sR : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (hL : m + 2 ≤ sL ∨ (m + j + 1 ≤ sL)) (hR : m ≤ sR) {t : ℝ} (h : HoleSet m j sL sR t) :
    InW m t := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have Rr : (m : ℝ) ≤ sR := by exact_mod_cast hR
  have Lr : (m : ℝ) + 2 ≤ sL := by
    have : m + 2 ≤ sL := by omega
    exact_mod_cast this
  have Lr' : (m : ℝ) + 2 ≤ sL := Lr
  have eq : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  have en : ((m + 7 : ℕ) : ℝ) = (m : ℝ) + 7 := by push_cast; ring
  obtain ⟨h1, h2⟩ := h
  rw [eq, en] at h1 h2
  have q0 : (0 : ℝ) < m + j := by linarith
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  have L0 : (0 : ℝ) < sL := by linarith
  have R0 : (0 : ℝ) < sR := by linarith
  have A0 : (0 : ℝ) ≤ 7 - j := by linarith
  constructor
  · refine le_trans ?_ h1
    have b : (7 - j : ℝ) / (((m : ℝ) + 7) * (m + j) * sL)
        ≤ (7 - j) / (((m : ℝ) + 7) * (m + j) * (m + 2)) :=
      div_le_div_of_nonneg_left A0 (by positivity)
        (mul_le_mul_of_nonneg_left Lr (by positivity))
    have e : 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 7)
        = (7 - j) / (((m : ℝ) + 7) * (m + j)) := by
      field_simp; ring
    have c : (7 - j : ℝ) / (((m : ℝ) + 7) * (m + j) * (m + 2))
        ≤ (7 - j) / (((m : ℝ) + 7) * (m + j)) := by
      refine div_le_div_of_nonneg_left A0 (by positivity) ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · refine le_trans h2 ?_
    have b : (7 - j : ℝ) / (((m : ℝ) + 7) * (m + j) * sR)
        ≤ (7 - j) / (((m : ℝ) + 7) * (m + j) * m) :=
      div_le_div_of_nonneg_left A0 (by positivity)
        (mul_le_mul_of_nonneg_left Rr (by positivity))
    have e : ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7))
          - (1 / ((m : ℝ) + j) + (7 - j) / (((m : ℝ) + 7) * (m + j) * m))
        = ((j : ℝ) - 1) * (m + 7) / (m * ((m : ℝ) + 7) * (m + j)) := by
      field_simp; ring
    have : 0 ≤ ((j : ℝ) - 1) * (m + 7) / (m * ((m : ℝ) + 7) * (m + j)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

theorem lb_big {m j : ℕ} {l : ℕ × ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ)) (hj : 1 ≤ j)
    (h : lb cfg j = some l) : m + j + 1 ≤ spd m l := by
  unfold lb at h
  cases h2 : cfg.contains (2, 2 * j + 1)
  · rw [h2, cond_false] at h
    cases h1 : cfg.contains (1, j + 1)
    · rw [h1] at h; simp at h
    rw [h1, cond_true, Option.some.injEq] at h
    subst h; unfold spd; simp only; omega
  · rw [h2, cond_true, Option.some.injEq] at h
    subst h; unfold spd; simp only; omega

/-- A hole of a configuration forces one of the two big speeds to be a bounded witness. -/
theorem cfg_hole {m j x y : ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hc : ∀ p ∈ cfg, p ∈ codes) (hj : 1 ≤ j) (hj6 : j ≤ 6) (hu : covered cfg j = false)
    {l r : ℕ × ℕ} (hl : lb cfg j = some l) (hr : rb cfg j = some r)
    (hx : 0 < x) (hy : 0 < y) (hno : ¬ Wit6 m (cfg.map (spd m) ++ [x, y])) :
    (∀ t, HoleSet m j (spd m l) (spd m r) t →
        ¬ (Good (m + 7) (x * t) ∧ Good (m + 7) (y * t))) ∧
      ((m ≤ spd m l ∧ spd m l ≤ 2 * m + 14) ∧ (m ≤ spd m r ∧ spd m r ≤ 2 * m + 14)) := by
  obtain ⟨⟨l1, l2⟩, ld⟩ := lb_spec hm cfg hc hj hj6 hl
  obtain ⟨⟨r1, r2⟩, rd⟩ := rb_spec hm cfg hc hj hj6 hr
  have lbig := lb_big hm cfg hj hl
  have nd := not_dvd_of_uncovered hm cfg hc hj (by omega) hu
  refine ⟨?_, ⟨l1, l2⟩, r1, r2⟩
  intro t ht g
  refine hno ⟨t, holeSet_inW hm hj hj6 (Or.inr lbig) r1 ht, fun w hw => ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b⟩ := codes_spd hm (hc p hp)
    exact good_on_hole hm hj hj6 a b (nd _ (List.mem_map_of_mem hp)) l1 r1
      (rd p hp) (ld p hp) ht.1 ht.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [g.1, g.2]

/-- A free side of a pivot gives an interval too long for two big speeds. -/
theorem free_side {m x y : ℕ} (hm : 141 ≤ m) (S : List ℕ) (a : ℝ)
    (hbx : m * (m + 5) < 6 * x) (hby : m * (m + 5) < 6 * y)
    (hI : ∀ t ∈ Icc a (a + 1 / (2 * ((m : ℝ) + 7) ^ 2)), InW m t)
    (hS : ∀ t ∈ Icc a (a + 1 / (2 * ((m : ℝ) + 7) ^ 2)), ∀ s ∈ S, Good (m + 7) (s * t)) :
    Wit6 m (S ++ [x, y]) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  refine long_wit (by omega) S [x, y] ?_ a _ (by positivity) hI hS ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  · have e : 1 / (2 * ((m : ℝ) + 7) ^ 2) * ((m : ℝ) + 7 - 2 * (([x, y].length : ℕ) : ℝ))
        * ((m : ℝ) + 7) * m = ((m : ℝ) + 3) * m / (2 * ((m : ℝ) + 7)) := by
      simp only [List.length_cons, List.length_nil]
      push_cast; field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]
    simp only [List.length_cons, List.length_nil]
    push_cast
    nlinarith

/-- Margins of a coded non-blocker side are at least `1/(2N²)`. -/
theorem wide {m j s r : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6) (s0 : 0 < s)
    (hs2 : s ≤ 2 * m + 14) (u : ℝ) (hu : ((m + j : ℕ) : ℝ) + 2 * 0 ≤ u * ((m + 7 : ℕ) : ℝ))
    (h2 : 2 ≤ u) :
    1 / (2 * ((m : ℝ) + 7) ^ 2) ≤ (u / ((m + j : ℕ) : ℝ) - 1 / ((m + 7 : ℕ) : ℝ)) / s := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have eq : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  have en : ((m + 7 : ℕ) : ℝ) = (m : ℝ) + 7 := by push_cast; ring
  have sr : (0 : ℝ) < s := by exact_mod_cast s0
  have sr2 : (s : ℝ) ≤ 2 * ((m : ℝ) + 7) := by
    have : (s : ℝ) ≤ 2 * m + 14 := by exact_mod_cast hs2
    linarith
  rw [eq, en]
  have q0 : (0 : ℝ) < m + j := by linarith
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  have e : (u / ((m : ℝ) + j) - 1 / ((m : ℝ) + 7)) / s
      = (u * (m + 7) - (m + j)) / ((m + j) * (m + 7) * s) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have a : (m : ℝ) + 7 ≤ u * (m + 7) - (m + j) := by
    have := mul_le_mul_of_nonneg_right h2 n0.le
    linarith
  have b : ((m : ℝ) + j) * (m + 7) * s ≤ (m + 7) * (m + 7) * (2 * (m + 7)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) n0.le) sr2 sr.le (by positivity)
  have c := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2 * ((m : ℝ) + 7) ^ 2 by positivity)
  nlinarith

theorem gap_le {m j k : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hk : k = j + 1) (hk7 : k ≤ 7) :
    1 / (2 * ((m : ℝ) + 7) ^ 2) ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + k) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk7r : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
  have ek : (k : ℝ) = j + 1 := by rw [hk]; push_cast; ring
  have e : 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + k) = 1 / ((m + j) * (m + k)) := by
    rw [ek]
    have : (m : ℝ) + j ≠ 0 := by positivity
    have : (m : ℝ) + (j + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [e]
  refine one_div_le_one_div_of_le (by rw [ek]; positivity) ?_
  have a : ((m : ℝ) + j) * (m + k) ≤ (m + 7) * (m + 7) :=
    mul_le_mul (by linarith) (by linarith) (by rw [ek]; positivity) (by positivity)
  nlinarith

/-- Without a witness every uncovered pivot is blocked on both sides. -/
theorem cfg_blocked {m x y : ℕ} (hm : 141 ≤ m) (cfg : List (ℕ × ℕ))
    (hc : ∀ p ∈ cfg, p ∈ codes) (hbx : m * (m + 5) < 6 * x) (hby : m * (m + 5) < 6 * y)
    (hno : ¬ Wit6 m (cfg.map (spd m) ++ [x, y])) : blocked cfg = true := by
  unfold blocked
  rw [List.all_eq_true]
  intro j hj
  rw [List.mem_range'_1] at hj
  have hj1 : 1 ≤ j := hj.1
  have hj6 : j ≤ 6 := by omega
  rw [Bool.or_eq_true]
  cases hu : covered cfg j
  swap
  · exact Or.inl rfl
  right
  have nd := not_dvd_of_uncovered hm cfg hc hj1 (by omega) hu
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  set g : ℝ := 1 / (2 * ((m : ℝ) + 7) ^ 2) with hg
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have eq : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  have pj := pivot_inW (m := m) (j := j) (by omega) hj1 (by omega)
  -- the right side
  have R : ∃ r, rb cfg j = some r := by
    by_contra hR
    have hR' : rb cfg j = none := by
      cases h : rb cfg j with
      | none => rfl
      | some r => exact (hR ⟨r, h⟩).elim
    unfold rb at hR'
    cases h2 : cfg.contains (2, 2 * j - 1)
    swap
    · rw [h2] at hR'; simp at hR'
    rw [h2, cond_false] at hR'
    cases h1 : (cfg.contains (1, j - 1) || j == 1)
    swap
    · rw [h1] at hR'; simp at hR'
    rw [Bool.or_eq_false_iff] at h1
    have j2 : 2 ≤ j := by
      have := beq_eq_false_iff_ne.1 h1.2; omega
    have pk := pivot_inW (m := m) (j := j - 1) (by omega) (by omega) (by omega)
    have gp := gap_le (m := m) (j := j - 1) (k := j) hm (by omega) (by omega) (by omega)
    refine hno (free_side hm (cfg.map (spd m)) (1 / ((m : ℝ) + j)) hbx hby ?_ ?_)
    · intro t ht
      exact ⟨le_trans pj.1 ht.1, le_trans ht.2 (le_trans (by linarith) pk.2)⟩
    · intro t ht s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      obtain ⟨a, b⟩ := codes_spd hm (hc p hp)
      have s0 : 0 < spd m p := by omega
      have hr0 : 0 < spd m p % (m + j) := Nat.pos_of_ne_zero
        (fun h => nd _ (List.mem_map_of_mem hp) (Nat.dvd_of_mod_eq_zero h))
      have hr1 : spd m p % (m + j) < m + j := Nat.mod_lt _ (by omega)
      have nb : spd m p % (m + j) ≠ m + j - 1 := by
        intro h
        rcases (code_res hm (hc p hp) hj1 hj6).1 h with e | e <;> rw [e] at hp
        · have := List.contains_iff_mem.2 hp
          rw [h2] at this; exact Bool.noConfusion this
        · have := List.contains_iff_mem.2 hp
          rw [h1.1] at this; exact Bool.noConfusion this
      refine margin (N := m + 7) (q := m + j) (k := spd m p / (m + j))
        (r := spd m p % (m + j)) (by omega) (by omega) s0
        (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm) ?_ ?_
      · refine le_trans (sub_le_self _ ?_) (by rw [eq]; exact ht.1)
        refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < m + 7 by omega))
          (by exact_mod_cast (show 0 < m + j by omega)), one_mul]
        have : m + j ≤ spd m p % (m + j) * (m + 7) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hr0)
        exact_mod_cast this
      · refine le_trans ht.2 ?_
        rw [eq]
        refine add_le_add (le_refl _) ?_
        have two : (2 : ℝ) ≤ ((m + j : ℕ) : ℝ) - ((spd m p % (m + j) : ℕ) : ℝ) := by
          have h : spd m p % (m + j) + 2 ≤ m + j := by omega
          have : ((spd m p % (m + j) : ℕ) : ℝ) + 2 ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        have w := wide (m := m) (j := j) (s := spd m p) (r := 0) hm hj1 hj6 s0 b _ (by
          rw [mul_zero, add_zero]
          have n1 : (0:ℝ) ≤ ((m + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_right two n1
          have e : ((m + j : ℕ) : ℝ) ≤ 2 * ((m + 7 : ℕ) : ℝ) := by
            have : m + j ≤ 2 * (m + 7) := by omega
            exact_mod_cast this
          linarith) two
        rw [eq] at w
        exact w
  have L : ∃ l, lb cfg j = some l := by
    by_contra hL
    have hL' : lb cfg j = none := by
      cases h : lb cfg j with
      | none => rfl
      | some l => exact (hL ⟨l, h⟩).elim
    unfold lb at hL'
    cases h2 : cfg.contains (2, 2 * j + 1)
    swap
    · rw [h2] at hL'; simp at hL'
    rw [h2, cond_false] at hL'
    cases h1 : cfg.contains (1, j + 1)
    swap
    · rw [h1] at hL'; simp at hL'
    have pk := pivot_inW (m := m) (j := j + 1) (by omega) (by omega) (by omega)
    have gp := gap_le (m := m) (j := j) (k := j + 1) hm hj1 rfl (by omega)
    have ea : (1 / ((m : ℝ) + j) - g) + g = 1 / ((m : ℝ) + j) := by ring
    refine hno (free_side hm (cfg.map (spd m)) (1 / ((m : ℝ) + j) - g) hbx hby ?_ ?_)
    · intro t ht
      rw [← hg, ea] at ht
      exact ⟨le_trans pk.1 (le_trans (by linarith) ht.1), le_trans ht.2 pj.2⟩
    · intro t ht s hs
      rw [← hg, ea] at ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      obtain ⟨a, b⟩ := codes_spd hm (hc p hp)
      have s0 : 0 < spd m p := by omega
      have hr0 : 0 < spd m p % (m + j) := Nat.pos_of_ne_zero
        (fun h => nd _ (List.mem_map_of_mem hp) (Nat.dvd_of_mod_eq_zero h))
      have hr1 : spd m p % (m + j) < m + j := Nat.mod_lt _ (by omega)
      have nb : spd m p % (m + j) ≠ 1 := by
        intro h
        rcases (code_res hm (hc p hp) hj1 hj6).2 h with e | e <;> rw [e] at hp
        · have := List.contains_iff_mem.2 hp
          rw [h2] at this; exact Bool.noConfusion this
        · have := List.contains_iff_mem.2 hp
          rw [h1] at this; exact Bool.noConfusion this
      refine margin (N := m + 7) (q := m + j) (k := spd m p / (m + j))
        (r := spd m p % (m + j)) (by omega) (by omega) s0
        (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm) ?_ ?_
      · refine le_trans ?_ ht.1
        rw [eq]
        refine sub_le_sub_left ?_ _
        have two : (2 : ℝ) ≤ ((spd m p % (m + j) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ spd m p % (m + j) by omega)
        have w := wide (m := m) (j := j) (s := spd m p) (r := 0) hm hj1 hj6 s0 b _ (by
          rw [mul_zero, add_zero]
          have n1 : (0:ℝ) ≤ ((m + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_right two n1
          have e : ((m + j : ℕ) : ℝ) ≤ 2 * ((m + 7 : ℕ) : ℝ) := by
            have : m + j ≤ 2 * (m + 7) := by omega
            exact_mod_cast this
          linarith) two
        rw [eq] at w
        exact w
      · refine le_trans (by rw [eq]; exact ht.2) (le_add_of_nonneg_right ?_)
        refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
        have h : spd m p % (m + j) + 1 ≤ m + j := by omega
        have one : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) - ((spd m p % (m + j) : ℕ) : ℝ) := by
          have : ((spd m p % (m + j) : ℕ) : ℝ) + 1 ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        have q0 : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < m + j by omega)
        have h7 : (1 : ℝ) / ((m + 7 : ℕ) : ℝ) ≤ 1 / ((m + j : ℕ) : ℝ) :=
          one_div_le_one_div_of_le q0 (by exact_mod_cast (show m + j ≤ m + 7 by omega))
        exact le_trans h7 (div_le_div_of_nonneg_right one q0.le)
  obtain ⟨r, hr⟩ := R
  obtain ⟨l, hl⟩ := L
  unfold holeOf
  rw [hl, hr]
  rfl

end LRSpectrumFull.J6
