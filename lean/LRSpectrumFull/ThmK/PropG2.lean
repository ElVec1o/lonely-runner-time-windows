/- Theorem K, sharpened spoil bound.  For every speed `w` (not divisible by `q`, or divisible
and with `1 ≤ N w ρ`) the total bad measure of `w` on the segments `[a/q + ρ, a/q + R]`,
`a` ranging over units mod `q`, is at most `2 q R / N`.  No density term. -/
import LRSpectrumFull.ThmK.PropG

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 Finset MeasureTheory Set

/-- Length of `[0, y] ∩ [0, P]`. -/
noncomputable def clip (P y : ℝ) : ℝ := max 0 (min P y)

theorem clip_nonneg (P y : ℝ) : 0 ≤ clip P y := le_max_left _ _

/-- Consecutive blocks of length `P` are disjoint. -/
theorem clip_add {A B y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    clip A y + clip B (y - A) = clip (A + B) y := by
  unfold clip
  rcases le_total y 0 with h0 | h0
  · rw [max_eq_left (le_trans (min_le_right _ _) h0),
      max_eq_left (le_trans (min_le_right _ _) (by linarith : y - A ≤ 0)),
      max_eq_left (le_trans (min_le_right _ _) h0), add_zero]
  rcases le_total y A with h1 | h1
  · rw [min_eq_right h1, min_eq_right (by linarith : y ≤ A + B), max_eq_right h0,
      max_eq_left (le_trans (min_le_right _ _) (by linarith : y - A ≤ 0)), add_zero]
  rw [min_eq_left h1, max_eq_right hA]
  rcases le_total (y - A) B with h2 | h2
  · rw [min_eq_right h2, min_eq_right (by linarith : y ≤ A + B),
      max_eq_right (by linarith : 0 ≤ y - A), max_eq_right h0]
    ring
  · rw [min_eq_left h2, min_eq_left (by linarith : A + B ≤ y), max_eq_right hB,
      max_eq_right (by linarith : 0 ≤ A + B)]

theorem sum_clip_le {P y : ℝ} (hP : 0 ≤ P) (hy : 0 ≤ y) (n : ℕ) :
    ∑ i ∈ Finset.range n, clip P (y - i * P) ≤ y := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, clip P (y - i * P) = clip (n * P) y := by
    intro n
    induction n with
    | zero => simp [clip]
    | succ n ih =>
      rw [sum_range_succ, ih, clip_add (mul_nonneg (Nat.cast_nonneg n) hP) hP]
      congr 1
      push_cast; ring
  rw [key]
  exact max_le hy (min_le_right _ _)

/-- **Block comparison**: a bump of length `β` clipped at `x` is at most `β/P` times its own
block of length `P` clipped at `x`.  The block starts at the bump start if `P ≤ β` and ends
at the bump end if `β ≤ P`. -/
theorem bump_le_block {P β x lo : ℝ} (hP : 0 < P) (hβ : 0 ≤ β) :
    clip β (x - lo) ≤ β / P * clip P (x - (lo - max 0 (P - β))) := by
  have hc : 0 ≤ β / P := div_nonneg hβ hP.le
  refine max_le (mul_nonneg hc (clip_nonneg _ _)) ?_
  rcases le_total (min β (x - lo)) 0 with h0 | h0
  · exact le_trans h0 (mul_nonneg hc (clip_nonneg _ _))
  have hx : 0 ≤ x - lo := le_trans h0 (min_le_right _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hP]
  rcases le_total P β with h | h
  · rw [max_eq_left (by linarith : P - β ≤ 0), sub_zero]
    unfold clip
    rw [max_eq_right (le_min hP.le hx)]
    rcases le_total (x - lo) P with h1 | h1
    · rw [min_eq_right h1, min_eq_right (le_trans h1 h), mul_comm β]
      exact mul_le_mul_of_nonneg_left h hx
    · rw [min_eq_left h1]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le
  · rw [max_eq_right (by linarith : 0 ≤ P - β)]
    have e : x - (lo - (P - β)) = (x - lo) + (P - β) := by ring
    rw [e]
    unfold clip
    rw [max_eq_right (le_min hP.le (by linarith))]
    rcases le_total (x - lo) β with h1 | h1
    · rw [min_eq_right h1, min_eq_right (by linarith : x - lo + (P - β) ≤ P)]
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ P - β)]
    · rw [min_eq_left h1, min_eq_left (by linarith : P ≤ x - lo + (P - β))]

/-- **Bumps lemma**: the bumps of length `2/N` centred at `j/p`, `j ≥ 1` (`p < N`), have total
length at most `2 p x / N` below `x`. -/
theorem sum_bumps {N p : ℕ} (hp : 0 < p) (hpN : p < N) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, clip (2 / N) (x - ((j : ℝ) / p - 1 / N))
      ≤ 2 * p / N * x := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_trans hp hpN)
  set P : ℝ := 1 / p with hPdef
  set β : ℝ := 2 / N with hβdef
  have hP : 0 < P := by positivity
  have hβ : 0 ≤ β := by positivity
  have hc : β / P = 2 * p / N := by rw [hPdef, hβdef]; field_simp
  set s : ℝ := P - 1 / N - max 0 (P - β) with hs
  have hs0 : 0 ≤ s := by
    have h1 : 1 / (N : ℝ) < P :=
      one_div_lt_one_div_of_lt hpr (by exact_mod_cast hpN)
    have h2 : β = 1 / N + 1 / N := by rw [hβdef]; ring
    have h3 : max 0 (P - β) ≤ P - 1 / N := by
      refine max_le (by linarith) ?_
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
    rw [hs]; linarith
  have himg : Finset.Icc 1 n = (Finset.range n).image (fun i => i + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [himg, sum_image (fun a _ b _ h => by omega)]
  have hle : ∀ i ∈ Finset.range n, clip β (x - (((i + 1 : ℕ) : ℝ) / p - 1 / N))
      ≤ 2 * p / N * clip P (max 0 (x - s) - i * P) := by
    intro i _
    have h := bump_le_block (x := x) (lo := ((i + 1 : ℕ) : ℝ) / p - 1 / N) hP hβ
    rw [hc] at h
    refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold clip
    refine max_le_max le_rfl (min_le_min le_rfl ?_)
    have e : x - (((i + 1 : ℕ) : ℝ) / p - 1 / N - max 0 (P - β)) = x - s - i * P := by
      rw [hs, hPdef]; push_cast; ring
    rw [e]
    have := le_max_right 0 (x - s)
    linarith
  refine le_trans (sum_le_sum hle) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (sum_clip_le hP.le (le_max_left _ _) n) (max_le hx (by linarith))

/-- **Spoil bound** (replaces Lemma 3 and the two cases of Prop G).  `A` any set of units mod
`q < N`.  If `q ∣ w` assume `1 ≤ N w ρ`.  Then the times in `⋃_{a ∈ A} [a/q + ρ, a/q + R]` at
which `w` is bad have measure at most `2 q R / N`. -/
theorem spoil {N q w : ℕ} (hq : 0 < q) (hqN : q < N) (hw : 0 < w) (A : Finset ℕ)
    (hA : A ⊆ Finset.range q) (hcop : ∀ a ∈ A, q.Coprime a) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hdiv : q ∣ w → 1 ≤ (N : ℝ) * w * ρ) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal (2 * q * R / N) ∧
      ∀ a ∈ A, ∀ t ∈ Icc ((a : ℝ) / q + ρ) (a / q + R), ¬ Good N (w * t) → t ∈ S := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set g := Nat.gcd w q with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  set p := q / g with hp
  have hgp : g * p = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q)
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, mul_zero] at hgp; omega
    · exact h
  have hpq : p ≤ q := Nat.div_le_self _ _
  set w' := w / g with hw'
  have hgw : g * w' = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w q)
  have hcw : Nat.Coprime p w' :=
    (Nat.coprime_div_gcd_div_gcd (m := w) (n := q) hg0).symm
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hgpr : (g : ℝ) * p = q := by exact_mod_cast hgp
  have hgwr : (g : ℝ) * w' = w := by exact_mod_cast hgw
  set x : ℝ := w * R with hx
  have hx0 : 0 ≤ x := mul_nonneg hwr.le hR
  set J : ℕ := ⌈(x + 1 / N) * p⌉₊ with hJ
  set c : ℕ → ℝ := fun j => clip (2 / N) (x - ((j : ℝ) / p - 1 / N)) / w with hcdef
  have hc0 : ∀ j, 0 ≤ c j := fun j => div_nonneg (clip_nonneg _ _) hwr.le
  set I : ℕ → ℕ → Set ℝ := fun a j =>
    Icc ((a : ℝ) / q + ((j : ℝ) / p - 1 / N) / w)
      (a / q + min (((j : ℝ) / p + 1 / N) / w) R) with hI
  have hIv : ∀ a j, volume (I a j) ≤ ENNReal.ofReal (c j) := by
    intro a j
    simp only [hI, hcdef]
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (a : ℝ) / q + min (((j : ℝ) / p + 1 / N) / w) R
        - (a / q + ((j : ℝ) / p - 1 / N) / w)
        = min (2 / (N : ℝ)) (x - ((j : ℝ) / p - 1 / N)) / w := by
      rw [add_sub_add_left_eq_sub, ← min_sub_sub_right,
        ← min_div_div_right hwr.le]
      congr 1
      · ring
      · rw [hx]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hwr.le
  set F : ℕ → Finset ℕ := fun a => (Finset.Icc 1 J).filter (fun j => p ∣ j + w' * a) with hF
  refine ⟨⋃ a ∈ A, ⋃ j ∈ F a, I a j, ?_, ?_⟩
  · have h1 : volume (⋃ a ∈ A, ⋃ j ∈ F a, I a j)
        ≤ ENNReal.ofReal (∑ a ∈ A, ∑ j ∈ F a, c j) := by
      refine le_trans (measure_biUnion_finset_le A _) ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => sum_nonneg (fun j _ => hc0 j))]
      refine sum_le_sum (fun a _ => ?_)
      refine le_trans (measure_biUnion_finset_le (F a) _) ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hc0 j)]
      exact sum_le_sum (fun j _ => hIv a j)
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    -- swap the sums
    have h2 : ∑ a ∈ A, ∑ j ∈ F a, c j
        = ∑ j ∈ Finset.Icc 1 J, ((A.filter (fun a => p ∣ j + w' * a)).card : ℝ) * c j := by
      simp only [hF, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    -- each `j` is used by at most `g` units
    have hfib : ∀ j, (A.filter (fun a => p ∣ j + w' * a)).card ≤ g := by
      intro j
      have : (A.filter (fun a => p ∣ j + w' * a)).card ≤ (Finset.range g).card := by
        refine Finset.card_le_card_of_injOn (fun a => a / p) ?_ ?_
        · intro a ha
          simp only [coe_filter, Set.mem_setOf_eq] at ha
          rw [Finset.coe_range, Set.mem_Iio]
          have haq := Finset.mem_range.1 (hA ha.1)
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hgp]; exact haq)
        · intro a ha a' ha' h
          simp only [coe_filter, Set.mem_setOf_eq] at ha ha'
          have d1 : j + w' * a ≡ j + w' * a' [MOD p] :=
            (Nat.modEq_zero_iff_dvd.2 ha.2).trans (Nat.modEq_zero_iff_dvd.2 ha'.2).symm
          have d2 : w' * a ≡ w' * a' [MOD p] := Nat.ModEq.add_left_cancel' j d1
          have d3 : a % p = a' % p := Nat.ModEq.cancel_left_of_coprime hcw d2
          have h' : a / p = a' / p := h
          have e1 := Nat.div_add_mod a p
          have e2 := Nat.div_add_mod a' p
          rw [h', d3] at e1
          omega
      rwa [Finset.card_range] at this
    have h3 : ∑ j ∈ Finset.Icc 1 J, c j ≤ 2 * p / N * x / w := by
      simp only [hcdef]
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (sum_bumps hp0 (by omega) hx0 J) hwr.le
    rw [h2]
    refine le_trans (sum_le_sum (g := fun j => (g : ℝ) * c j) (fun j _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hfib j) (hc0 j))) ?_
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg g)) (le_of_eq ?_)
    rw [hx, ← hgpr]; field_simp
  · intro a ha t ht hbad
    obtain ⟨z, z1, z2⟩ := near_of_not_good hbad
    set d : ℝ := t - a / q with hd
    have d1 : ρ ≤ d := by have := ht.1; rw [hd]; linarith
    have d2 : d ≤ R := by have := ht.2; rw [hd]; linarith
    have hd0 : 0 ≤ d := le_trans hρ d1
    set j : ℤ := (p : ℤ) * z - w' * a with hj
    have hjr : (j : ℝ) / p = z - w * a / q := by
      rw [hj, ← hgwr, ← hgpr]; push_cast
      have : (0 : ℝ) < g := by exact_mod_cast hg0
      field_simp
    have hwd : (w : ℝ) * d = w * t - w * a / q := by rw [hd]; ring
    have b1 : (j : ℝ) / p - 1 / N < w * d := by rw [hjr, hwd]; linarith
    have b2 : (w : ℝ) * d < j / p + 1 / N := by rw [hjr, hwd]; linarith
    have hwd0 : 0 ≤ (w : ℝ) * d := mul_nonneg hwr.le hd0
    have h1N : 1 / (N : ℝ) < 1 / p :=
      one_div_lt_one_div_of_lt hpr (by exact_mod_cast (by omega : p < N))
    have hj1 : 1 ≤ j := by
      by_contra hcon
      rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hneg | h0
      · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        have : (j : ℝ) / p ≤ -1 / p := div_le_div_of_nonneg_right this hpr.le
        have e : (-1 : ℝ) / p = -(1 / p) := by ring
        linarith
      · have h4 : (p : ℤ) ∣ (w' : ℤ) * a := ⟨z, by rw [hj] at h0; linarith⟩
        have h5 : p ∣ w' * a := by exact_mod_cast h4
        have h6 : p ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hcw h5
        have h7 : p ∣ q := ⟨g, by rw [mul_comm]; exact hgp.symm⟩
        have hp1 : p = 1 := Nat.dvd_one.1 (hcop a ha ▸ Nat.dvd_gcd h7 h6)
        have h8 : g = q := by rw [hp1, mul_one] at hgp; exact hgp
        have h9 : q ∣ w := by rw [← h8]; exact Nat.gcd_dvd_left w q
        have h10 := hdiv h9
        have h11 : 1 / (N : ℝ) ≤ w * ρ := by
          rw [div_le_iff₀ hNr]; linear_combination h10
        have h12 : (w : ℝ) * ρ ≤ w * d := mul_le_mul_of_nonneg_left d1 hwr.le
        rw [h0] at b2
        rw [Int.cast_zero, zero_div, zero_add] at b2
        linarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
    have hnr : (j : ℝ) = n := by exact_mod_cast hn
    rw [hnr] at b1 b2
    have hwdx : (w : ℝ) * d ≤ x := mul_le_mul_of_nonneg_left d2 hwr.le
    have hnJ : n ≤ J := by
      have h1 : (n : ℝ) / p < x + 1 / N := by linarith
      rw [div_lt_iff₀ hpr] at h1
      have h2 : (n : ℝ) < (J : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
      exact (by exact_mod_cast h2 : n < J).le
    have hnF : n ∈ F a := by
      simp only [hF, mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hnJ⟩, ?_⟩
      have : (p : ℤ) ∣ ((n + w' * a : ℕ) : ℤ) := by
        refine ⟨z, ?_⟩
        push_cast
        rw [← hn, hj]; ring
      exact_mod_cast this
    refine mem_biUnion ha (mem_biUnion hnF ?_)
    simp only [hI]
    have e : t = a / q + d := by rw [hd]; ring
    have u1 : ((n : ℝ) / p - 1 / N) / w ≤ d := by
      rw [div_le_iff₀ hwr, mul_comm]; linarith
    have u2 : d ≤ min (((n : ℝ) / p + 1 / N) / w) R := by
      refine le_min ?_ d2
      rw [le_div_iff₀ hwr, mul_comm]; linarith
    exact ⟨by linarith, by linarith⟩

/-- **Proposition G, sharpened.**  `m < q < N ≤ 2q`.  If every speed `w` divisible by `q`
satisfies `q m ≤ w (N - q)`, there are at most `k` speeds and `4 k q < |A_q| N`, then some
time is good for `[1,m]` and for all the speeds. -/
theorem propG2 {m N k q : ℕ} (hmq : m < q) (hqN : q < N) (hN2 : N ≤ 2 * q)
    (hm : 0 < m) (hsep2 : 2 * (N - q) ≤ N * m)
    (hA : 4 * k * q < (SafeSet m q).card * N)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w)
    (hlarge : ∀ w ∈ ws, q ∣ w → q * m ≤ w * (N - q)) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → Good N (i * t)) ∧ ∀ w ∈ ws, Good N (w * t) := by
  have hq : 0 < q := by omega
  have hN0 : 0 < N := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hqNr : (q : ℝ) < N := by exact_mod_cast hqN
  set r : ℝ := ((N : ℝ) - q) / (q * N * m) with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by positivity)
  set A := SafeSet m q with hAdef
  set n : ℝ := (A.card : ℝ) with hn
  have hAr : 4 * (k : ℝ) * q < n * N := by rw [hn]; exact_mod_cast hA
  have hn0 : 0 < n := by
    have h0 : (0 : ℝ) ≤ 4 * (k : ℝ) * q := by positivity
    exact pos_of_mul_pos_left (lt_of_le_of_lt h0 hAr) hNr.le
  have hAm : ∀ a ∈ A, a < q ∧ Safe m q a := by
    intro a ha
    rw [hAdef, SafeSet, Finset.mem_filter, Finset.mem_range] at ha
    exact ha
  set J : ℕ → Set ℝ := fun a => Icc ((a : ℝ) / q + r) ((a : ℝ) / q + 2 * r) with hJ
  set D : Set ℝ := ⋃ a ∈ A, J a with hD
  have h2r : 2 * r ≤ 1 / q := by
    have h1 : 2 * ((N : ℝ) - q) ≤ N * m := by
      have h3 : ((2 * (N - q) : ℕ) : ℝ) ≤ ((N * m : ℕ) : ℝ) := by exact_mod_cast hsep2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqN.le] at h3
      exact_mod_cast h3
    have e : 2 * r = (2 * ((N : ℝ) - q) / (N * m)) / q := by rw [hr]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hqr.le
    rw [div_le_one (by positivity)]; exact h1
  have hsep : ∀ a b : ℕ, a < b → Disjoint (J a) (J b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro t ha hb
    have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h2 : (a : ℝ) / q + 1 / q ≤ b / q := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1 hqr.le
    have h3 := ha.2
    have h4 := hb.1
    linarith
  have hdisj : (A : Set ℕ).PairwiseDisjoint J := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hsep a b h
    · exact (hsep b a h).symm
  have hvolD : volume D = ENNReal.ofReal (n * r) := by
    rw [hD, measure_biUnion_finset hdisj (fun a _ => measurableSet_Icc)]
    have : ∀ a ∈ A, volume (J a) = ENNReal.ofReal r := by
      intro a _
      simp only [hJ]
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hn,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set b : ℝ := 2 * q * (2 * r) / N with hb
  have hb0 : 0 ≤ b := by positivity
  have hcov : ∀ w ∈ ws, ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal b ∧
      {t | t ∈ D ∧ ¬ Good N (w * t)} ⊆ S := by
    intro w hw
    have hbig : q ∣ w → 1 ≤ (N : ℝ) * w * r := by
      intro hd
      have h1 : ((q * m : ℕ) : ℝ) ≤ ((w * (N - q) : ℕ) : ℝ) := by
        exact_mod_cast hlarge w hw hd
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqN.le] at h1
      have e : (N : ℝ) * w * r = (w * ((N : ℝ) - q)) / (q * m) := by
        rw [hr]; field_simp
      rw [e, one_le_div (by positivity)]; exact h1
    obtain ⟨S, hSv, hSm⟩ := spoil hq hqN (hpos w hw) A
      (fun a ha => Finset.mem_range.2 (hAm a ha).1) (fun a ha => (hAm a ha).2.1)
      hr0.le (show 0 ≤ 2 * r by linarith) hbig
    refine ⟨S, hSv, fun t ht => ?_⟩
    obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 ht.1
    exact hSm a ha t hta ht.2
  obtain ⟨S, hSv, hSm⟩ := cover_biUnion ws.toFinset _ b hb0
    (fun w hw => hcov w (List.mem_toFinset.1 hw))
  by_contra hno
  have hsub : D ⊆ S := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 ht
    by_contra hc
    refine hno ⟨t, fun i hi1 him => ?_, fun w hw => ?_⟩
    · have d1 : r ≤ t - a / q := by have := hta.1; linarith
      have d2 : t - a / q ≤ 2 * r := by have := hta.2; linarith
      have := lemma1 (N := N) hmq hqN hN2 (hAm a ha).2 hi1 him (d := t - a / q) (by linarith)
        (by rw [← hr]; exact d2)
      rwa [add_sub_cancel] at this
    · by_contra hbad
      exact hc (hSm w (List.mem_toFinset.2 hw) ⟨ht, hbad⟩)
  have h := le_trans (measure_mono (μ := volume) hsub) hSv
  have hcard : (ws.toFinset.card : ℝ) ≤ k := by
    exact_mod_cast le_trans (List.toFinset_card_le ws) hlen
  rw [hvolD, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hb0)] at h
  have h1 : (ws.toFinset.card : ℝ) * b ≤ k * b := mul_le_mul_of_nonneg_right hcard hb0
  have h2 : (k : ℝ) * b < n * r := by
    have e : (k : ℝ) * b = (4 * k * q) * (r / N) := by rw [hb]; ring
    have e2 : n * r = (n * N) * (r / N) := by field_simp
    rw [e, e2]
    exact mul_lt_mul_of_pos_right hAr (div_pos hr0 hNr)
  linarith

end LRSpectrumFull.ThmK
