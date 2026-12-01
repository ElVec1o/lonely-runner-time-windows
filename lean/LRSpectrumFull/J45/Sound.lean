/- J(k) for general k: soundness of the J3 checker for any number r of speeds with 2r < N. -/
import LRSpectrumFull.J3.Checker

namespace LRSpectrumFull.J45

open LRSpectrumFull.J3

/-- **Soundness of the checker.** -/
theorem check_sound {N : ℕ} (hN : 2 ≤ N) :
    ∀ (r wmin : ℕ) (G : List Iv), 2 * r < N → 0 < wmin → (∀ I ∈ G, I.valid) →
      check N r wmin G = true →
      ∀ ws : List ℕ, ws.length = r → ws.Pairwise (· ≤ ·) → (∀ w ∈ ws, wmin ≤ w) →
        ∃ t : ℝ, (∃ I ∈ G, I.Mem t) ∧ ∀ w ∈ ws, Good N (w * t) := by
  have hN0 : 0 < N := by omega
  intro r
  induction r with
  | zero =>
    intro wmin G _ _ hG h ws hlen _ _
    have hws : ws = [] := List.length_eq_zero_iff.1 hlen
    subst hws
    cases G with
    | nil => simp [check] at h
    | cons I G =>
      have v := hG I List.mem_cons_self
      refine ⟨I.lo, ⟨I, List.mem_cons_self, le_refl _, ?_⟩, by simp⟩
      exact ratio_le v.1 v.2.1 v.2.2
  | succ r ih =>
    intro wmin G hr hmin hG h ws hlen hsort hge
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      rw [check] at h
      cases hJ : longest G with
      | none => rw [hJ] at h; exact absurd h (by simp)
      | some J =>
        rw [hJ] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
        obtain ⟨hln, hall⟩ := h
        have hJm := longest_mem hJ
        have hJv := hG J hJm
        have hwmin : wmin ≤ w := hge w List.mem_cons_self
        have hw0 : 0 < w := lt_of_lt_of_le hmin hwmin
        have hlen' : rest.length = r := by simpa using hlen
        rw [List.pairwise_cons] at hsort
        by_cases hlt : w < thr N r J.ln J.ld
        · have hmem : w ∈ List.range' wmin (thr N r J.ln J.ld - wmin) := by
            rw [List.mem_range'_1]; omega
          have hc := List.all_eq_true.1 hall w hmem
          have hG' : ∀ I ∈ goodL N w G, I.valid :=
            fun I hI => (goodL_sound hN0 hw0 hG hI).1
          obtain ⟨t, ⟨I, hI, htI⟩, hgood⟩ :=
            ih w (goodL N w G) (by omega) hw0 hG' hc rest hlen' hsort.2 hsort.1
          obtain ⟨hmemG, hgw⟩ := (goodL_sound hN0 hw0 hG hI).2 t htI
          refine ⟨t, hmemG, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hgw
          · exact hgood x hx
        · have hbig : ∀ x ∈ w :: rest, thr N r J.ln J.ld ≤ x := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · exact le_trans (by omega) (hsort.1 x hx)
          have hlnpos : 0 < J.ln := Nat.pos_of_ne_zero hln
          have hldpos : 0 < J.ld := Nat.mul_pos hJv.1 hJv.2.1
          set l : ℝ := (J.ln : ℝ) / J.ld with hl
          have hl0 : 0 ≤ l := by positivity
          have hhi : J.lo + l = J.hi := (Iv.hi_eq hJv).symm
          have fin : ∀ t ∈ Set.Icc J.lo (J.lo + l), (∃ I ∈ G, I.Mem t) :=
            fun t ht => ⟨J, hJm, ht.1, hhi ▸ ht.2⟩
          have hNr0 : (0 : ℝ) < N := by exact_mod_cast hN0
          have hlnr : (0 : ℝ) < J.ln := by exact_mod_cast hlnpos
          have hldr : (0 : ℝ) < J.ld := by exact_mod_cast hldpos
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · subst hr0
            have hrest : rest = [] := List.length_eq_zero_iff.1 hlen'
            have ht : thr N 0 J.ln J.ld ≤ w := hbig w List.mem_cons_self
            have ht' : 2 * J.ld / (N * J.ln) + 1 ≤ w := by simpa [thr] using ht
            have h2 := lt_of_div_succ_le (Nat.mul_pos hN0 hlnpos) ht'
            have h2r : (2 : ℝ) * J.ld ≤ w * (N * J.ln) := by exact_mod_cast h2.le
            have h3 : 2 ≤ (N : ℝ) * w * l := by
              rw [hl, ← mul_div_assoc, le_div_iff₀ hldr]
              linear_combination h2r
            obtain ⟨t, htm, hg⟩ := lemma6 (N := N) (by omega) hw0 J.lo l hl0 h3
            refine ⟨t, fin t htm, fun x hx => ?_⟩
            rw [hrest] at hx
            have : x = w := by simpa using hx
            rw [this]; exact hg
          · set k : ℕ := r + 1 with hk
            have h2k : 2 * k < N := hr
            have h2kr : (2 : ℝ) * k < N := by exact_mod_cast h2k
            have hNk : (0 : ℝ) < (N : ℝ) - 2 * k := by linarith
            set W : ℕ := thr N r J.ln J.ld with hW
            have hWdef : W = 2 * k * (N + 2) * J.ld / (N * (N - 2 * k) * J.ln) + 1 := by
              have : (r == 0) = false := by
                rw [beq_eq_false_iff_ne]; omega
              rw [hW]; unfold thr; rw [this]; rfl
            have hWpos : 0 < W := lt_of_lt_of_eq (Nat.succ_pos _) hWdef.symm
            have h2 := lt_of_div_succ_le (w := W)
              (Nat.mul_pos (Nat.mul_pos hN0 (Nat.sub_pos_of_lt h2k)) hlnpos) (le_of_eq hWdef.symm)
            have h2r : (2 : ℝ) * k * ((N : ℝ) + 2) * J.ld
                ≤ W * (N * ((N : ℝ) - 2 * k) * J.ln) := by
              have h3 := Nat.le_of_lt h2
              have h4 : ((N - 2 * k : ℕ) : ℝ) = (N : ℝ) - 2 * k := by
                rw [Nat.cast_sub h2k.le]; push_cast; ring
              rw [← h4]; exact_mod_cast h3
            have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
            have hsum : ((w :: rest).map (Bnd N l)).sum ≤ l := by
              have hle : ∀ b ∈ (w :: rest).map (Bnd N l), b ≤ Bnd N l W := by
                intro b hb
                obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
                have hxW : (W : ℝ) ≤ x := by exact_mod_cast hbig x hx
                unfold Bnd
                have : 2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * x)
                    ≤ 2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left hxW (by positivity))
                linarith
              have h5 := List.sum_le_card_nsmul _ _ hle
              rw [List.length_map, hlen, nsmul_eq_mul] at h5
              refine le_trans h5 ?_
              have h6 : (k : ℝ) * (2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W))
                  ≤ l * ((N : ℝ) - 2 * k) / N := by
                rw [hl, ← mul_div_assoc, div_mul_eq_mul_div, div_div,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                have := mul_le_mul_of_nonneg_left h2r (show (0:ℝ) ≤ (N:ℝ) by positivity)
                linear_combination this
              have e : (k : ℝ) * Bnd N l W
                  = (k : ℝ) * (2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W)) + 2 * k * l / N := by
                unfold Bnd; ring
              have e2 : l * ((N : ℝ) - 2 * k) / N + 2 * k * l / N = l := by
                field_simp; ring
              rw [e]; linarith
            by_contra hno
            have hlt' := lt_sum_of_covered hN0 J.lo l hl0 (w :: rest)
              (fun x hx => lt_of_lt_of_le hWpos (hbig x hx)) (by
                intro t ht
                by_contra hc
                push Not at hc
                exact hno ⟨t, fin t ht, hc⟩)
            linarith

end LRSpectrumFull.J45
