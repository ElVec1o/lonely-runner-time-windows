/- J(8), module 4: limits of normal-form covers (J8.tex, Proposition `prop:limit`).
An ultrafilter replaces the nested subsequences.  The hypothesis speaks about `NormalForm`
covers; that a cover of the window gives one is module 3 and is NOT proved here. -/
import LRSpectrumFull.J8.Local
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace J8

set_option maxRecDepth 8000

open MeasureTheory Filter Topology

theorem uex {ι : Type*} [Finite ι] (U : Ultrafilter ℕ) (p : ι → ℕ → Prop)
    (h : ∀ᶠ N in (U : Filter ℕ), ∃ i, p i N) : ∃ i, ∀ᶠ N in (U : Filter ℕ), p i N := by
  by_contra c
  push Not at c
  have : ∀ᶠ N in (U : Filter ℕ), ∀ i, ¬ p i N :=
    eventually_all.2 c
  obtain ⟨N, ⟨i, hi⟩, hn⟩ := (h.and this).exists
  exact hn i hi

theorem uconst {α : Type*} (U : Ultrafilter ℕ) (f : ℕ → α) (s : Finset α)
    (h : ∀ᶠ N in (U : Filter ℕ), f N ∈ s) : ∃ a ∈ s, ∀ᶠ N in (U : Filter ℕ), f N = a := by
  obtain ⟨a, ha⟩ := uex U (fun (a : s) N => f N = a.1)
    (h.mono (fun N hN => ⟨⟨_, hN⟩, rfl⟩))
  exact ⟨a.1, a.2, ha⟩

theorem UN_sub (N : ℕ) (H : Finset ℕ) (x : ℕ) (hN : 297 ≤ N) (hx : x ≤ 8) (u : ℝ)
    (hu : u ∈ UN N H x) :
    -(x : ℝ) / zL H x ≤ u ∧ u ≤ (x : ℝ) / zR H x + 16 / N ∧ |u| ≤ 9 := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hxr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := hu
  have a : -(x : ℝ) / zL H x ≤ u := by
    refine le_trans ?_ h1
    rw [neg_div, neg_div, neg_le_neg_iff]
    rcases zL_cases H x with e | e <;> rw [e] <;>
      rw [div_le_div_iff₀ (by push_cast; linarith) (by norm_num)] <;> push_cast <;> nlinarith
  have b : u ≤ (x : ℝ) / zR H x + 16 / N := by
    refine h2.trans ?_
    have k : (8 : ℝ) / (N - 1) ≤ 16 / N := by
      rw [div_le_div_iff₀ (by linarith) hN0]; linarith
    rcases zR_cases H x with e | e <;> rw [e] <;> push_cast
    · have : (x : ℝ) * N / (1 * N - 1) = x / 1 + x / (N - 1) := by
        have : (N : ℝ) - 1 ≠ 0 := by linarith
        rw [one_mul, div_one]; field_simp; ring
      rw [this]
      have : (x : ℝ) / (N - 1) ≤ 8 / (N - 1) :=
        div_le_div_of_nonneg_right hxr (by linarith)
      linarith
    · have : (x : ℝ) * N / (2 * N - 1) = x / 2 + (x / 2) / (2 * N - 1) := by
        have : (2 : ℝ) * N - 1 ≠ 0 := by linarith
        rw [div_eq_iff this, add_mul, div_mul_cancel₀ _ this]; ring
      rw [this]
      have : (x : ℝ) / 2 / (2 * N - 1) ≤ 8 / (N - 1) :=
        div_le_div₀ (by norm_num) (by linarith) (by linarith) (by linarith)
      linarith
  refine ⟨a, b, abs_le.2 ⟨?_, ?_⟩⟩
  · refine le_trans ?_ a
    rw [neg_div, neg_le_neg_iff]
    rcases zL_cases H x with e | e <;> rw [e] <;> push_cast <;> linarith
  · refine b.trans ?_
    have : (16 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
    rcases zR_cases H x with e | e <;> rw [e] <;> push_cast <;> linarith

theorem UN_sup (N : ℕ) (H : Finset ℕ) (x : ℕ) (hN : 297 ≤ N) (hx : x ≤ 8) :
    Set.Icc (-(x : ℝ) / zL H x + 8 / N) ((x : ℝ) / zR H x) ⊆ UN N H x := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hxr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  rintro u ⟨h1, h2⟩
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · rcases zL_cases H x with e | e <;> rw [e] <;> push_cast
    · have : -(x : ℝ) / 1 + x / (N + 1) = -((x : ℝ) * N) / (1 * N + 1) := by
        have : (N : ℝ) + 1 ≠ 0 := by linarith
        rw [one_mul, div_one]; field_simp; ring
      have : (x : ℝ) / (N + 1) ≤ 8 / N := div_le_div₀ (by norm_num) hxr hN0 (by linarith)
      linarith
    · have : -(x : ℝ) / 2 + (x / 2) / (2 * N + 1) = -((x : ℝ) * N) / (2 * N + 1) := by
        have : (2 : ℝ) * N + 1 ≠ 0 := by linarith
        field_simp; ring
      have : (x : ℝ) / 2 / (2 * N + 1) ≤ 8 / N :=
        div_le_div₀ (by norm_num) (by linarith) hN0 (by linarith)
      linarith
  · rcases zR_cases H x with e | e <;> rw [e] <;>
      rw [div_le_div_iff₀ (by norm_num) (by push_cast; linarith)] <;> push_cast <;> nlinarith

/-- What the eventual data of one non-degenerate speed `w` satisfy. -/
def Fixed (P H : Finset ℕ) (w : ℕ → ℕ) (δ : Data) (N : ℕ) : Prop :=
  δ.c < δ.c' ∧ 1 ≤ δ.n ∧ IsHole P δ.c ∧ IsHole P δ.c' ∧ (w N : ℚ) = δ.Q N ∧ δ.jInt N ∧
    ∃ z : ℤ, (z : ℚ) = δ.j N ∧ Touch N H (w N) δ.c z ∧ Touch N H (w N) δ.c' (z + δ.n)

set_option maxHeartbeats 1600000 in
/-- Non-degenerate speeds are eventually one fixed polynomial. -/
theorem nondeg (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (P H : Finset ℕ)
    (w : ℕ → ℕ) (τ : ℝ) (hτ0 : 0 < τ)
    (hτ : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 / w N) (U : Filter ℕ) (𝓝 τ))
    (hev : ∀ᶠ N in (U : Filter ℕ), 297 ≤ N ∧ 1 ≤ w N ∧
      ∃ c c' : ℕ, ∃ j j' : ℤ, c < c' ∧ j < j' ∧ IsHole P c ∧ IsHole P c' ∧
        Touch N H (w N) c j ∧ Touch N H (w N) c' j') :
    ∃ δ : Data, ∀ᶠ N in (U : Filter ℕ), Fixed P H w δ N := by
  classical
  set B : ℝ := 64 / τ + 2 with hB
  set M : ℕ := ⌈64 / τ + 16 + 4 * B⌉₊ with hM
  have hτ64 : 0 < 64 / τ := by positivity
  have hMB : 64 / τ + 16 + 4 * B ≤ M := Nat.le_ceil _
  have hBM : B ≤ M := by rw [hB] at hMB ⊢; linarith
  set box : Finset Data := ((Finset.range 9 ×ˢ Finset.range 9) ×ˢ (Finset.range (M + 1) ×ˢ
      (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M))).image
      (fun q => (⟨q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩ : Data)) with hbox
  have main : ∀ᶠ N in (U : Filter ℕ), ∃ δ ∈ box, Fixed P H w δ N := by
    filter_upwards [hev, hτ.eventually_const_lt (show τ / 2 < τ by linarith)]
      with N ⟨hN, hw1, c, c', j, j', hcc, hjj, hc, hc', t, t'⟩ hσ
    have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hwr : (0 : ℝ) < w N := by exact_mod_cast hw1
    have hwup : (w N : ℝ) < 2 * (N : ℝ) ^ 2 / τ := by
      rw [lt_div_iff₀ hwr] at hσ
      rw [lt_div_iff₀ hτ0]; linarith
    have one : ∀ x : ℕ, x ≤ 8 → ∀ i : ℤ, Touch N H (w N) x i →
        0 ≤ i ∧ |(i : ℝ) * ((N : ℝ) - x) - w N| < 1 + (i : ℝ) * 8 / ((N : ℝ) - 1) := by
      rintro x hx i ⟨u, hu, h⟩
      obtain ⟨u1, _, u9⟩ := UN_sub N H x hN hx u hu
      obtain ⟨_, _, _, d4⟩ := den_bounds N x hN hx u u9
      have hxr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
      have i0 : 0 ≤ i := by
        by_contra ci
        have : i ≤ -1 := by omega
        have : (i : ℝ) ≤ -1 := by exact_mod_cast this
        have pos : 0 ≤ (w N : ℝ) * holeT N x u := by
          unfold holeT
          exact mul_nonneg hwr.le (one_div_nonneg.2 d4.le)
        have : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
        have := (abs_lt.1 h).2
        linarith
      have ir : (0 : ℝ) ≤ i := by exact_mod_cast i0
      have uu : |u| ≤ (x : ℝ) * N / ((N : ℝ) - 1) := by
        have z1 : (1 : ℝ) ≤ zL H x ∧ (1 : ℝ) ≤ zR H x := by
          rcases zL_cases H x with e | e <;> rcases zR_cases H x with f | f <;>
            rw [e, f] <;> norm_num
        have k1 : (x : ℝ) * N / (zL H x * N + 1) ≤ x * N / (N - 1) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith)
            (by nlinarith [z1.1])
        have k2 : (x : ℝ) * N / (zR H x * N - 1) ≤ x * N / (N - 1) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith)
            (by nlinarith [z1.2])
        refine abs_le.2 ⟨?_, hu.2.trans k2⟩
        refine le_trans ?_ hu.1
        rw [neg_div, neg_le_neg_iff]; exact k1
      have ub : -(x : ℝ) ≤ u := by
        refine le_trans ?_ u1
        rw [neg_div, neg_le_neg_iff]
        rcases zL_cases H x with e | e <;> rw [e] <;> push_cast <;> linarith
      have denN : (N : ℝ) - x - u / N ≤ N := by
        have : -(x : ℝ) ≤ u / N := by
          rw [le_div_iff₀ hN0]; nlinarith
        linarith
      refine ⟨i0, ?_⟩
      have e : (w N : ℝ) * holeT N x u - i
          = ((w N : ℝ) - i * ((N : ℝ) - x - u / N)) / ((N : ℝ) - x - u / N) := by
        unfold holeT
        rw [mul_one_div, eq_div_iff d4.ne', sub_mul, div_mul_cancel₀ _ d4.ne']
      rw [e, abs_div, abs_of_pos d4, div_lt_iff₀ d4] at h
      have h1 : |(w N : ℝ) - i * ((N : ℝ) - x - u / N)| < 1 := by
        refine lt_of_lt_of_le h ?_
        rw [div_mul_eq_mul_div, one_mul, div_le_one hN0]; exact denN
      have h2 : |(i : ℝ) * (u / N)| ≤ i * 8 / ((N : ℝ) - 1) := by
        rw [abs_mul, abs_of_nonneg ir, abs_div, Nat.abs_cast, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ir
        rw [div_le_iff₀ hN0]
        refine uu.trans ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxr hN0.le)
          (by linarith)
      have e2 : (i : ℝ) * ((N : ℝ) - x) - w N
          = -((w N : ℝ) - i * ((N : ℝ) - x - u / N)) + i * (u / N) := by ring
      rw [e2]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_neg]; linarith
    have c8' : c' ≤ 8 := hc'.1
    have c8 : c ≤ 8 := hc.1
    obtain ⟨j0, r1⟩ := one c c8 j t
    obtain ⟨j0', r2⟩ := one c' c8' j' t'
    have jb : ∀ x : ℕ, x ≤ 8 → ∀ i : ℤ, 0 ≤ i →
        |(i : ℝ) * ((N : ℝ) - x) - w N| < 1 + (i : ℝ) * 8 / ((N : ℝ) - 1) →
        (i : ℝ) ≤ 4 * N / τ + 1 ∧ |(i : ℝ) * ((N : ℝ) - x) - w N| ≤ B := by
      intro x hx i i0 h
      have ir : (0 : ℝ) ≤ i := by exact_mod_cast i0
      have hxr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
      have f1 : (i : ℝ) * 8 / ((N : ℝ) - 1) ≤ i / 32 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have f2 := (abs_lt.1 h).2
      have f3 : (i : ℝ) * (N / 2) ≤ w N + 1 := by
        have : (i : ℝ) * (N / 2) ≤ i * ((N : ℝ) - x - 1 / 32) :=
          mul_le_mul_of_nonneg_left (by linarith) ir
        nlinarith
      have f4 : (i : ℝ) ≤ 4 * N / τ + 1 := by
        have g1 : (i : ℝ) * (N / 2) ≤ (4 * N / τ + 1) * (N / 2) := by
          have : (4 * (N : ℝ) / τ + 1) * (N / 2) = 2 * (N : ℝ) ^ 2 / τ + N / 2 := by
            field_simp; ring
          rw [this]; linarith
        exact le_of_mul_le_mul_right g1 (by linarith)
      refine ⟨f4, h.le.trans ?_⟩
      have g2 : (i : ℝ) * 8 / ((N : ℝ) - 1) ≤ 64 / τ + 1 := by
        rw [div_le_iff₀ (by linarith)]
        have : 4 * (N : ℝ) / τ * 8 ≤ 64 / τ * ((N : ℝ) - 1) := by
          have e1 : 4 * (N : ℝ) / τ * 8 = (32 * N) / τ := by ring
          have e2 : 64 / τ * ((N : ℝ) - 1) = (64 * ((N : ℝ) - 1)) / τ := by ring
          rw [e1, e2]
          exact div_le_div_of_nonneg_right (by linarith) hτ0.le
        nlinarith
      rw [hB]; linarith
    obtain ⟨jle, rb⟩ := jb c c8 j j0 r1
    obtain ⟨jle', rb'⟩ := jb c' c8' j' j0' r2
    set rho : ℤ := j * ((N : ℤ) - c) - w N with hrho
    set rho' : ℤ := j' * ((N : ℤ) - c') - w N with hrho'
    set n : ℕ := (j' - j).toNat with hn
    have nz : (n : ℤ) = j' - j := by rw [hn]; omega
    have rhoR : (rho : ℝ) = (j : ℝ) * ((N : ℝ) - c) - w N := by rw [hrho]; push_cast; ring
    have rhoR' : (rho' : ℝ) = (j' : ℝ) * ((N : ℝ) - c') - w N := by
      rw [hrho']; push_cast; ring
    rw [← rhoR] at rb
    rw [← rhoR'] at rb'
    have ident : (n : ℤ) * ((N : ℤ) - c') + rho - rho' = j * ((c' : ℤ) - c) := by
      rw [nz, hrho, hrho']; ring
    have nle : n ≤ M := by
      have nr : (n : ℝ) = (j' : ℝ) - j := by exact_mod_cast nz
      have c'r : (c' : ℝ) ≤ 8 := by exact_mod_cast c8'
      have cr : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have jr : (0 : ℝ) ≤ j := by exact_mod_cast j0
      have idr : (n : ℝ) * ((N : ℝ) - c') + rho - rho' = j * ((c' : ℝ) - c) := by
        exact_mod_cast ident
      have a1 : (j : ℝ) * ((c' : ℝ) - c) ≤ j * 8 :=
        mul_le_mul_of_nonneg_left (by linarith) jr
      have a2 : (n : ℝ) * (N / 2) ≤ n * ((N : ℝ) - c') :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have a3 := abs_le.1 rb
      have a4 := abs_le.1 rb'
      have a5 : (n : ℝ) * (N / 2) ≤ (64 / τ + 16 + 4 * B) * (N / 2) := by
        have e : (64 / τ + 16 + 4 * B) * ((N : ℝ) / 2)
            = 8 * (4 * N / τ) + (16 + 4 * B) * (N / 2) := by ring
        have : 8 + 2 * B ≤ (16 + 4 * B) * ((N : ℝ) / 2) := by
          have : 0 ≤ B := by rw [hB]; linarith
          nlinarith
        rw [e]; linarith
      have : (n : ℝ) ≤ M := (le_of_mul_le_mul_right a5 (by linarith)).trans hMB
      exact_mod_cast this
    have rhoM : ∀ r : ℤ, |(r : ℝ)| ≤ B → r ∈ Finset.Icc (-(M : ℤ)) M := by
      intro r hr
      have := abs_le.1 (hr.trans hBM)
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    set δ : Data := ⟨c, c', n, rho, rho'⟩ with hδ
    have δlt : δ.c < δ.c' := hcc
    have hDq : (δ.D : ℚ) ≠ 0 := by
      have := D_pos δ δlt; positivity
    have jv : δ.j N = j := by
      unfold Data.j
      rw [div_eq_iff hDq, D_cast δ δlt]
      show (n : ℚ) * ((N : ℚ) - c') + rho - rho' = j * ((c' : ℚ) - c)
      exact_mod_cast ident
    have Qv : (w N : ℚ) = δ.Q N := by
      unfold Data.Q
      rw [jv]
      show (w N : ℚ) = j * ((N : ℚ) - c) - rho
      rw [hrho]; push_cast; ring
    refine ⟨δ, ?_, δlt, ?_, hc, hc', Qv, (J8.jInt_iff δ δlt N).2 ⟨j, jv⟩, j, jv.symm, t, ?_⟩
    · rw [hbox, Finset.mem_image]
      refine ⟨((c, c'), (n, (rho, rho'))), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega, rhoM _ rb, rhoM _ rb'⟩
    · change 1 ≤ n
      omega
    · have : j + (δ.n : ℤ) = j' := by
        show j + (n : ℤ) = j'
        omega
      rw [this]; exact t'
  obtain ⟨δ, h⟩ := uex U (fun (δ : box) N => Fixed P H w δ.1 N)
    (main.mono (fun N ⟨δ, h1, h2⟩ => ⟨⟨δ, h1⟩, h2⟩))
  exact ⟨δ.1, h⟩

/-- `L_x` meets `R(x)` if the speed has a component of index `λ_x` touching `H_x`. -/
theorem meets_limit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (H : Finset ℕ)
    (δ : Data) (hlt : δ.c < δ.c') (hn : 1 ≤ δ.n) (x : ℕ) (hx : x ≤ 8)
    (cls : (δ.D : ℤ) ∣ (δ.n : ℤ) * ((x : ℤ) - δ.c)) (w : ℕ → ℕ)
    (hev : ∀ᶠ N in (U : Filter ℕ), 297 ≤ N ∧ (w N : ℚ) = δ.Q N ∧ δ.jInt N ∧
      ∃ z : ℤ, Touch N H (w N) x z) : Meets H δ x := by
  set lo : ℝ := (((δ.resid x - 1) * δ.step : ℚ) : ℝ) with hlo
  set hi : ℝ := (((δ.resid x + 1) * δ.step : ℚ) : ℝ) with hhi
  have key : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, lo - ε ≤ u ∧ u ≤ hi + ε ∧
      -(x : ℝ) / zL H x ≤ u ∧ u ≤ (x : ℝ) / zR H x + ε := by
    intro ε hε
    obtain ⟨N, ⟨hN, hw, hj, z, u, hu, ht⟩, hb, hs⟩ :=
      (hev.and (((local_bad δ hlt hn x hx cls ε hε).filter_mono hU).and
        ((ev_div_lt 16 ε hε).filter_mono hU))).exists
    obtain ⟨u1, u2, u9⟩ := UN_sub N H x hN hx u hu
    have bad : Bad N (w N) (holeT N x u) := (bad_iff _ _ _).2 ⟨z, ht⟩
    obtain ⟨a, b⟩ := hb (w N) hj hw u u9 bad
    exact ⟨u, a, b, u1, by linarith⟩
  have s0 : 0 ≤ (δ.step : ℝ) := by
    have : (0 : ℚ) ≤ δ.step := by unfold Data.step; positivity
    exact_mod_cast this
  have lohi : lo ≤ hi := by
    rw [hlo, hhi]; push_cast
    nlinarith
  have rr : -(x : ℝ) / zL H x ≤ (x : ℝ) / zR H x := by
    have a : -(x : ℝ) / zL H x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg _)
    exact a.trans (by positivity)
  have c1 : lo ≤ (x : ℝ) / zR H x := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨u, a, _, _, d⟩ := key (ε / 2) (by positivity)
    linarith
  have c2 : -(x : ℝ) / zL H x ≤ hi := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨u, _, b, c, _⟩ := key ε hε
    linarith
  refine ⟨max lo (-(x : ℝ) / zL H x), ?_, ?_⟩
  · unfold Data.L
    exact ⟨le_max_left _ _, max_le lohi c2⟩
  · unfold R
    exact ⟨le_max_right _ _, max_le c1 rr⟩

/-- The data of a limit configuration (`prop:limit`, (L1)-(L5)). -/
structure LimitCfg (P H : Finset ℕ) (T : Finset Data) (d nbar : ℕ) : Prop where
  config : Config P H
  adm : ∀ δ ∈ T, Admissible P H δ
  distinct : ∀ δ ∈ T, ∀ ε ∈ T, SameType P δ ε → δ = ε
  size : P.card + H.card + T.card + d ≤ 8
  weak : WeakCover P H T
  mask : MaskCond T
  nbar_lt : nbar < 2520
  nbar_mask : ∀ δ ∈ T, δ.jInt nbar
  centres : d = 0 → HasCentres P T
  often : ∃ᶠ N : ℕ in atTop, 297 ≤ N ∧ N % 2520 = nbar ∧ (∀ δ ∈ T, δ.jInt N) ∧
    ∃ c : NormalForm N, c.P = P ∧ c.H = H ∧
      (∀ δ ∈ T, ∃ w ∈ c.big, (w : ℚ) = δ.Q N) ∧
      ∃ Z ⊆ c.big, Z.card = d ∧ ∀ w ∈ c.big, w ∈ Z ∨ ∃ δ ∈ T, (w : ℚ) = δ.Q N

theorem jInt_mod (δ : Data) (h : δ.c < δ.c') (h8 : δ.c' ≤ 8) (N : ℕ) (hj : δ.jInt N) :
    δ.jInt (N % 2520) := by
  have D0 := D_pos δ h
  have D8 : δ.D ≤ 8 := by unfold Data.D; omega
  have dv : δ.D ∣ 2520 := by
    have : ∀ k < 9, 0 < k → k ∣ 2520 := by decide
    exact this _ (by omega) D0
  have dvz : (δ.D : ℤ) ∣ 2520 := by exact_mod_cast dv
  unfold Data.jInt at hj ⊢
  have e : ((N % 2520 : ℕ) : ℤ) = (N : ℤ) - 2520 * ((N / 2520 : ℕ) : ℤ) := by omega
  rw [e]
  have : (δ.n : ℤ) * ((N : ℤ) - 2520 * ((N / 2520 : ℕ) : ℤ) - δ.c') + δ.rho - δ.rho'
      = ((δ.n : ℤ) * ((N : ℤ) - δ.c') + δ.rho - δ.rho')
        - 2520 * (δ.n * ((N / 2520 : ℕ) : ℤ)) := by ring
  rw [this]
  exact dvd_sub hj (dvz.mul_right _)

set_option maxHeartbeats 1600000 in
/-- **Module 4, the limit lemma** (`prop:limit`). -/
theorem limit_config (hA : ∃ᶠ N : ℕ in atTop, 297 ≤ N ∧ Nonempty (NormalForm N)) :
    ∃ (P H : Finset ℕ) (T : Finset Data) (d nbar : ℕ), LimitCfg P H T d nbar := by
  classical
  set A : Set ℕ := {N | 297 ≤ N ∧ Nonempty (NormalForm N)} with hAdef
  have : (atTop ⊓ 𝓟 A).NeBot := frequently_mem_iff_neBot.1 hA
  set U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 A) with hUdef
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 A := Ultrafilter.of_le _
  have hU : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hUA : ∀ᶠ N in (U : Filter ℕ), N ∈ A :=
    le_principal_iff.1 (hUle.trans inf_le_right)
  -- finite choices
  set key : ℕ → Finset ℕ × Finset ℕ × ℕ × ℕ := fun N =>
    if h : N ∈ A then
      ((Classical.choice h.2).P, (Classical.choice h.2).H,
        (Classical.choice h.2).big.card, N % 2520)
    else (∅, ∅, 0, 0) with hkey
  set Bf : ℕ → Finset ℕ := fun N =>
    if h : N ∈ A then (Classical.choice h.2).big else ∅ with hBf
  have kin : ∀ᶠ N in (U : Filter ℕ), key N ∈
      (Finset.range 9).powerset ×ˢ (Finset.range 8).powerset ×ˢ Finset.range 9 ×ˢ
        Finset.range 2520 := by
    refine hUA.mono (fun N h => ?_)
    simp only [hkey, dif_pos h, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
    set c := Classical.choice h.2
    refine ⟨c.config.subP, fun a ha => ?_, ?_, Nat.mod_lt _ (by norm_num)⟩
    · have := Finset.mem_Icc.1 (c.config.subH ha)
      exact Finset.mem_range.2 (by omega)
    · have := c.card_le; omega
  obtain ⟨⟨P, H, b, nbar⟩, hk, hkev⟩ := uconst U key _ kin
  simp only [Finset.mem_product, Finset.mem_range] at hk
  have hnb : nbar < 2520 := hk.2.2.2
  have hev : ∀ᶠ N in (U : Filter ℕ), 297 ≤ N ∧ N % 2520 = nbar ∧
      ∃ c : NormalForm N, c.P = P ∧ c.H = H ∧ c.big = Bf N ∧ (Bf N).card = b := by
    filter_upwards [hUA, hkev] with N h e
    simp only [hkey, dif_pos h, Prod.mk.injEq] at e
    have eb : Bf N = (Classical.choice h.2).big := by simp only [hBf, dif_pos h]
    exact ⟨h.1, e.2.2.2, Classical.choice h.2, e.1, e.2.1, eb.symm, by rw [eb]; exact e.2.2.1⟩
  -- the big speeds, enumerated
  set w : Fin b → ℕ → ℕ := fun i N => ((Bf N).sort (· ≤ ·)).getD i.1 0 with hw
  have wget : ∀ N, (Bf N).card = b → ∀ i : Fin b,
      ∃ h : i.1 < ((Bf N).sort (· ≤ ·)).length, w i N = ((Bf N).sort (· ≤ ·))[i.1] := by
    intro N hc i
    have h : i.1 < ((Bf N).sort (· ≤ ·)).length := by
      rw [Finset.length_sort, hc]; exact i.2
    exact ⟨h, List.getD_eq_getElem _ _ h⟩
  have wmem : ∀ N, (Bf N).card = b → ∀ i : Fin b, w i N ∈ Bf N := by
    intro N hc i
    obtain ⟨h, e⟩ := wget N hc i
    rw [e]
    exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h)
  have winj : ∀ N, (Bf N).card = b → ∀ i k : Fin b, w i N = w k N → i = k := by
    intro N hc i k e
    obtain ⟨h1, e1⟩ := wget N hc i
    obtain ⟨h2, e2⟩ := wget N hc k
    rw [e1, e2] at e
    exact Fin.ext (((Finset.sort_nodup (Bf N) (· ≤ ·)).getElem_inj_iff).1 e)
  have wsur : ∀ N, (Bf N).card = b → ∀ v ∈ Bf N, ∃ i : Fin b, w i N = v := by
    intro N hc v hv
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hv)
    have : k < b := by rwa [Finset.length_sort, hc] at hk
    obtain ⟨_, e'⟩ := wget N hc ⟨k, this⟩
    exact ⟨⟨k, this⟩, e'.trans e⟩
  have wbig : ∀ i : Fin b, ∀ᶠ N in (U : Filter ℕ), 297 ≤ N ∧ 1 ≤ w i N ∧
      (N - 9) * (N - 2) < 8 * w i N ∧
      ∃ c c' : ℕ, ∃ j j' : ℤ, c < c' ∧ j < j' ∧ IsHole P c ∧ IsHole P c' ∧
        Touch N H (w i N) c j ∧ Touch N H (w i N) c' j' := by
    intro i
    refine hev.mono (fun N ⟨hN, _, c, eP, eH, eB, hc⟩ => ?_)
    have m : w i N ∈ c.big := by rw [eB]; exact wmem N hc i
    have big := c.isBig _ m
    have two := c.two _ m
    rw [eP, eH] at two
    exact ⟨hN, by omega, big, two⟩
  -- limits of `N^2 / w`
  have lim : ∀ i : Fin b, ∃ τ : ℝ, 0 ≤ τ ∧
      Tendsto (fun N : ℕ => (N : ℝ) ^ 2 / w i N) (U : Filter ℕ) (𝓝 τ) := by
    intro i
    have mem : ∀ᶠ N : ℕ in (U : Filter ℕ), (N : ℝ) ^ 2 / w i N ∈ Set.Icc (0 : ℝ) 9 := by
      refine (wbig i).mono (fun N ⟨hN, h1, big, _⟩ => ⟨by positivity, ?_⟩)
      have hwr : (0 : ℝ) < w i N := by exact_mod_cast h1
      have br : ((N : ℝ) - 9) * ((N : ℝ) - 2) < 8 * w i N := by
        have : (((N - 9) * (N - 2) : ℕ) : ℝ) < ((8 * w i N : ℕ) : ℝ) := by exact_mod_cast big
        rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_mul] at this
      have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_le_iff₀ hwr]
      nlinarith
    obtain ⟨τ, hτ, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 9)).ultrafilter_le_nhds
      (U.map (fun N : ℕ => (N : ℝ) ^ 2 / w i N)) (le_principal_iff.2 mem)
    exact ⟨τ, hτ.1, h⟩
  choose τ hτ0 hτ using lim
  -- the non-degenerate ones
  have fix : ∀ i : Fin b, ∃ δ : Data, 0 < τ i →
      ∀ᶠ N in (U : Filter ℕ), Fixed P H (w i) δ N := by
    intro i
    by_cases h : 0 < τ i
    · obtain ⟨δ, hδ⟩ := nondeg U hU P H (w i) (τ i) h (hτ i)
        ((wbig i).mono (fun N a => ⟨a.1, a.2.1, a.2.2.2⟩))
      exact ⟨δ, fun _ => hδ⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, fun c => absurd c h⟩
  choose δ hδ using fix
  set I : Finset (Fin b) := Finset.univ.filter (fun i => 0 < τ i) with hI
  set Dg : Finset (Fin b) := Finset.univ.filter (fun i => ¬ 0 < τ i) with hDg
  set T : Finset Data := I.image δ with hT
  set d := Dg.card with hd
  have memI : ∀ i, i ∈ I ↔ 0 < τ i := fun i => by simp [hI]
  have memD : ∀ i, i ∈ Dg ↔ ¬ 0 < τ i := fun i => by simp [hDg]
  have memT : ∀ e ∈ T, ∃ i, 0 < τ i ∧ δ i = e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨i, (memI i).1 hi, rfl⟩
  have inT : ∀ i, 0 < τ i → δ i ∈ T := fun i hi =>
    Finset.mem_image_of_mem _ ((memI i).2 hi)
  have allfix : ∀ᶠ N in (U : Filter ℕ), ∀ i : Fin b, 0 < τ i → Fixed P H (w i) (δ i) N := by
    refine eventually_all.2 (fun i => ?_)
    by_cases h : 0 < τ i
    · exact (hδ i h).mono (fun N a _ => a)
    · exact Eventually.of_forall (fun _ c => absurd c h)
  have static : ∀ i, 0 < τ i → (δ i).c < (δ i).c' ∧ 1 ≤ (δ i).n ∧ IsHole P (δ i).c ∧
      IsHole P (δ i).c' := by
    intro i hi
    obtain ⟨N, h⟩ := (hδ i hi).exists
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have adm : ∀ e ∈ T, Admissible P H e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := memT e he
    obtain ⟨lt, npos, hc, hc'⟩ := static i hi
    obtain ⟨N0, f0⟩ := (hδ i hi).exists
    have meet : ∀ x : ℕ, x ≤ 8 → ((δ i).D : ℤ) ∣ ((δ i).n : ℤ) * ((x : ℤ) - (δ i).c) →
        (∀ᶠ N in (U : Filter ℕ), ∃ z : ℤ, Touch N H (w i N) x z) → Meets H (δ i) x := by
      intro x hx cls ht
      refine meets_limit U hU H (δ i) lt npos x hx cls (w i) ?_
      filter_upwards [ht, hδ i hi, hev] with N a f h
      exact ⟨h.1, f.2.2.2.2.1, f.2.2.2.2.2.1, a⟩
    refine ⟨lt, npos, hc, hc', ?_, ⟨N0, f0.2.2.2.2.2.1⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk⟩ := hx.2
      obtain ⟨_, _, _, _, hQ, _, z, hz, _⟩ := f0
      have a := Q_at (δ i) lt x k hk N0
      refine ⟨(z + k) * ((N0 : ℤ) - x) - w i N0, ?_⟩
      rw [← hQ, ← hz] at a
      unfold Data.resid
      push_cast
      linear_combination a
    · refine meet _ hc.1 (InCls.self hc).2 ((hδ i hi).mono (fun N f => ?_))
      obtain ⟨z, _, t, _⟩ := f.2.2.2.2.2.2
      exact ⟨z, t⟩
    · refine meet _ hc'.1 (InCls.other hc' lt).2 ((hδ i hi).mono (fun N f => ?_))
      obtain ⟨z, _, _, t⟩ := f.2.2.2.2.2.2
      exact ⟨_, t⟩
  have dinj : ∀ i k : Fin b, 0 < τ i → 0 < τ k → SameType P (δ i) (δ k) → i = k := by
    intro i k hi hk s
    obtain ⟨N, a, fi, fk⟩ := (hev.and ((hδ i hi).and (hδ k hk))).exists
    obtain ⟨_, _, _, _, _, _, hc⟩ := a
    refine winj N hc i k ?_
    have : (w i N : ℚ) = (w k N : ℚ) := by
      rw [fi.2.2.2.2.1, fk.2.2.2.2.1, s.poly]
    exact_mod_cast this
  have Tcard : T.card = I.card := by
    rw [hT]
    refine Finset.card_image_of_injOn (fun i hi k hk e => ?_)
    rw [Finset.mem_coe, memI] at hi hk
    exact dinj i k hi hk (e ▸ ⟨fun _ => rfl, fun _ => Iff.rfl⟩)
  have bsum : I.card + d = b := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
      (fun i => 0 < τ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  obtain ⟨N1, h1⟩ := hev.exists
  obtain ⟨_, _, c1, c1P, c1H, c1B, c1b⟩ := h1
  have config : Config P H := c1P ▸ c1H ▸ c1.config
  have size : P.card + H.card + T.card + d ≤ 8 := by
    have := c1.card_le
    rw [c1P, c1H, c1B, c1b] at this
    omega
  have Tj : ∀ᶠ N in (U : Filter ℕ), ∀ e ∈ T, e.jInt N := by
    refine allfix.mono (fun N f e he => ?_)
    obtain ⟨i, hi, rfl⟩ := memT e he
    exact (f i hi).2.2.2.2.2.1
  have nbmask : ∀ e ∈ T, e.jInt nbar := by
    intro e he
    obtain ⟨N, h, a⟩ := (hev.and Tj).exists
    have := jInt_mod e (adm e he).lt (adm e he).hole'.1 N (a e he)
    rwa [h.2.1] at this
  have centres : d = 0 → HasCentres P T := by
    intro d0 x hx
    have ex : ∀ᶠ N in (U : Filter ℕ), ∃ i : Fin b, (N - x) ∣ w i N := by
      refine hev.mono (fun N ⟨_, _, c, eP, _, eB, hc⟩ => ?_)
      obtain ⟨v, hv, dv⟩ := c.centre x (eP ▸ hx)
      obtain ⟨i, hi⟩ := wsur N hc v (eB ▸ hv)
      exact ⟨i, hi ▸ dv⟩
    obtain ⟨i, hdiv⟩ := uex U _ ex
    have hi : 0 < τ i := by
      by_contra c
      have : i ∈ Dg := (memD i).2 c
      rw [Finset.card_eq_zero.1 d0] at this
      simp at this
    obtain ⟨lt, _, _, hc'⟩ := static i hi
    obtain ⟨N, a, f, g⟩ := (hdiv.and ((hδ i hi).and
      ((local_centre (δ i) lt hc'.1 x hx.1).filter_mono hU))).exists
    obtain ⟨cls, r0⟩ := g (w i N) f.2.2.2.2.2.1 f.2.2.2.2.1 a
    exact ⟨δ i, inT i hi, ⟨hx, cls⟩, r0⟩
  have weak : WeakCover P H T := by
    intro x hx hx1 u0 hu0
    by_contra no
    have hx8 : x ≤ 8 := hx.1
    set K : Set ℝ := ⋃ e ∈ {e ∈ (T : Set Data) | InCls P e x}, e.L x with hK
    have Kc : IsClosed K := by
      refine Set.Finite.isClosed_biUnion (T.finite_toSet.subset (Set.sep_subset _ _)) ?_
      intro e _
      exact isClosed_Icc
    have u0K : u0 ∈ Kᶜ := by
      intro c
      simp only [hK, Set.mem_iUnion] at c
      obtain ⟨e, he, hu⟩ := c
      exact no ⟨e, he.1, he.2, hu⟩
    obtain ⟨r, r0, ball⟩ := Metric.isOpen_iff.1 Kc.isOpen_compl u0 u0K
    set ε : ℝ := min (r / 2) (1 / 4) with hε
    have ε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have εr : 2 * ε ≤ r := by
      have := min_le_left (r / 2) (1 / 4 : ℝ); rw [hε]; linarith
    have ε4 : ε ≤ 1 / 4 := min_le_right _ _
    set lo : ℝ := -(x : ℝ) / zL H x with hlo
    set hi : ℝ := (x : ℝ) / zR H x with hhi
    have u0R : lo ≤ u0 ∧ u0 ≤ hi := hu0
    have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    have hxr8 : (x : ℝ) ≤ 8 := by exact_mod_cast hx8
    have lo2 : -8 ≤ lo ∧ lo ≤ -(1 / 2) := by
      rw [hlo]
      rcases zL_cases H x with e | e <;> rw [e] <;> push_cast <;> constructor <;> linarith
    have hi2 : 1 / 2 ≤ hi ∧ hi ≤ 8 := by
      rw [hhi]
      rcases zR_cases H x with e | e <;> rw [e] <;> push_cast <;> constructor <;> linarith
    set p : ℝ := max (u0 - ε / 2) (lo + ε / 8) with hp
    set q : ℝ := min (u0 + ε / 2) hi with hq
    have len : p + ε / 4 ≤ q := by
      have : p ≤ q - ε / 4 := by
        have : p + ε / 4 ≤ q := by
          rw [hq]
          refine le_min ?_ ?_
          · have : p ≤ u0 + ε / 4 := max_le (by linarith) (by linarith [u0R.1])
            linarith
          · have : p ≤ hi - ε / 4 :=
              max_le (by linarith [u0R.2]) (by linarith [lo2.2, hi2.1])
            linarith
        linarith
      linarith
    have pq : p ≤ q := by linarith
    have pp : u0 - ε / 2 ≤ p := le_max_left _ _
    have pl : lo + ε / 8 ≤ p := le_max_right _ _
    have qq : q ≤ u0 + ε / 2 := min_le_left _ _
    have qh : q ≤ hi := min_le_right _ _
    have p9 : -9 ≤ p := by linarith [lo2.1]
    have q9 : q ≤ 9 := by linarith [hi2.2]
    -- the other types and speeds are good on `[p, q]`
    have good : ∀ᶠ N in (U : Filter ℕ), ∀ i : Fin b, 0 < τ i → ∀ u ∈ Set.Icc p q,
        ¬ Bad N (w i N) (holeT N x u) := by
      refine eventually_all.2 (fun i => ?_)
      by_cases hi' : 0 < τ i
      swap
      · exact Eventually.of_forall (fun _ c => absurd c hi')
      obtain ⟨lt, npos, _, hc'⟩ := static i hi'
      by_cases cls : ((δ i).D : ℤ) ∣ ((δ i).n : ℤ) * ((x : ℤ) - (δ i).c)
      · filter_upwards [hδ i hi', (local_bad (δ i) lt npos x hx8 cls ε ε0).filter_mono hU]
          with N f g _ u hu bad
        have au : |u| ≤ 9 := abs_le.2 ⟨p9.trans hu.1, hu.2.trans q9⟩
        obtain ⟨a, bb⟩ := g (w i N) f.2.2.2.2.2.1 f.2.2.2.2.1 u au bad
        set a0 : ℝ := ((((δ i).resid x - 1) * (δ i).step : ℚ) : ℝ) with ha0
        set a1 : ℝ := ((((δ i).resid x + 1) * (δ i).step : ℚ) : ℝ) with ha1
        have s0 : 0 ≤ ((δ i).step : ℝ) := by
          have : (0 : ℚ) ≤ (δ i).step := by unfold Data.step; positivity
          exact_mod_cast this
        have a01 : a0 ≤ a1 := by
          rw [ha0, ha1]; push_cast; nlinarith
        set v := max a0 (min u a1) with hv
        have vL : v ∈ (δ i).L x := by
          unfold Data.L
          exact ⟨le_max_left _ _, max_le a01 (min_le_right _ _)⟩
        have vu : |v - u| ≤ ε := by
          rw [abs_le, hv]
          constructor
          · have : u - ε ≤ min u a1 := le_min (by linarith) (by linarith)
            have := this.trans (le_max_right a0 _)
            linarith
          · have : max a0 (min u a1) ≤ u + ε :=
              max_le (by linarith) ((min_le_left _ _).trans (by linarith))
            linarith
        have uu : |u - u0| < ε := by
          rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
        have vb : v ∈ Metric.ball u0 r := by
          rw [Metric.mem_ball, Real.dist_eq]
          have := abs_sub_le v u u0
          linarith
        apply ball vb
        simp only [hK, Set.mem_iUnion]
        exact ⟨δ i, ⟨inT i hi', hx, cls⟩, vL⟩
      · filter_upwards [hδ i hi', (local_good (δ i) lt hc'.1 x hx8 cls).filter_mono hU]
          with N f g _ u hu
        exact g (w i N) f.2.2.2.2.2.1 f.2.2.2.2.1 u
          (abs_le.2 ⟨p9.trans hu.1, hu.2.trans q9⟩)
    -- so the degenerate speeds cover `[p, q]`, which has too much measure
    set bd : Fin b → ℕ → ℝ := fun i N =>
      72 * (N : ℝ) / ((N : ℝ) - 9) ^ 2 + 4 * ((N : ℝ) ^ 2 / w i N) with hbd
    have t1 : Tendsto (fun N : ℕ => 72 * (N : ℝ) / ((N : ℝ) - 9) ^ 2) (U : Filter ℕ) (𝓝 0) := by
      have z : Tendsto (fun N : ℕ => 288 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 288
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (z.mono_left hU)
        ?_ ?_
      · exact Eventually.of_forall (fun N => by positivity)
      · refine hU ((eventually_ge_atTop 297).mono (fun N hN => ?_))
        have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
        have h9 : (0 : ℝ) < (N : ℝ) - 9 := by linarith
        show 72 * (N : ℝ) / ((N : ℝ) - 9) ^ 2 ≤ 288 / (N : ℝ)
        rw [div_le_div_iff₀ (pow_pos h9 2) (by linarith)]
        have : (N : ℝ) / 2 ≤ (N : ℝ) - 9 := by linarith
        have := pow_le_pow_left₀ (by positivity) this 2
        nlinarith
    have tsum : Tendsto (fun N => ∑ i ∈ Dg, bd i N) (U : Filter ℕ) (𝓝 0) := by
      have : Tendsto (fun N => ∑ i ∈ Dg, bd i N) (U : Filter ℕ) (𝓝 (∑ _i ∈ Dg, (0 : ℝ))) := by
        refine tendsto_finset_sum _ (fun i hi' => ?_)
        have τz : τ i = 0 := le_antisymm (not_lt.1 ((memD i).1 hi')) (hτ0 i)
        have t2 := (hτ i).const_mul 4
        rw [τz, mul_zero] at t2
        have := t1.add t2
        rwa [add_zero] at this
      simpa using this
    have small := tsum.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨N, a, gd, sm, e8⟩ := (hev.and (good.and (small.and
      ((ev_div_lt 8 (ε / 8) (by positivity)).filter_mono hU)))).exists
    obtain ⟨hN, _, c, eP, eH, eB, hc⟩ := a
    have hw1 : ∀ i : Fin b, 1 ≤ w i N := by
      intro i
      have m : w i N ∈ c.big := by rw [eB]; exact wmem N hc i
      have := c.isBig _ m
      omega
    have cov : Set.Icc p q ⊆ ⋃ i ∈ Dg, {u | u ∈ Set.Icc p q ∧ Bad N (w i N) (holeT N x u)} := by
      intro u hu
      have uU : u ∈ UN N c.H x := by
        rw [eH]
        refine UN_sup N H x hN hx8 ⟨?_, hu.2.trans qh⟩
        have := hu.1
        show lo + 8 / (N : ℝ) ≤ u
        linarith
      obtain ⟨v, hv, bad⟩ := c.holeCover x (eP ▸ hx) u uU
      obtain ⟨i, hi'⟩ := wsur N hc v (eB ▸ hv)
      subst hi'
      have : i ∈ Dg := (memD i).2 (fun h => gd i h u hu bad)
      exact Set.mem_biUnion this ⟨hu, bad⟩
    have m1 := measure_mono (μ := volume) cov
    have m2 := m1.trans (measure_biUnion_finset_le Dg _)
    have m3 : ∑ i ∈ Dg, volume {u | u ∈ Set.Icc p q ∧ Bad N (w i N) (holeT N x u)}
        ≤ ∑ i ∈ Dg, ENNReal.ofReal (bd i N) :=
      Finset.sum_le_sum (fun i _ => hole_measure N x (w i N) hN hx8 (hw1 i) p q p9 pq q9)
    have bd0 : ∀ i, 0 ≤ bd i N := fun i => by
      show 0 ≤ 72 * (N : ℝ) / ((N : ℝ) - 9) ^ 2 + 4 * ((N : ℝ) ^ 2 / w i N)
      positivity
    have m4 := m2.trans m3
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => bd0 i), Real.volume_Icc,
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => bd0 i))] at m4
    linarith
  refine ⟨P, H, T, d, nbar, config, adm, ?_, size, weak, ⟨nbar, hnb, nbmask⟩, hnb, nbmask,
    centres, ?_⟩
  · intro e he f hf s
    obtain ⟨i, hi, rfl⟩ := memT e he
    obtain ⟨k, hk, rfl⟩ := memT f hf
    rw [dinj i k hi hk s]
  · have all : ∀ᶠ N in (U : Filter ℕ), 297 ≤ N ∧ N % 2520 = nbar ∧ (∀ δ ∈ T, δ.jInt N) ∧
        ∃ c : NormalForm N, c.P = P ∧ c.H = H ∧
          (∀ δ ∈ T, ∃ w ∈ c.big, (w : ℚ) = δ.Q N) ∧
          ∃ Z ⊆ c.big, Z.card = d ∧ ∀ w ∈ c.big, w ∈ Z ∨ ∃ δ ∈ T, (w : ℚ) = δ.Q N := by
      filter_upwards [hev, allfix, Tj] with N a f tj
      obtain ⟨hN, hm, c, eP, eH, eB, hc⟩ := a
      refine ⟨hN, hm, tj, c, eP, eH, ?_, Dg.image (fun i => w i N), ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := memT e he
        exact ⟨w i N, eB ▸ wmem N hc i, (f i hi).2.2.2.2.1⟩
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact eB ▸ wmem N hc i
      · exact Finset.card_image_of_injOn (fun i _ k _ e => winj N hc i k e)
      · intro v hv
        obtain ⟨i, rfl⟩ := wsur N hc v (eB ▸ hv)
        by_cases h : 0 < τ i
        · exact Or.inr ⟨δ i, inT i h, (f i h).2.2.2.2.1⟩
        · exact Or.inl (Finset.mem_image_of_mem (fun i => w i N) ((memD i).2 h))
    exact all.frequently.filter_mono hU

end J8
