/- J(8): two data of the same type have an integral index `j` at the same `N`
(J8.tex, remark after Definition `def:type`). -/
import LRSpectrumFull.J8.GenComplete

set_option autoImplicit false

namespace J8

/-- At a hole `x` of the class, `Q(N) = (j(N) + e_x)(N - x) + Q(x)` with `e_x` an integer. -/
theorem Q_at (d : Data) (h : d.c < d.c') (x : ℕ) (k : ℤ)
    (hk : (d.n : ℤ) * ((x : ℤ) - d.c) = d.D * k) (N : ℚ) :
    d.Q N = (d.j N + k) * (N - x) + d.Q x := by
  have hD : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  have hkQ : (d.n : ℚ) * ((x : ℚ) - d.c) = d.D * k := by exact_mod_cast hk
  have hk' : (k : ℚ) = (d.n : ℚ) * ((x : ℚ) - d.c) / d.D := by
    rw [hkQ]; field_simp
  rw [hk']
  unfold Data.Q Data.j
  field_simp
  ring

theorem j_sub (d : Data) (N M : ℚ) : d.j N - d.j M = (d.n : ℚ) / d.D * (N - M) := by
  unfold Data.j; ring

theorem SameType.jInt_iff {P : Finset ℕ} {d e : Data} (h : SameType P d e) (hd : d.c < d.c')
    (he : e.c < e.c') (hole : IsHole P e.c) (N : ℕ) : d.jInt N ↔ e.jInt N := by
  have hc : InCls P d e.c := (h.cls _).2 (InCls.self hole)
  obtain ⟨k, hk⟩ := hc.2
  have slope : (d.n : ℚ) / d.D = (e.n : ℚ) / e.D := by
    have h0 := h.poly 0
    have h1 := h.poly 1
    have h2 := h.poly 2
    rw [Q_expand d hd, Q_expand e he] at h0 h1 h2
    linear_combination (h2 - 2 * h1 + h0) / 2
  have at1 : e.j ((e.c : ℚ) + 1) = d.j ((e.c : ℚ) + 1) + k := by
    have a := Q_at d hd e.c k hk ((e.c : ℚ) + 1)
    have b : e.Q ((e.c : ℚ) + 1) = e.j ((e.c : ℚ) + 1) - e.rho := by
      unfold Data.Q; ring
    have c : e.Q (e.c : ℚ) = -e.rho := by
      unfold Data.Q; ring
    have p := h.poly ((e.c : ℚ) + 1)
    have q := h.poly (e.c : ℚ)
    linear_combination a - b - p + q + c
  have all : ∀ M : ℚ, e.j M = d.j M + k := by
    intro M
    have a := j_sub d M ((e.c : ℚ) + 1)
    have b := j_sub e M ((e.c : ℚ) + 1)
    rw [← slope] at b
    linear_combination b - a + at1
  rw [J8.jInt_iff d hd, J8.jInt_iff e he]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + k, by rw [all, hz]; push_cast; ring⟩
  · rintro ⟨z, hz⟩
    refine ⟨z - k, ?_⟩
    rw [all] at hz; push_cast; linear_combination hz

end J8
