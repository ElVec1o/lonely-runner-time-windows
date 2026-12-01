/- J(8): the assembly (J8.tex, Section `sec:proof`), CONDITIONAL on the two statements still to be
formalized: `CertSA` (module 9, certificates for the 455 families) and `SevenSB` (module 10,
Lemma `lem:seven`).  Neither is proved here; the theorem below takes them as hypotheses. -/
import LRSpectrumFull.J8.Holes
import LRSpectrumFull.J8.Run.Table

set_option autoImplicit false

namespace J8

open Filter

/-- `w` is a speed of the family `f` at `N`. -/
def FamSpeed (f : Fm) (N w : ℕ) : Prop :=
  (∃ a, f.p.testBit a = true ∧ w = N - a) ∨
  (∃ a, f.h.testBit a = true ∧ w = 2 * N - 2 * a - 1) ∨
  ∃ i ∈ f.codes, (w : ℚ) = (dec i).Q N

/-- `N` is in the class of the family. -/
def InClass (f : Fm) (N : ℕ) : Prop := ∀ i ∈ f.codes, (dec i).jInt N

/-- OPEN (module 9): every family of `SA` has a good time for all large `N` of its class. -/
def CertSA : Prop :=
  ∀ f ∈ SA, ∀ᶠ N : ℕ in atTop, InClass f N →
    ∀ W : Finset ℕ, (∀ w ∈ W, FamSpeed f N w) → ¬ Covers N W

/-- OPEN (module 10): a family of `SB` with one further speed has a good time for all large `N`
of its class. -/
def SevenSB : Prop :=
  ∀ f ∈ SB, ∀ᶠ N : ℕ in atTop, InClass f N → ∀ v : ℕ, 0 < v →
    ∀ W : Finset ℕ, (∀ w ∈ W, w = v ∨ FamSpeed f N w) → ¬ Covers N W

/-- **Conditional** form of the theorem. -/
theorem J8_of_certs (hA : CertSA) (hB : SevenSB) :
    ∀ᶠ N : ℕ in atTop, ∀ W : Finset ℕ, W.card ≤ 8 → (∀ w ∈ W, 0 < w) → ¬ Covers N W := by
  classical
  by_contra no
  have often : ∃ᶠ N : ℕ in atTop, ∃ W : Finset ℕ, W.card ≤ 8 ∧
      (∀ w ∈ W, 0 < w) ∧ Covers N W := by
    refine (not_eventually.1 no).mono (fun N h => ?_)
    push Not at h
    exact h
  obtain ⟨P, H, T, d, nbar, L⟩ := limit_of_covers often
  have evA : ∀ᶠ N : ℕ in atTop, ∀ f ∈ SA.toFinset, InClass f N →
      ∀ W : Finset ℕ, (∀ w ∈ W, FamSpeed f N w) → ¬ Covers N W :=
    (eventually_all_finset _).2 (fun f hf => hA f (List.mem_toFinset.1 hf))
  have evB : ∀ᶠ N : ℕ in atTop, ∀ f ∈ SB.toFinset, InClass f N → ∀ v : ℕ, 0 < v →
      ∀ W : Finset ℕ, (∀ w ∈ W, w = v ∨ FamSpeed f N w) → ¬ Covers N W :=
    (eventually_all_finset _).2 (fun f hf => hB f (List.mem_toFinset.1 hf))
  obtain ⟨N, ⟨hN, _, Tj, c, eP, eH, reps, Z, Zsub, Zcard, split⟩, gA, gB⟩ :=
    (L.often.and_eventually (evA.and evB)).exists
  have cov : Covers N (speedsOf N P H c.big) := by
    rw [← eP, ← eH]; exact c.covers
  -- the speeds of the cover
  have mem : ∀ w ∈ speedsOf N P H c.big,
      (∃ a ∈ P, w = N - a) ∨ (∃ a ∈ H, w = 2 * N - 2 * a - 1) ∨ w ∈ c.big := by
    intro w hw
    unfold speedsOf at hw
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
    rcases hw with (⟨a, ha, e⟩ | ⟨a, ha, e⟩) | h
    · exact Or.inl ⟨a, ha, e.symm⟩
    · exact Or.inr (Or.inl ⟨a, ha, e.symm⟩)
    · exact Or.inr (Or.inr h)
  -- a listed family: its class contains `N`, and it provides the speeds of `U ⊆ T`
  have fam : ∀ (S : List Fm) (U : Finset Data), U ⊆ T → InFam S P H U →
      ∃ f ∈ S, InClass f N ∧ ∀ w ∈ speedsOf N P H c.big,
        FamSpeed f N w ∨ (w ∈ c.big ∧ ¬ ∃ δ ∈ U, (w : ℚ) = δ.Q N) := by
    intro S U UT ⟨f, hf, bits, M⟩
    refine ⟨f, hf, fun i hi => ?_, fun w hw => ?_⟩
    · obtain ⟨Ai, δ, hδ, s⟩ := M.of_code i hi
      have Aδ := L.adm δ (UT hδ)
      exact (s.jInt_iff Aδ.lt Ai.lt Ai.hole N).1 (Tj δ (UT hδ))
    · rcases mem w hw with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | h
      · exact Or.inl (Or.inl ⟨a, (bits.p a).2 ha, e⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨a, (bits.h a).2 ha, e⟩))
      · by_cases q : ∃ δ ∈ U, (w : ℚ) = δ.Q N
        · obtain ⟨δ, hδ, e⟩ := q
          obtain ⟨i, hi, s⟩ := M.of_mem δ hδ
          exact Or.inl (Or.inr (Or.inr ⟨i, hi, by rw [e, s.poly]⟩))
        · exact Or.inr ⟨h, q⟩
  have seven : ∀ U : Finset Data, U ⊆ T → InFam SB P H U → ∀ v : ℕ, 0 < v →
      (∀ w ∈ c.big, (¬ ∃ δ ∈ U, (w : ℚ) = δ.Q N) → w = v) → False := by
    intro U UT inF v v0 rest
    obtain ⟨f, hf, cls, sp⟩ := fam SB U UT inF
    refine gB f (List.mem_toFinset.2 hf) cls v v0 _ (fun w hw => ?_) cov
    rcases sp w hw with h | ⟨h, q⟩
    · exact Or.inr h
    · exact Or.inl (rest w h q)
  have P8 : P = Finset.Icc 1 8 → P.card = 8 := fun e => by rw [e]; simp
  have size := L.size
  by_cases T0 : T = ∅
  · have w0 : WeakCover P H ∅ := T0 ▸ L.weak
    obtain ⟨eP8, _⟩ := empty_types L.config w0 (by omega)
    have := P8 eP8
    have Z0 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
    have hole0 : IsHole c.P 0 := by
      rw [eP, eP8]
      exact ⟨by omega, by simp⟩
    obtain ⟨w, hw, _⟩ := c.centre 0 hole0
    rcases split w hw with h | ⟨δ, hδ, _⟩
    · rw [Z0] at h; simp at h
    · rw [T0] at hδ; simp at hδ
  have Tne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 T0
  have Tpos := Tne.card_pos
  have six : ¬ P.card + H.card + T.card ≤ 6 := fun h =>
    J8_no_six L.config T Tne L.adm L.weak L.mask h
  -- facts about a weak cover by a part of `T`
  have part : ∀ U ⊆ T, WeakCover P H U → P.card + H.card + U.card ≤ 7 →
      P.card + H.card + T.card ≤ 8 → U.Nonempty ∧ P.card + H.card + U.card = 7 ∨
        P.card + H.card + U.card ≤ 6 ∧ U = ∅ := by
    intro U UT wc le _
    by_cases U0 : U = ∅
    · subst U0
      obtain ⟨e, _⟩ := empty_types L.config wc (by simp at le ⊢; omega)
      have := P8 e
      simp at le
      omega
    · have Une := Finset.nonempty_iff_ne_empty.2 U0
      have mk : MaskCond U := by
        obtain ⟨n, a, b⟩ := L.mask
        exact ⟨n, a, fun δ hδ => b δ (UT hδ)⟩
      have : ¬ P.card + H.card + U.card ≤ 6 := fun h =>
        J8_no_six L.config U Une (fun δ hδ => L.adm δ (UT hδ)) wc mk h
      exact Or.inl ⟨Une, by omega⟩
  have maskU : ∀ U ⊆ T, MaskCond U := fun U UT => by
    obtain ⟨n, a, b⟩ := L.mask
    exact ⟨n, a, fun δ hδ => b δ (UT hδ)⟩
  by_cases s7 : P.card + H.card + T.card = 7
  · have rm : RangeMin P H T := by
      intro δ hδ wc
      have ce := Finset.card_erase_of_mem hδ
      have UT := Finset.erase_subset δ T
      rcases part _ UT wc (by omega) (by omega) with ⟨_, e⟩ | ⟨_, e⟩
      · omega
      · rw [e] at wc
        have := P8 (empty_types L.config wc (by omega)).1
        omega
    have inF := (J8_lists L.config T Tne L.adm L.weak L.mask rm (by omega)).2.1 s7
    have Z1 : Z.card ≤ 1 := by omega
    obtain ⟨v, v0, hv⟩ : ∃ v : ℕ, 0 < v ∧ ∀ w ∈ Z, w ∈ c.big → w = v := by
      by_cases z : Z.Nonempty
      · obtain ⟨v, hv⟩ := z
        have vb := c.isBig v (Zsub hv)
        exact ⟨v, by omega, fun w hw _ => Finset.card_le_one.1 Z1 w hw v hv⟩
      · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ z⟩
    refine seven T subset_rfl inF v v0 (fun w hw q => ?_)
    rcases split w hw with h | h
    · exact hv w h hw
    · exact absurd h q
  have s8 : P.card + H.card + T.card = 8 := by omega
  have d0 : d = 0 := by omega
  have Z0 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
  have allQ : ∀ w ∈ c.big, ∃ δ ∈ T, (w : ℚ) = δ.Q N := by
    intro w hw
    rcases split w hw with h | h
    · rw [Z0] at h; simp at h
    · exact h
  by_cases rm : RangeMin P H T
  · have inF := (J8_lists L.config T Tne L.adm L.weak L.mask rm (by omega)).2.2 s8
      (L.centres d0)
    obtain ⟨f, hf, cls, sp⟩ := fam SA T subset_rfl inF
    refine gA f (List.mem_toFinset.2 hf) cls _ (fun w hw => ?_) cov
    rcases sp w hw with h | ⟨h, q⟩
    · exact h
    · exact absurd (allQ w h) q
  · unfold RangeMin at rm
    push Not at rm
    obtain ⟨δ0, hδ0, wc⟩ := rm
    obtain ⟨U, hU, wcU, rmU⟩ := exists_rangeMin _ wc
    have UT : U ⊆ T := hU.trans (Finset.erase_subset _ _)
    have ce := Finset.card_erase_of_mem hδ0
    have Ule := Finset.card_le_card hU
    rcases part U UT wcU (by omega) (by omega) with ⟨Une, e7⟩ | ⟨_, e⟩
    · have inF := (J8_lists L.config U Une (fun δ hδ => L.adm δ (UT hδ)) wcU (maskU U UT)
        rmU (by omega)).2.1 e7
      have eU : U = T.erase δ0 := Finset.eq_of_subset_of_card_le hU (by omega)
      obtain ⟨v, hv, ev⟩ := reps δ0 hδ0
      have vb := c.isBig v hv
      refine seven U UT inF v (by omega) (fun w hw q => ?_)
      obtain ⟨δ, hδ, e⟩ := allQ w hw
      have : δ = δ0 := by
        by_contra ne
        exact q ⟨δ, eU ▸ Finset.mem_erase.2 ⟨ne, hδ⟩, e⟩
      have : (w : ℚ) = (v : ℚ) := by rw [e, ev, this]
      exact_mod_cast this
    · rw [e] at wcU
      have := P8 (empty_types L.config wcU (by omega)).1
      omega

end J8
