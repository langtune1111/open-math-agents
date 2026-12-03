import OMAStatements.S_arxiv_2611_19371

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean:0 (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @langtune1111 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2611_19371

private lemma mem_rothe_iff_inversions {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    toLex (i, j) ∈ rothe w ↔ toLex (i, w.symm j) ∈ inversions w := by
  change j < w i ∧ i < w.symm j ↔ i < w.symm j ∧ w (w.symm j) < w i
  rw [Equiv.apply_symm_apply]
  exact and_comm

private lemma mem_inversions_iff_rothe {n : ℕ} (w : Equiv.Perm (Fin n)) (i k : Fin n) :
    toLex (i, k) ∈ inversions w ↔ toLex (i, w k) ∈ rothe w := by
  rw [mem_rothe_iff_inversions, Equiv.symm_apply_apply]

private lemma le_of_lex {n : ℕ} {a b c d : Fin n} (h : toLex (a, b) ≤ toLex (c, d)) :
    a < c ∨ (a = c ∧ b ≤ d) :=
  Prod.Lex.toLex_le_toLex.mp h

private lemma lex_of_lt {n : ℕ} {a b c d : Fin n} (h : a < c) :
    toLex (a, b) ≤ toLex (c, d) :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inl h)

private lemma lex_of_eq {n : ℕ} {a b d : Fin n} (h : b ≤ d) :
    toLex (a, b) ≤ toLex (a, d) :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨hmem, hmax⟩
    refine ⟨(mem_rothe_iff_inversions w q p).mp hmem, ?_⟩
    intro x hx
    obtain ⟨⟨i, k⟩, rfl⟩ : ∃ pair : Fin n × Fin n, x = toLex pair := ⟨ofLex x, rfl⟩
    have hrothe : toLex (i, w k) ∈ rothe w := (mem_inversions_iff_rothe w i k).mp hx
    rcases le_of_lex (hmax hrothe) with hlt | ⟨hiq, hwk⟩
    · exact lex_of_lt hlt
    · rw [hiq]
      refine lex_of_eq ?_
      by_contra! hlt
      have hne : w k ≠ p := fun h => hlt.ne (by rw [← h, Equiv.symm_apply_apply])
      have hlt_p : w k < p := lt_of_le_of_ne hwk hne
      have hinv : toLex (w.symm p, k) ∈ inversions w := by
        change w.symm p < k ∧ w k < w (w.symm p)
        rw [Equiv.apply_symm_apply]
        exact ⟨hlt, hlt_p⟩
      have hrothe2 : toLex (w.symm p, w k) ∈ rothe w :=
        (mem_inversions_iff_rothe w (w.symm p) k).mp hinv
      have hqp : q < w.symm p := (show p < w q ∧ q < w.symm p from hmem).2
      rcases le_of_lex (hmax hrothe2) with hbad | ⟨hbad, _⟩
      · exact lt_asymm hqp hbad
      · exact hqp.ne hbad.symm
  · rintro ⟨hmem, hmax⟩
    refine ⟨(mem_rothe_iff_inversions w q p).mpr hmem, ?_⟩
    intro x hx
    obtain ⟨⟨i, j⟩, rfl⟩ : ∃ pair : Fin n × Fin n, x = toLex pair := ⟨ofLex x, rfl⟩
    have hinv : toLex (i, w.symm j) ∈ inversions w :=
      (mem_rothe_iff_inversions w i j).mp hx
    rcases le_of_lex (hmax hinv) with hlt | ⟨hiq, hws⟩
    · exact lex_of_lt hlt
    · rw [hiq]
      refine lex_of_eq ?_
      by_contra! hlt
      have hne : w.symm j ≠ w.symm p := fun h => hlt.ne (w.symm.injective h).symm
      have hlt_symm : w.symm j < w.symm p := lt_of_le_of_ne hws hne
      have hinv2 : toLex (w.symm j, w.symm p) ∈ inversions w := by
        change w.symm j < w.symm p ∧ w (w.symm p) < w (w.symm j)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ⟨hlt_symm, hlt⟩
      have hqi : i < w.symm j := (show j < w i ∧ i < w.symm j from hx).2
      have hq : q < w.symm j := hiq ▸ hqi
      rcases le_of_lex (hmax hinv2) with hbad | ⟨hbad, _⟩
      · exact lt_asymm hq hbad
      · exact hq.ne hbad.symm
