import OMAStatements.S_mo_282925

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_282925.main := fun h => by
  obtain ⟨C, hC, hc⟩ := h (WithTop (Finset (Set (Set ℕ)))) (Set.range fun x : Set (Set ℕ) => (↑({x} : Finset _) : WithTop (Finset _)))
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hle; simp_all)
  have hf := WithTop.strictMono_map_iff.2 (Finset.card_strictMono (α := Set (Set ℕ)))
  have : C.Countable := (Set.mapsTo_univ _ C).countable_of_injOn (fun c hc' d hd e => by
    by_contra hne; rcases hC hc' hd hne with h1 | h1
    exacts [(hf (h1.lt_of_ne hne)).ne e, (hf (h1.lt_of_ne (Ne.symm hne))).ne e.symm]) Set.countable_univ
  rw [Cardinal.mk_range_eq _ fun x y e => by simpa using e, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat] at hc
  exact absurd (hc.trans (Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_aleph0_iff.2 this.to_subtype)))
    (not_le.2 (Cardinal.cantor _))
