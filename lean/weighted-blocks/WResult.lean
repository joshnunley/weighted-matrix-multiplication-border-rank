import WUpper

/- Public statements. No hypotheses on characteristic, splitting or cardinality.
   The support is defined directly on tensors, independent of their weights. -/
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

def pattern (T : Cube K) : Prop :=
  ∀ a b c, T a b c ≠ 0 ↔ bot a = top b ∧ bot b = top c ∧ bot c = top a

theorem weighted_pattern {t : Weights K} (ht : full t) : pattern (weighted t) := by
  intro a b c
  rw [weighted]
  split
  · exact iff_of_true (ht _ _ _) (by assumption)
  · simp_all

def readWeights (T : Cube K) : Weights K :=
  fun i j k => T (addr i j) (addr j k) (addr k i)

theorem pattern.weights {T : Cube K} (h : pattern T) :
    full (readWeights T) ∧ weighted (readWeights T) = T := by
  constructor
  · intro i j k
    exact (h _ _ _).mpr (by simp)
  · funext a b c
    rw [weighted]
    split
    · rename_i e
      unfold readWeights
      rw [show addr (top a) (top b) = a by rw [← e.1,addr_parts],
        show addr (top b) (top c) = b by rw [← e.2.1,addr_parts],
        show addr (top c) (top a) = c by rw [← e.2.2,addr_parts]]
    · rename_i e
      exact (not_ne_iff.mp (mt (h a b c).mp e)).symm

/-- The rank of every nonzero weighting, including geometric border rank. -/
theorem weighted_exact (T : Cube K) (h : pattern T) :
    IsLeast {r : ℕ | RankLE T r} 7 ∧ IsLeast {r : ℕ | GeomLE T r} 7 := by
  obtain ⟨ht,e⟩ := h.weights
  have hu : RankLE T 7 := e ▸ upper ht
  have hl : ¬GeomLE T 6 := e ▸ lower ht
  have hb (m : ℕ) (hm : GeomLE T m) : 7 ≤ m := by
    by_contra! hc
    exact hl (hm.mono (by omega))
  exact ⟨⟨hu,fun m h' => hb m (RankLE.geometric h')⟩,⟨hu.geometric,fun m => hb m⟩⟩

/-- Minimum over all tensors with precisely this support. -/
theorem support_seven (K : Type*) [Field K] :
    IsLeast {r : ℕ | ∃ T : Cube K, pattern T ∧ RankLE T r} 7 ∧
    IsLeast {r : ℕ | ∃ T : Cube K, pattern T ∧ GeomLE T r} 7 := by
  let t : Weights K := fun _ _ _ => 1
  have h : full t := fun _ _ _ => one_ne_zero
  refine ⟨⟨⟨_,weighted_pattern h,upper h⟩,?_⟩,⟨⟨_,weighted_pattern h,(upper h).geometric⟩,?_⟩⟩
  · rintro r ⟨T,ht,hr⟩
    exact (weighted_exact T ht).1.2 hr
  · rintro r ⟨T,ht,hr⟩
    exact (weighted_exact T ht).2.2 hr

end Corner
end

#print axioms Corner.weighted_exact
#print axioms Corner.support_seven
