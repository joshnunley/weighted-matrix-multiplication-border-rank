import WExact
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

def Costs (T : Cube K) (r b : ℕ) : Prop :=
  IsLeast {m : ℕ | RankLE T m} r ∧ IsLeast {m : ℕ | GeomLE T m} b

theorem costs_of_bounds {T : Cube K} {r b : ℕ}
    (hu : RankLE T (r+1)) (hl : ¬RankLE T r)
    (gu : GeomLE T (b+1)) (gl : ¬GeomLE T b) : Costs T (r+1) (b+1) := by
  refine ⟨⟨hu,?_⟩,⟨gu,?_⟩⟩
  · intro m hm
    by_contra! e
    exact hl (RankLE.mono hm (by omega))
  · intro m hm
    by_contra! e
    exact gl (GeomLE.mono hm (by omega))

theorem Costs.transport {T S : Cube K} {r b : ℕ} (h : Costs T r b)
    (f : MapsTo T S) (g : MapsTo S T) : Costs S r b :=
  ⟨⟨f.exactRank h.1.1,fun _ hm => h.1.2 (g.exactRank hm)⟩,
   ⟨f.geometric h.2.1,fun _ hm => h.2.2 (g.geometric hm)⟩⟩

theorem costs_invertible {X : Mat K} (hd : X.det ≠ 0) : Costs (corner X) 7 7 :=
  costs_of_bounds (seven_upper X) (fun h => invertible_geometric hd h.geometric)
    (seven_upper X).geometric (invertible_geometric hd)

theorem costs_point {X : Mat K} (hd : X.det = 0) (ht : X.trace ≠ 0) :
    Costs (corner X) 6 6 := by
  have hn : X ≠ 0 := by intro h; simp [h] at ht
  exact costs_of_bounds (line_upper hd ht) (general_five X)
    (line_upper hd ht).geometric (line_low hd hn)

theorem costs_nil {X : Mat K} (hd : X.det = 0) (hn : X ≠ 0) (ht : X.trace = 0) :
    Costs (corner X) 7 6 := by
  obtain ⟨f,g⟩ := off_same hd hn ht
  exact costs_of_bounds (seven_upper X) (fun h => off_six (f.exactRank h))
    (g.geometric off_geometric) (line_low hd hn)

theorem costs_zero : Costs (corner (0 : Mat K)) 6 5 :=
  costs_of_bounds zero_upper (general_five _) zero_geometric zero_low

open Classical in
def costs (X : Mat K) : ℕ × ℕ :=
  if X.det ≠ 0 then (7,7)
  else if X = 0 then (6,5)
  else if X.trace = 0 then (7,6)
  else (6,6)

theorem corner_costs (X : Mat K) : Costs (corner X) (costs X).1 (costs X).2 := by
  classical
  by_cases hd : X.det = 0
  · by_cases hn : X = 0
    · subst X
      simpa [costs,hd] using (costs_zero (K := K))
    by_cases ht : X.trace = 0
    · simpa [costs,hd,hn,ht] using costs_nil hd hn ht
    · simpa [costs,hd,hn,ht] using costs_point hd ht
  · simpa [costs,hd] using costs_invertible hd

theorem block_costs {M : Grid K} (h : Three M) :
    Costs (table M) (costs (residual M)).1 (costs (residual M)).2 :=
  (corner_costs _).transport (normalize h).2 (normalize h).1

end Corner
end

#print axioms Corner.costs_nil
#print axioms Corner.costs_zero
#print axioms Corner.corner_costs
#print axioms Corner.block_costs
