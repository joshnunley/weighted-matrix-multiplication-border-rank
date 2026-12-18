import WCosts
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

def pull (a b c : I → I) (T : Cube K) : Cube K := fun i j k => T (a i) (b j) (c k)

theorem RankLE.pullback {T : Cube K} {m : ℕ} (h : RankLE T m) (a b c : I → I) :
    RankLE (pull a b c T) m := by
  obtain ⟨u,v,w,e⟩ := h
  exact ⟨fun i => u i ∘ a,fun i => v i ∘ b,fun i => w i ∘ c,
         fun i j k => e (a i) (b j) (c k)⟩

theorem BorderLE.pullback {T : Cube K} {m : ℕ} (h : BorderLE T m) (a b c : I → I) :
    BorderLE (pull a b c T) m := by
  refine h.image (pull a b c) (fun i => MvPolynomial.X (a i.1,b i.2.1,c i.2.2))
    ?_ (fun _ hr => hr.pullback a b c)
  intro U i
  simp [entries,pull]

theorem pull_maps (T : Cube K) (a b c : I → I) : MapsTo T (pull a b c T) :=
  ⟨fun h => h.pullback a b c,fun h => h.pullback a b c,
    fun h => BorderLE.pullback h a b c⟩

def orient (M : Grid K) (s t : Equiv.Perm Bit) : Grid K := fun i j => M (s i) (t j)

theorem orient_maps (M : Grid K) (s t : Equiv.Perm Bit) :
    MapsTo (table M) (table (orient M s t)) := by
  let a : I → I := fun i => addr (s (top i)) (bot i)
  let b : I → I := fun j => addr (top j) (t (bot j))
  let c : I → I := fun k => addr (t (top k)) (s (bot k))
  have e : pull a b c (table M) = table (orient M s t) := by
    funext i j k
    simp [pull,table,a,b,c,orient]
  rw [← e]
  exact pull_maps _ _ _ _

theorem permuted_costs (M : Grid K) (s t : Equiv.Perm Bit) (h : Three (orient M s t)) :
    Costs (table M) (costs (residual (orient M s t))).1 (costs (residual (orient M s t))).2 := by
  have e := orient_maps (orient M s t) s.symm t.symm
  have he : orient (orient M s t) s.symm t.symm = M := by funext i j; simp [orient]
  rw [he] at e
  exact (block_costs h).transport e (orient_maps M s t)

/-- The exception is allowed at (i,j). It need not be singular. -/
def atCorner (M : Grid K) (i j : Bit) :=
  residual (orient M (Equiv.swap 1 i) (Equiv.swap 1 j))

theorem classify (M : Grid K) (i j : Bit)
    (h : ∀ a b, a ≠ i ∨ b ≠ j → (M a b).det ≠ 0) :
    IsLeast {m : ℕ | RankLE (table M) m} (costs (atCorner M i j)).1 ∧
    IsLeast {m : ℕ | GeomLE (table M) m} (costs (atCorner M i j)).2 := by
  have e (u : Bit) : Equiv.swap 1 u 0 ≠ u := by
    intro hu
    exact (show (0 : Bit) ≠ 1 by decide)
      ((Equiv.swap 1 u).injective (hu.trans (Equiv.swap_apply_left 1 u).symm))
  exact permuted_costs M (Equiv.swap 1 i) (Equiv.swap 1 j)
    ⟨h _ _ (.inl (e i)),h _ _ (.inl (e i)),h _ _ (.inr (e j))⟩

end Corner
end

#print axioms Corner.pull_maps
#print axioms Corner.permuted_costs
#print axioms Corner.classify
