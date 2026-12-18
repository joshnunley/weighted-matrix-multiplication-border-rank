import WSix
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {n : ℕ}

def scale (T : Cube K) (u v w : Vec K) : Cube K :=
  fun i j k => (u i * v j * w k) * T i j k

theorem RankLE.scale {T : Cube K} (h : RankLE T n) (u v w : Vec K) :
    RankLE (Corner.scale T u v w) n := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun t i => u i * a t i,fun t j => v j * b t j,fun t k => w k * c t k,?_⟩
  intro i j k
  rw [Corner.scale,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def changeLast (r : K) (c : I) := if bot c = 1 ∧ top c = 1 then r else 1

theorem RankLE.last {X : Mat K} (h : RankLE (corner X) n) (r : K) :
    RankLE (corner (r • X)) n := by
  have eq : corner (r • X) = Corner.scale (corner X) 1 1 (changeLast r) := by
    funext a b c
    simp only [corner,table,shape,Corner.scale,changeLast,Pi.one_apply,one_mul]
    by_cases e : bot c = top a ∧ top c = bot b
    · simp only [e.1,e.2]
      by_cases f : top a = 1 ∧ bot b = 1
      · simp [f]
      · simp [f]
    · simp [e]
  rw [eq]
  exact h.scale _ _ _

theorem RankLE.correct {X Y : Mat K} (h : RankLE (corner X) n) (a b : Bit → K)
    (he : ∀ i j, Y i j = X i j + a i * b j) : RankLE (corner Y) (n+1) := by
  apply h.add_one (fun x => if top x = 1 then a (bot x) else 0)
    (fun y => if bot y = 1 then b (top y) else 0)
    (fun c => if bot c = 1 ∧ top c = 1 then 1 else 0)
  intro i j k
  simp only [corner,table,shape]
  split_ifs <;> simp [he] <;> grind

theorem diagonal (u : Bit → K) : RankLE (corner (Matrix.diagonal u)) 7 := by
  apply (six_products.last (u 1)).correct ![u 0,0] ![1,0]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pivotBlock]

end Corner
end

#print axioms Corner.RankLE.correct
#print axioms Corner.diagonal
