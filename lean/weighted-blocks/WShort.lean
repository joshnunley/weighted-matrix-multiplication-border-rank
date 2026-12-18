import WBase
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]
abbrev Two := I × I

def pair (a b : Vec K) (u : Two) := a u.1 * b u.2

theorem shorten {T : Cube K} {n : ℕ} {a b c : Fin (n+1) → Vec K}
    (h : Rep T a b c) (hd : ¬LinearIndependent K (fun i => pair (a i) (b i))) :
    RankLE T n := by
  obtain ⟨g,hg,u,hu⟩ := Fintype.not_linearIndependent_iff.mp hd
  let d := fun i k => c i k - g i * (c u k / g u)
  refine ⟨a ∘ u.succAbove,b ∘ u.succAbove,d ∘ u.succAbove,?_⟩
  intro i j k
  have e := congrFun hg (i,j)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,pair] at e
  have he : ∑ t, a t i * b t j * d t k = T i j k := by
    have hf (t) : a t i * b t j * d t k = a t i * b t j * c t k -
        (g t * (a t i * b t j)) * (c u k / g u) := by unfold d; ring
    simp only [hf,Finset.sum_sub_distrib,← Finset.sum_mul,e,zero_mul,sub_zero,h i j k]
  have hz : d u k = 0 := by simp [d,mul_div_cancel₀ _ hu]
  rw [Fin.sum_univ_succAbove _ u,hz,mul_zero,zero_add] at he
  exact he.symm

theorem RankLE.shortest {T : Cube K} {n : ℕ} (h : RankLE T n) :
    ∃ m ≤ n, ∃ a b c : Fin m → Vec K, Rep T a b c ∧
      LinearIndependent K (fun i => pair (a i) (b i)) := by
  induction n with
  | zero =>
    obtain ⟨a,b,c,hr⟩ := h
    exact ⟨0,le_rfl,a,b,c,hr,linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨a,b,c,hr⟩ := h
    by_cases hi : LinearIndependent K (fun i => pair (a i) (b i))
    · exact ⟨n+1,le_rfl,a,b,c,hr,hi⟩
    obtain ⟨m,hm,hs⟩ := ih (shorten hr hi)
    exact ⟨m,by omega,hs⟩

end Corner
end

#print axioms Corner.RankLE.shortest
