import WWedge
noncomputable section
namespace Corner
open Module Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι : Type*} [Fintype ι]

theorem minor_sum (f : ι → Vec R) (g : ι → R) (b : Vec R) (i j : I) :
    minor (fun x => ∑ t, f t x * g t) b i j = ∑ t, g t * minor (f t) b i j := by
  simp only [minor,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem wedge_sum (f : ι → Vec R) (g : ι → R) (b : Vec R) (s x : I) :
    wedge (fun y => ∑ t, f t y * g t) b s x = ∑ t, g t * wedge (f t) b s x := by
  fin_cases s <;> fin_cases x <;> simp [wedge,minor_sum]

theorem wedge_flip (a b : Vec R) (s x : I) : wedge a b s x = -wedge b a s x := by
  fin_cases s <;> fin_cases x <;> simp [wedge,minor] <;> ring

theorem wedge_sum' (a : Vec R) (f : ι → Vec R) (g : ι → R) (s x : I) :
    wedge a (fun y => ∑ t, f t y * g t) s x = ∑ t, g t * wedge a (f t) s x := by
  rw [wedge_flip,wedge_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedge_flip (f i),mul_neg,neg_neg]

theorem wedge_scale (k : R) (a b : Vec R) (s x : I) :
    wedge (fun i => a i * k) b s x = k * wedge a b s x := by
  have h := wedge_sum (fun _ : Unit => a) (fun _ => k) b s x
  simpa using h

theorem wedge_hom (f : R →+* S) (a b : Vec R) (s x : I) :
    f (wedge a b s x) = wedge (fun i => f (a i)) (fun i => f (b i)) s x := by
  fin_cases s <;> fin_cases x <;> simp [wedge,minor]

end Corner
end

#print axioms Corner.wedge_sum
#print axioms Corner.wedge_sum'
