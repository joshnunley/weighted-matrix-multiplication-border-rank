import WResult
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {n : ℕ} {S T : Cube K}

abbrev CoordPoly (K : Type*) [Field K] := MvPolynomial Ix K

/-- Polynomial maps carrying short sums to short sums preserve the closure. -/
theorem BorderLE.image (h : BorderLE T n) (F : Cube K → Cube K)
    (P : Ix → CoordPoly K)
    (ev : ∀ U : Cube K, ∀ i, MvPolynomial.eval (entries U) (P i) = entries (F U) i)
    (ok : ∀ U, RankLE U n → RankLE (F U) n) : BorderLE (F T) n := by
  let g : CoordPoly K →+* CoordPoly K := MvPolynomial.eval₂Hom MvPolynomial.C P
  have hf (U : Cube K) :
      (MvPolynomial.eval (entries U)).comp g = MvPolynomial.eval (entries (F U)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
    · intro i
      simp [g,ev]
  intro p hp
  rw [← hf]
  apply h (g p)
  intro U hu
  rw [← RingHom.comp_apply,hf]
  exact hp _ (ok _ hu)

def mix (G H : Bit → Mat K) (T : Cube K) : Cube K := fun a b c =>
  ∑ x, ∑ y, G (top a) (bot a) x *
    T (addr (top a) x) (addr y (bot b)) c * H (bot b) y (top b)

theorem RankLE.mix (h : RankLE T n) (G H : Bit → Mat K) :
    RankLE (Corner.mix G H T) n := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun i u => ∑ x, G (top u) (bot u) x * a i (addr (top u) x),
    fun i v => ∑ y, b i (addr y (bot v)) * H (bot v) y (top v),c,?_⟩
  intro u v w
  unfold Rep at h
  simp only [Corner.mix,h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin n))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem BorderLE.mix (h : BorderLE T n) (G H : Bit → Mat K) :
    BorderLE (Corner.mix G H T) n := by
  let P : Ix → CoordPoly K := fun i =>
    ∑ x, ∑ y, MvPolynomial.C (G (top i.1) (bot i.1) x) *
      MvPolynomial.X (addr (top i.1) x,addr y (bot i.2.1),i.2.2) *
      MvPolynomial.C (H (bot i.2.1) y (top i.2.1))
  refine h.image (Corner.mix G H) P ?_ (fun _ hu => hu.mix G H)
  intro U i
  simp [P,entries,Corner.mix]

theorem mix_grid (G H : Bit → Mat K) (M : Grid K) :
    mix G H (table M) = table (fun i j => G i * M i j * H j) := by
  funext a b c
  simp only [mix,table,bot_addr,top_addr,Matrix.mul_apply]
  by_cases e : bot c = top a ∧ top c = bot b
  · simp only [if_pos e,Finset.sum_mul]
    rw [Finset.sum_comm]
  · simp [e]

end Corner
end

#print axioms Corner.BorderLE.image
#print axioms Corner.BorderLE.mix
#print axioms Corner.mix_grid
