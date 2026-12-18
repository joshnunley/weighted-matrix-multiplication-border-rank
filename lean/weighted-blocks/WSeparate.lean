import WCollision
noncomputable section
namespace Corner
open Module Matrix
variable {K : Type*} [Field K]

open scoped Classical
variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
  {P : Matrix ι σ K} {Q : Matrix σ ι K} {F D E : σ → K}
  {U V : Matrix ι ι K}

/-- If the products that see a subspace L make no contribution to two
slices jointly spanning the output, we must pay for L separately. -/
theorem separate_cost (hi : P * diagonal F * Q = 1)
    (hu : P * diagonal D * Q = U) (hv : P * diagonal E * Q = V)
    (L : Submodule K (ι → K))
    (separate : ∀ x ∈ L, ∀ i, (Q *ᵥ x) i ≠ 0 → D i = 0 ∧ F i = E i)
    (cover : ∀ z, ∃ u v, U *ᵥ u + (1 - V) *ᵥ v = z) :
    Fintype.card ι + finrank K L ≤ Fintype.card σ := by
  let S : σ → K := fun i => if D i = 0 ∧ F i = E i then 0 else 1
  let A := (P * diagonal S).mulVecLin
  have first : diagonal S * diagonal D = diagonal D := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    unfold S
    split
    · rename_i h
      simp [h.1]
    · simp
  have next : diagonal S * diagonal (F-E) = diagonal (F-E) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    unfold S
    split
    · rename_i h
      simp [h.2]
    · simp
  have onto : Function.Surjective A := by
    intro z
    obtain ⟨u,v,rfl⟩ := cover z
    refine ⟨(diagonal D * Q) *ᵥ u + (diagonal (F-E) * Q) *ᵥ v,?_⟩
    simp only [A,Matrix.mulVecLin_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec]
    have h : P * diagonal (F-E) * Q = 1-V := by
      rw [show diagonal (F-E) = diagonal F - diagonal E from (Matrix.diagonal_sub F E).symm,Matrix.mul_sub,Matrix.sub_mul,hi,hv]
    rw [← Matrix.mul_assoc (P * diagonal S),Matrix.mul_assoc P,first,
      ← Matrix.mul_assoc (P * diagonal S),Matrix.mul_assoc P (diagonal S),next,hu,h]
  have inj : Function.Injective Q.mulVecLin := by
    have inv (x : ι → K) : (P * diagonal F) *ᵥ (Q.mulVecLin x) = x := by
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
    exact Function.LeftInverse.injective (g:=fun y => (P * diagonal F) *ᵥ y) inv
  have small : L.map Q.mulVecLin ≤ A.ker := by
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker]
    have zero : diagonal S *ᵥ (Q *ᵥ x) = 0 := by
      funext i
      rw [Matrix.mulVec_diagonal]
      by_cases e : (Q *ᵥ x) i = 0
      · simp [e]
      · simp [S,separate x hx i e]
    simp only [A,Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,zero,Matrix.mulVec_zero]
  have count := Submodule.finrank_mono small
  rw [← (Submodule.equivMapOfInjective Q.mulVecLin inj L).finrank_eq] at count
  have total := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Module.finrank_pi] at total
  omega

#print axioms separate_cost

/-- A tight commutator estimate forces an exact-rank gap whenever
the first slice acts nilpotently on the fixed space of the second. -/
theorem saturation_cost (hi : P * diagonal F * Q = 1)
    (hu : P * diagonal D * Q = U) (hv : P * diagonal E * Q = V)
    (L : Submodule K (ι → K))
    (inside : ∀ x, (U * V - V * U) *ᵥ x = 0 → x ∈ L)
    (fixed : ∀ x, x ∈ L ↔ V *ᵥ x = x)
    (nil : ∀ x ∈ L, U *ᵥ x ∈ L → ∃ n : ℕ, (U^n) *ᵥ x = 0)
    (cover : ∀ z, ∃ u v, U *ᵥ u + (1 - V) *ᵥ v = z)
    (tight : 2 * Fintype.card σ + finrank K L ≤ 3 * Fintype.card ι) :
    Fintype.card ι + finrank K L ≤ Fintype.card σ := by
  have sat := saturated hi hu hv L inside tight
  have stay (x) (hx : x ∈ L) : U *ᵥ x ∈ L := by
    have e := (sat x hx).1
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      (fixed _).mp hx,sub_eq_zero] at e
    exact (fixed _).mpr e.symm
  apply separate_cost hi hu hv L _ cover
  intro x hx i nz
  have one := ((sat x hx).2 i).2
  rw [(fixed _).mp hx] at one
  refine ⟨?_,(mul_right_cancel₀ nz one).symm⟩
  clear one
  by_contra ne
  obtain ⟨n,hn⟩ := nil x hx (stay x hx)
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec] at hn
    exact nz (by rw [hn,Matrix.mulVec_zero]; rfl)
  | succ n ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec] at hn
    have next := ((sat x hx).2 i).1
    have g : F i * (Q *ᵥ (U *ᵥ x)) i ≠ 0 := next ▸ mul_ne_zero ne nz
    exact ih _ (stay x hx) (right_ne_zero_of_mul g) hn

#print axioms saturation_cost

end Corner
end
