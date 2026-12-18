import WPointed
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K] {n : ℕ}

open Polynomial in
theorem specialize [Infinite K] (F : K → Cube K) (P : Cube (Polynomial K))
    (he : ∀ s i j k, eval s (P i j k) = F s i j k)
    (h : ∀ s, s ≠ 0 → BorderLE (F s) n) : BorderLE (F 0) n := by
  intro p hp
  let g : CoordPoly K →+* Polynomial K := MvPolynomial.eval₂Hom C (entries P)
  have ev (s : K) : (evalRingHom s).comp g = MvPolynomial.eval (entries (F s)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g]
    · intro i
      simp [g,entries,he]
  have heval (s : K) : eval s (g p) = MvPolynomial.eval (entries (F s)) p :=
    DFunLike.congr_fun (ev s) p
  have hz : X * g p = 0 := by
    apply Polynomial.funext
    intro s
    rw [eval_mul,eval_X,eval_zero,heval]
    by_cases hs : s = 0
    · rw [hs,zero_mul]
    · rw [h s hs p hp,mul_zero]
  rw [← heval,(mul_eq_zero.mp hz).resolve_left X_ne_zero,eval_zero]

open Polynomial in
theorem corner_line [Infinite K] (A B : Mat K)
    (h : ∀ s : K, s ≠ 0 → BorderLE (corner (A + s • B)) n) : BorderLE (corner A) n := by
  let P : Cube (Polynomial K) := fun i j k =>
    if bot k = top i ∧ top k = bot j then
      if top i = 1 ∧ bot j = 1 then
        C (A (bot i) (top j)) + X * C (B (bot i) (top j))
      else C ((1 : Mat K) (bot i) (top j))
    else 0
  have e (s : K) (i j k : I) :
      eval s (P i j k) = corner (A + s • B) i j k := by
    simp only [P,corner,table,shape]
    split_ifs <;> simp
    ring
  simpa using specialize (fun s => corner (A + s • B)) P e h

open Polynomial in
theorem quadratic_root [IsAlgClosed K] (u v : K) :
    ∃ x : K, x^2 - u * x + v = 0 := by
  let p : Polynomial K := X^2 - C u * X + C v
  have he : p.degree ≠ 0 := by
    intro h
    have hz := (degree_le_iff_coeff_zero p 0).mp h.le 2 (by decide)
    simp [p,coeff_X_pow] at hz
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p he
  exact ⟨x,by simpa [IsRoot,p] using hx⟩

end Corner
end

#print axioms Corner.specialize
#print axioms Corner.corner_line
#print axioms Corner.quadratic_root
