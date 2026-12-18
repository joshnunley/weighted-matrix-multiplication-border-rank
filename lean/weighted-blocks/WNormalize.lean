import WTransport
noncomputable section
namespace Corner
open Module Matrix

variable {K : Type*} [Field K]

/-- After permuting the rows and columns the exceptional corner is 11. -/
structure Three (M : Grid K) : Prop where
  a : (M 0 0).det ≠ 0
  b : (M 0 1).det ≠ 0
  c : (M 1 0).det ≠ 0

def residual (M : Grid K) := M 0 0 * (M 1 0)⁻¹ * M 1 1 * (M 0 1)⁻¹

theorem normalize {M : Grid K} (h : Three M) :
    MapsTo (table M) (corner (residual M)) ∧ MapsTo (corner (residual M)) (table M) := by
  let G : Bit → Mat K := ![1,M 0 0 * (M 1 0)⁻¹]
  let H : Bit → Mat K := ![(M 0 0)⁻¹,(M 0 1)⁻¹]
  let G' : Bit → Mat K := ![1,M 1 0 * (M 0 0)⁻¹]
  let H' : Bit → Mat K := ![M 0 0,M 0 1]
  have e1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.a)
  have e2 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.b)
  have e3 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.c)
  have e4 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.a)
  have e5 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.b)
  have e6 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.c)
  have ea : (fun i j => G i * M i j * H j) = shape (residual M) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [G,H,shape,residual,e1,e2,Matrix.mul_assoc _ (M 1 0)⁻¹ (M 1 0),e6]
  have eg (i) : G' i * G i = 1 := by
    fin_cases i <;> simp [G,G',← Matrix.mul_assoc,Matrix.mul_assoc _ (M 0 0)⁻¹ (M 0 0),e4,e3]
  have eh (j) : H j * H' j = 1 := by
    fin_cases j <;> simp [H,H',e4,e5]
  have eb : (fun i j => G' i * shape (residual M) i j * H' j) = M := by
    rw [← ea]
    funext i j
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eg,Matrix.one_mul,
      Matrix.mul_assoc,eh,Matrix.mul_one]
  have a := move G H M
  have b := move G' H' (shape (residual M))
  rw [ea] at a
  rw [eb] at b
  exact ⟨a,b⟩

end Corner
end

#print axioms Corner.normalize
