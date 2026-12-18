# How the two lower bounds work

[Paper](paper.md) · [Verification](../VERIFY.md) · [Lean sources](../lean/weighted-blocks)

## Start with a corner

Take the first three blocks to be identity matrices. Change only the fourth output.

| Last output | Exact, border | Reason |
|---|---|---|
| $cf+dh$ | 7, 7 | Every entry on the multiplication support is present. |
| $dh$ | 6, 6 | The six fixed products suffice. |
| $ch$ | 7, 6 | The exact cost jumps at a nilpotent corner. |
| $0$ | 6, 5 | Even the first three outputs need six exact products. |

For example, $ch+tcf$ costs six for $t\ne0$. Its corner has rank one and trace $t$. At zero the limiting formula still gives a border bound, but the exact argument below excludes every six-product formula. Over a finite field the parameter ranges over the algebraic closure in this argument. No sequence of distinct base-field parameters is needed.

In an input with three arbitrary invertible blocks, first make the changes in the opening of the paper. For example, let $M_{01}$ interchange the coordinates, $M_{00}=M_{10}=I$, $M_{11}=E_{01}$. Then $X=E_{00}$. The original trace is zero, yet both costs are six.

## Exact rank from three slices

The reusable step is [`Corner.saturated`](../lean/weighted-blocks/WCollision.lean). If the commutator kernel cannot be any larger than the solution space forced by the term count, then every kernel vector solves the individual product equations. For one product use the following two tests, writing $x=q_i s,y=q_i t,z=q_i w$.

| Case | Constraints |
|---|---|
| $f_i\ne0$ | $d_i x=f_i y,\quad e_i x=f_i z$ |
| $f_i=0$ | $x=0,\quad d_i z=e_i y$ |

These imply all three cross-relations. Even a completely unused product can be kept with the second convention. The extra constraint there is harmless because the dimension argument budgets two tests per slot. This explains why the Lean proof works for fixed-length expressions with padding.

[`Corner.separate_cost`](../lean/weighted-blocks/WSeparate.lean) masks out every term for which $d_i=0$ and $f_i=e_i$. The unmasked columns span the output, while the evaluation of the fixed space under $Q$ injects into the kernel of the masked map. Rank-nullity gives the required sum. `Corner.saturation_cost` derives the mask condition from nilpotence. It suffices to assume eventual vanishing for each $s\in L$ with $Us\in L$, since saturation forces preservation.

[`WFixed`](../lean/weighted-blocks/WFixed.lean) uses the top two coordinates. In [`WThree`](../lean/weighted-blocks/WThree.lean) the inputs are the three corrected slices. [`WExact`](../lean/weighted-blocks/WExact.lean) handles the last output. To check the corrected-slice lemma independently, run `bash scripts/verify.sh triple`.

**Where the proof can fail.** With $n=4$ and six allowed products the dimension estimate only guarantees a zero-dimensional solution space. The method cannot eliminate six from the first three slices. The seventh product for $T_N$ comes from eliminating a term in the fourth output, a step that need not persist under specialization.

## Border rank from three measurements

In [`WRows`](../lean/weighted-blocks/WRows.lean) the first and last coordinates specify the two summands of each measurement. A pair $(s,b)$ names an omitted wedge coordinate and a $B$ index, both in row order. The label of a pair is $4s+b$.

| $(j,k)$ | Summed labels | $(h,l)$ in the test vector | Surviving $u_{gh}$ |
|---|---|---|---|
| $(0,0)$ | $0,9$ | $(0,1)$ | $u_{\bar q,0}$ |
| $(1,0)$ | $2,11$ | $(1,1)$ | $u_{q,1}$ |
| $(1,1)$ | $6,15$ | $(1,0)$ | $u_{\bar q,1}$ |

For example, take $q=0$ in the middle line. The omitted square is $(0,0)$, the test uses $(1,1)$, the next square is $(g,1)$ and the last is $(\bar g,0)$. Only $g=0$ works. The surviving scalar is $u_{01}$. Swapping the rows handles $q=1$. Varying $p,q$ gives twelve pivots. The fourth choice $(h,l)=(0,0)$ can mix scalars and is unnecessary.

The names $A,\ldots,H$ in the small matrix denote weights. For $p=q$ some coincide. Subtracting the indicated multiples of rows gives
$$
   GDFu_{11}+ECHu_{10}=0,\qquad HBEu_{01}+FAGu_{00}=0 .
$$
All multipliers are nonzero products. This explains why the argument survives in small characteristic. With all weights one in characteristic three the vector $(-1,1,1,-1)$ solves the four equations. The extra row in each block is essential for this test.

[`WSecant`](../lean/weighted-blocks/WSecant.lean) gives the polynomial ceiling. [`WCore`](../lean/weighted-blocks/WCore.lean), [`WSparse`](../lean/weighted-blocks/WSparse.lean) and [`WHit`](../lean/weighted-blocks/WHit.lean) perform the block argument. [`WSeven`](../lean/weighted-blocks/WSeven.lean) concludes and passes to the algebraic closure. [`WResult`](../lean/weighted-blocks/WResult.lean) takes both minima over full support. [`WLocate`](../lean/weighted-blocks/WLocate.lean) classifies the larger family.

## The earlier case split

For comparison, [`WPivot`](../lean/weighted-blocks/WPivot.lean) retains the following argument from v0.1.0. It is checked in the complete build and sits outside the imports of the classification.

Use $S=B+C$ even if cancellation occurs, multiply all slices on the right by $S^{-1}$ and conjugate by the lower shear with off-diagonal block $-yN$. In this basis $S$ becomes the identity, and $A,B$ become
$$
   U=\begin{pmatrix} -zN&I\\xN&-yN\end{pmatrix},\qquad
   V=\begin{pmatrix}I&0\\0&0\end{pmatrix}.
$$
Their commutator has upper-right block $-I$, lower-left block $xN$ and zero diagonal blocks. Whenever it equals $ab-cd$ for columns $a,c$ and rows $b,d$, the top halves of the two columns are independent, as are the right halves of the rows. The zero diagonal blocks force the remaining halves to vanish. In particular $x=0$.

If one of five terms disappears from $S$, the other four give the identity. Absorb the coefficients. The resulting square matrices of columns and rows are mutual inverses. Thus $U-sR$ and $V-tR$ are simultaneously diagonal in some basis, with $R=uv$ the omitted product. Expanding their commutator gives
$$
   [U,V]=R(sV-tU)-(sV-tU)R .
$$
The observation above puts $R$ wholly in the upper-right block and sets $x=0$. Then $U-sR$ is strictly upper triangular and diagonalizable, hence zero. This is impossible since the top right of $U$ has rank two.

If all five terms appear, write $PQ=I$, $U=PDQ$, $V=PEQ$ with $D,E$ diagonal, and factor $I-QP=wf$ as a column times a row. Then
$$
     [U,V]=(PEw)(fDQ)-(PDw)(fEQ).
$$
Put $b=fDQ$, $c=PDw$, $\alpha=fDw$. We have $b_0=b_1=c_2=c_3=x=0$. The identities $DQ=QU+wb$ and $Dw=Qc+w\alpha$ force rows of $DQ$ to obey a common relation. Indeed let $d=D_{ii}\ne0$ and write $(r_0,r_1,r_2,r_3)$ for row $i$ of $Q$. The first two columns give $r_0=r_1=0$. The other equations read
$$
 d r_2=w_i b_2,\qquad d r_3=-y r_2+w_i b_3,\qquad d w_i=w_i\alpha.
$$
When $w_i=0$ this row vanishes. Otherwise $d=\alpha$. Thus for **every** row, including $d=0$,
$$
     (d r_3)\alpha b_2 = (d r_2)(\alpha b_3-y b_2).
$$
Some $d r_2$ is nonzero since $U_{02}=1$, giving $\alpha b_2\ne0$. Multiplication by $P$ carries the relation to $U$, where $U_{13}=1$ and $U_{12}=0$ contradict it.
