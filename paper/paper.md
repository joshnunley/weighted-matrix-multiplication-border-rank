# Rank and border rank of weighted two-by-two matrix multiplication over every field

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** For four bilinear pairings arranged in a two-by-two grid, assume at least three coefficient matrices are invertible. We prove that the rank and trace of a normalized fourth matrix determine the ordinary tensor rank and the geometric border rank. Every full weighting of two-by-two matrix multiplication has both ranks seven, including in characteristics two and three. A nonzero nilpotent corner has exact rank seven and border rank six. The proofs combine an augmented tangency matrix with an obstruction for three corrected output slices. The classification is formalized in Lean 4.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematical reasoning, proof development, code, Lean formalization and writing. Fresh-context AI review is part of the release process. Independent human verification and peer review are outstanding. See [the contribution record](https://github.com/joshnunley/weighted-matrix-multiplication-border-rank/blob/v0.1.0/AI_USE.md).

## Four pairings

Over a field $K$ take two input vectors $u_0,u_1$ of length two and two more $v_0,v_1$. The four outputs are
$$
                   u_i^{\mathsf T} M_{ij} v_j,\qquad i,j\in\{0,1\}.
$$
Suppose at least three of the two-by-two matrices $M_{ij}$ are invertible. Relabel to put the possible exception last. Let
$$
                X=M_{00} M_{10}^{-1} M_{11} M_{01}^{-1}.
$$
The following table gives ordinary tensor rank over $K$ and geometric border rank over its algebraic closure.

| Normalized corner | Exact | Border |
|---|---:|---:|
| $\det X\ne0$ | 7 | 7 |
| $\operatorname{rank} X=1,\ \operatorname{tr}X\ne0$ | 6 | 6 |
| $\operatorname{rank} X=1,\ \operatorname{tr}X=0$ | 7 | 6 |
| $X=0$ | 6 | 5 |

The trace test uses the **normalized** corner. Indeed put $r_0=u_0^{\mathsf T}$, $s_0=M_{00}v_0$, $s_1=M_{01}v_1$, $r_1=u_1^{\mathsf T}M_{10}M_{00}^{-1}$. The outputs become $r_0s_0,r_0s_1,r_1s_0,r_1Xs_1$. A common inner basis change conjugates $X$. Write the rows as $(a,b),(c,d)$ and the columns as $(e,g)^{\mathsf T},(f,h)^{\mathsf T}$. Call this tensor $T_X$. In the third case one may take $X=N=E_{01}$ with upper-right entry one and all others zero. This gives the particularly simple example
$$
                 (ae+bg,\ af+bh,\ ce+dg,\ ch).
$$

This classification extends weighted two-by-two multiplication to arbitrary invertible corner changes without requiring the eigenvalues to lie in $K$. The trace-zero singular case has different exact and limiting costs. The last row is the classical missing-entry problem of Bini, Capovani, Lotti and Romani. Compare [Landsberg and Ryder, §6](https://arxiv.org/pdf/1509.08323#page=5) and [Bläser, Christandl and Zuiddam, §2](https://arxiv.org/pdf/1705.09652#page=5) for the diagonal perturbation and its attribution to de Groote. We make no claim concerning priority.

Throughout, exact rank is the minimum number of products of one linear form in each input family, with arbitrary linear output combinations. Geometric border rank is the minimum $r$ for which the tensor, after scalar extension to $\overline K$, belongs to the Zariski closure of tensors of rank at most $r$. This convention matters for finite fields. Invertible changes on any of the three spaces preserve both quantities. Applying a singular linear map cannot increase either quantity.

## 1. Six fixed products and a rank-one change

Use the following six scalar products, a rearrangement of Strassen with one product removed.
$$
\begin{array}{ll}
 m_1=(a+b+d)(e+h-g),& m_2=(a+c+b+d)e,\\
 m_3=a(f-e-h+g), & m_4=(b+d)(g-e),\\
 m_5=(a+b)(h-g),& m_7=-dh.
\end{array}
$$
Direct expansion gives the four answers for $X=E_{11}$, the projector onto the second coordinate,
$$
          z=m_1+m_4-m_5+m_7,\quad z+m_3+m_5,\quad m_2+m_4-z,\quad -m_7 .
$$
For any rank-one idempotent $P$ make the inner basis change carrying $E_{11}$ to $P$. Multiplying only the last answer by $\delta\ne0$ gives $T_{\delta P}$. It remains to express $X-\delta P$ by at most one product.

* For scalar $X=\delta I\ne0$ use this $\delta$ and any $P$.
* For nonscalar invertible $X$ take **any** $\delta\ne0$. Choose a column $p$ independent from $X^{-1}p$. Such a column exists even over two elements, since if the two basis columns are eigenvectors their sum works unless the eigenvalues agree. Choose a row $q$ with $qp=1$ and $qX^{-1}p=\delta^{-1}$. Then $P=pq$ is idempotent and $(X-\delta P)X^{-1}p=0$.
* For rank one take $p$ spanning the image and $qp=1$. The difference takes values on that line. If the trace is nonzero we may set $\delta=\operatorname{tr}X$ and $P=X/\delta$, with zero remainder.
* For $X=0$ the three dot products themselves cost six.

In particular every weighting on the original eight entries has exact rank at most seven. The construction here works without diagonalizing $X$. For several tables with the same output coordinates the six readouts and the extra last-output readout are common whenever a shared admissible $\delta$ exists. Every nonscalar invertible corner accepts every nonzero $\delta$.

## 2. Why every full weighting costs seven

Let $A,B,C$ have respective bases indexed by $ij,jk,ki$ for $i,j,k\in\{0,1\}$. Consider
$$
T=\sum_{i,j,k}t_{ijk}\,e_{ij}\otimes e_{jk}\otimes e_{ki},\qquad t_{ijk}\ne 0.
$$
The third factor labels outputs in transposed order. Each output is a pairing with an invertible diagonal block. Section 1 gives seven products. Bläser, Christandl and Zuiddam proved the minimum exact rank over the support is seven over any field, and the border support result over the complex numbers. The next argument proves the geometric lower bound uniformly, including characteristic three.

The starting point is the tangency flattening of Doležálek and Michałek, Proposition 5.1. The ordinary quadratic flattening adds several maps before taking their rank. We keep selected rows of the maps as extra columns. In a short decomposition, those rows must occupy a common low-dimensional space. This gives polynomial equations even at points where the quadratic flattening drops rank.

### Retaining a common row space

Work more generally with $T\in A\otimes B\otimes C$ in positive dimensions $(a,b,c)$, and $0\le p\le a-2$. Let
$$
X=\Lambda^p A\otimes B^*\otimes C^*,\qquad W=\Lambda^{p+2} A\otimes B.
$$
Read $x\in X$ as a bilinear map with values in $\Lambda^p A$. Write any expansion $T=\sum_j a_j\otimes b_j\otimes c_j$. For $z=a_0\otimes b_0$ put
$$
H_T(z)x=\sum_j a_0\wedge a_j\wedge x(b_0,c_j)\otimes b_j\in W.
$$
Extend linearly to $z\in A\otimes B$. This is linear in $T$. The usual quadratic matrix $F_T:X\to W\otimes C$ is
$$
F_T x=\sum_i H_T(a_i\otimes b_i)x\otimes c_i .
$$
Both expressions are independent of the expansion by multilinearity.

Choose **any** projection or linear measurement $\pi:W\to K^h$, $h\ge1$. Form a single matrix with target $(X^*)^h$,
$$
J_T=\left[\ I_h\otimes F_T^{\mathsf T}\ \middle|\ z\mapsto\operatorname{vec}(\pi H_T(z))\ \right].
$$
Vectorization stacks the $h$ rows, each of which is an element of $X^*$. If the geometric border rank of $T$ is at most $r\ge1$, then
$$
\boxed{\operatorname{rank}J_T\le h\binom{a-2}{p} r(r-1)+ab-r.}
$$

**Proof.** First take a shortest exact expansion of length $m\le r$. Then $z_i=a_i\otimes b_i$ are linearly independent. Any dependence would eliminate a term by changing the $c_i$. Let $L\subseteq X^*$ be the sum of the row spaces of the $H_T(z_i)$. Each ordered pair $i,j$ contributes rank at most $\binom{a-2}{p}$ by wedging with $a_i,a_j$, and $i=j$ gives zero. Thus $\dim L\le\binom{a-2}{p}m(m-1)$.

All columns in the first part of $J_T$ belong to $L^h$. The second part, evaluated on the $m$ independent inputs $z_i$, also lies in $L^h$. A complement to their span costs at most $ab-m$ more dimensions. This proves the bound for $m$. The formula is increasing for $m\ge1$ and the zero tensor is immediate. Finally, all entries are polynomial in $T$, so larger minors vanish on the closure. In particular no limiting choice of a shortest decomposition or of a basis of the kernel is required.

### A nonsingular minor on the full support

Take $a=b=c=4$, $p=1$ and $h=3$. The quadratic matrix has size $64$ by $64$. The new one has size $192$ by $208$ with rank ceiling **190** at $r=6$. Here is a choice of 192 columns that stays independent on the entire support.

Use zero-based coordinates $2i+j,2j+k,2k+i$. Exterior basis wedges are in increasing order. Number a coordinate of $W$ by $4s+j$, where $s$ is the **omitted** index of the triple wedge and $j$ the $B$ label. The three rows of $\pi$ sum the coordinate pairs
$$
(0,9),\qquad (2,11),\qquad (6,15).
$$
In the tensor product bases for the large matrix, use lexicographic order of the **present** exterior indices, then $B$, then $C$, starting at zero. Thus larger missing indices come first. Within each of the three copies of $F_T^{\mathsf T}$, set aside four blocks indexed by $p,q\in\{0,1\}$ (local bits only in this section). The ordered row and column lists are
$$
I_{pq}=(9,17,40,48)+4p+2q,\quad
D_{pq}=(0,24,33,57)+2p+4q .
$$
Each of the other 48 rows and columns belongs to a singleton block, a signed product of two of the weights. For each copy $\ell=0,1,2$ and block $p,q$, omit column $D_{pq}[k]$ in that copy and add column $j+p$ from the last sixteen, according to the table.

| $q$ | $k$ for copies $0,1,2$ | $j$ for copies $0,1,2$ |
|---:|---|---|
| 0 | $1,2,0$ | $12,14,10$ |
| 1 | $3,0,2$ | $4,6,2$ |

After the singleton pivots, each added column has a single nonzero remaining entry, at $I_{pq}[k]$ of its indicated copy. It is a signed input weight. This leaves the twelve principal three-row cofactors.

To prove the bound it suffices to handle normalized tensors. Before forming the matrix, scale the three pair labels to make every $t_{ijk}$ one except $t_{111}=\lambda\ne0$. The scaling factors to divide out are $t_{ij0}$, $t_{0jk}/t_{0j0}$, $t_{i0k}t_{000}/(t_{i00}t_{00k})$. This normalization suffices for a border support lower bound since the three changes of basis are invertible. Direct substitution gives the following transpose of the block, where $s=\lambda^q$ and $t=\lambda^p$,
$$
\begin{pmatrix}
 1&-1&-1&0\\
 s&-s&0&1\\
 -t&0&t&-1\\
 0&s&t&-1
\end{pmatrix}.
$$
Deleting the same row and column $k=0,1,2,3$ gives determinants $-st,t,-s,st$ respectively. They work in characteristic two as well. This proves rank 192 after normalization.

Thus the augmented matrix exceeds the ceiling 190. None of the cofactor tests uses division by a small integer. In particular every full weighting, after normalization and hence also before it, has geometric border rank seven.

## 3. Passing to arbitrary corners

For invertible $X$, triangularize over the algebraic closure. Conjugation by a diagonal one-parameter group tending to zero on the upper-right entry leaves a diagonal corner with both diagonal entries nonzero. This limit is a fully weighted multiplication table. The augmented tangency minor in Section 2 excludes border rank six, including in characteristic three. Closedness proves the lower bound for $T_X$.

For the other cases project the four coordinates of the first input to a three-space $U$ and use the degree-one Koszul map from the output dual tensored with $U$ to $\Lambda^2 U$ tensored with the second input forms. For a decomposable term $a\otimes b\otimes c$ this map takes $\phi\otimes x$ to $\phi(c)(a\wedge x)\otimes b$. Each product costs at most two in matrix rank, and the same bound per term holds on the closure by minors. The two columns add their ranks, and their maxima hold simultaneously by intersecting nonempty open sets over the algebraic closure. The first column has two identities. Map their rows to $(e_0,e_1)$ and $(e_1,e_2)$ in a basis of $U$. The map
$$
      (x,y)\longmapsto(e_0\wedge x+e_1\wedge y,\ e_1\wedge x+e_2\wedge y)
$$
is invertible by comparing wedge coordinates. If the corner has rank one the other column has one identity and one rank-one block. Changing bases for this column alone permits rows $(e_0,e_1)$ and $(e_2,0)$ after projection. Its kernel consists of $x=0$ and $y$ proportional to $e_2$, so its rank is five. For a zero corner the other column has rank three. The resulting totals eleven and nine give lower bounds six and five.

In the normal form $N=E_{01}$, the trace-zero rank-one corner is a limit of rank-one corners $N+t E_{00}$ of nonzero trace, hence has border rank at most six. For zero corner a form of the [BCLR degeneration](https://arxiv.org/pdf/1509.08323#page=5) suffices. Label the three outputs $\gamma,\beta,\alpha$ in that order. The sum
$$
\begin{aligned}
 &\alpha(e+g)(a+td)-(\alpha-t\gamma)e(a+t(d-c))\\
 &\quad+\beta(g+tf)(a+b)+(\beta-t\gamma)(-g+t(h-f))b-(\beta+\alpha)ga
\end{aligned}
$$
has constant term zero and linear coefficient $\gamma(ae+bg)+\beta(af+bh)+\alpha(ce+dg)$. Divide by $t$ and specialize at zero. This argument uses polynomial identities over the integers and survives in characteristic two.

## 4. A five-product obstruction with arbitrary corrections

The following step separates the two rank-one rows of the table. Let $N=E_{01}$ as above. For **all** $x,y,z\in K$ the three slices
$$
 A=\begin{pmatrix}I&0\\0&xN\end{pmatrix},\qquad
 B=\begin{pmatrix}0&I\\0&yN\end{pmatrix},\qquad
 C=\begin{pmatrix}0&0\\I&zN\end{pmatrix}
$$
require at least six exact products. These are the first three outputs with arbitrary multiples of $ch$ added.

Suppose at most five rank-one matrices span these slices. Work over an infinite extension and fix the coefficients of a shortest such expression. Choose a generic nonzero $\lambda$ so that any product invisible in $B+\lambda C$ has zero coefficients in both $B$ and $C$. Replace $C$ by $\lambda C$ and rescale the lower two rows of all slices by $\lambda^{-1}$. This only changes the parameters and lets us take $\lambda=1$. Put
$$
 S=B+C,\qquad
 U=AS^{-1}=\begin{pmatrix}-(y+z)N&I\\xN&0\end{pmatrix},\qquad
 V=BS^{-1}=\begin{pmatrix}I&0\\yN&0\end{pmatrix}.
$$
Here $S$ is invertible since its off-diagonal blocks are identities and its top-left block vanishes. $V$ is a projector. At least four products occur in $S$.

If just four occur, after normalization these four sum to the identity and are simultaneous diagonal units in a basis. Then $V$ is diagonal there and $U$ differs from a diagonal matrix by at most one rank-one matrix. Thus $VU(I-V)$ has rank at most one. But it sends $(0,w)$ to $(w,yNw)$, a contradiction.

All five therefore occur in $S$. Write the normalized terms as columns of $P$ times corresponding rows of $Q$, absorbing the five nonzero coefficients of $S$. Then $PQ=I_4$ and $U=P D_1 Q$, $V=P D_2 Q$ for diagonal matrices $D_i$. Splitting $K^5=\operatorname{im}Q\oplus\ker P$ identifies these diagonal matrices with commuting diagonalizable extensions
$$
          \widehat U=\begin{pmatrix}U&a\\ b&t\end{pmatrix},
          \qquad
          \widehat V=\begin{pmatrix}V&c\\ d&s\end{pmatrix}.
$$
Consequently
$$
      cb-ad=[U,V]=\begin{pmatrix}yN&-I\\ xN&-yN\end{pmatrix}.
$$
The displayed matrix has rank two plus the rank of $xN$, by eliminating on $-I$ and using $N^2=0$. Thus $x=0$. Its kernel and image now coincide with $D=\{(w,yNw)\}$. Since the rank is two, $a,c$ span $D$ and $b,d$ annihilate $D$.

Now $U$ is nilpotent and preserves $D$, sending $(w,yNw)$ to $(-zNw,0)$. Thus $\widehat U$ preserves the flag $D\subset D\oplus K\subset K^4\oplus K$ where $K$ is the last added coordinate. Its actions on the first two-dimensional piece and on the final two-dimensional quotient are nilpotent. A diagonalizable operator with four zero eigenvalues counted with multiplicity in dimension five has rank at most one. Yet the upper-right identity block of $U$ gives rank at least two. This contradiction proves the obstruction.

For $T_0$ take $x=y=z=0$. Projecting away the last output therefore proves an exact lower bound of six in every case. For $T_N$, if six terms sufficed, some term would have nonzero coefficient in the last output. Subtract multiples of this output from the first three to eliminate that term and drop the last output. This would give five products for one of the triples just excluded. Hence $T_N$ needs seven. This last argument is specific to exact rank.

## 5. A fixed pivot over the original field

The preceding proof gives a short explanation of the obstruction. For verification over the original field, including fields of size two, we give a second argument with a fixed pivot.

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

The Lean proof checks both cases and the shear, then eliminates the last output. For the closure lower bounds it also avoids the intersection of open sets. The explicit projection sends $(a,b,c,d)$ to $(a,b+c,c+d)$ after a change of basis putting a singular corner in last-column form $(s,t)^{\mathsf T}$ with $s+t\ne0$ for rank one. The selected columns then give rank eleven, or at least nine for the zero corner.

## Verification and scope

The Lean statements `Corner.classify` and `Corner.weighted_exact` quantify over an arbitrary field. The file `WBase.lean` defines closure by polynomial vanishing after base change. The proof of the full-support obstruction uses the transpose of the augmented test. It eliminates 144 singleton coordinates, uses the linear measurements to kill one entry per four-coordinate block and eliminates the rest directly at the original weights. It therefore does not depend on the displayed normalization or a symbolic determinant expansion. Sections 4 and 5 address ordinary rank only. No classification is asserted for two singular blocks or for larger arrays.

For a direct audit, follow three chains of results. First compare the definition of the polynomial test in `WSecant.lean` with the rank calculation in `WSeven.lean`. The theorem `Corner.secant` applies before extension to any tensor in the indicated closure. Applying it over the algebraic closure gives the required geometric statement. Second, `WNormalize.lean` and `WLocate.lean` implement the block changes and permutations, so that trace is read only after the three invertible blocks have been removed. Finally `WThree.lean` and `WExact.lean` implement the corrected slices and elimination of a product. This separates the exact obstruction from the degeneration giving the border upper bound.

## References

* M. Bläser, M. Christandl and J. Zuiddam. [The border support rank of two-by-two matrix multiplication is seven](https://doi.org/10.4086/cjtcs.2018.005). *Chicago Journal of Theoretical Computer Science* (2018), Article 5. See Theorems 1 and 2.
* M. Doležálek and M. Michałek. [Nonlinear methods for tensors: determinantal equations for secant varieties beyond cactus](https://arxiv.org/abs/2602.12762). arXiv:2602.12762 (2026), Proposition 5.1.
* J. M. Landsberg and N. Ryder. [On the geometry of border rank algorithms for $n\times2$ by $2\times2$ matrix multiplication](https://arxiv.org/abs/1509.08323). arXiv:1509.08323 (2015), Section 6, for the Bini--Capovani--Lotti--Romani degeneration.
* V. Strassen. [Gaussian elimination is not optimal](https://doi.org/10.1007/BF02165411). *Numerische Mathematik* **13** (1969), 354--356.
