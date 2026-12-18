# Rank and border rank of weighted two-by-two matrix multiplication over every field

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

**Abstract.** For four bilinear pairings arranged in a two-by-two grid, assume at least three coefficient matrices are invertible. We prove that the rank and trace of a normalized fourth matrix determine the ordinary tensor rank and the geometric border rank. Every full weighting of two-by-two matrix multiplication has both ranks seven, including in characteristics two and three. A nonzero nilpotent normalized corner has exact rank seven and border rank six. The proofs combine an augmented tangency matrix with a count of the products forced by equality in a commutator bound. The classification is formalized in Lean 4.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, code, Lean formalization and writing. A separate Codex session reviewed this version. See the [contribution and review record](https://github.com/joshnunley/weighted-matrix-multiplication-border-rank/blob/v0.2.0/AI_USE.md). Independent human verification and peer review remain open.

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

The nilpotent case separates exact and limiting costs. The last row is the classical missing-entry problem of Bini, Capovani, Lotti and Romani. Compare [Landsberg and Ryder, §6](https://arxiv.org/pdf/1509.08323#page=5) and [Bläser, Christandl and Zuiddam, §2](https://arxiv.org/pdf/1705.09652#page=5) for the diagonal perturbation and its attribution to de Groote. We make no claim concerning priority.

Throughout, exact rank is the minimum number of products of one linear form in each input family, with arbitrary linear output combinations. Geometric border rank is the minimum $r$ for which the tensor, after scalar extension to $\overline K$, belongs to the Zariski closure of tensors of rank at most $r$. This convention matters for finite fields. Invertible changes on any of the three spaces preserve both quantities. Applying a linear map to any one factor cannot increase either quantity.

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
The third factor indexes outputs in transposed order. Each output pairs two vectors through an invertible diagonal block. Bläser, Christandl and Zuiddam proved the support minimum seven for exact rank over every field and for border rank over the complex numbers. To handle every characteristic we retain selected rows in the tangency flattening of Doležálek and Michałek (Proposition 5.1).

Work more generally with $T\in A\otimes B\otimes C$ in positive dimensions $(a,b,c)$, and $0\le p\le a-2$. Let
$$
X=\Lambda^p A\otimes B^*\otimes C^*,\qquad W=\Lambda^{p+2} A\otimes B.
$$
Read $x\in X$ as a bilinear map with values in $\Lambda^p A$. Write any expansion $T=\sum_j a_j\otimes b_j\otimes c_j$. For $z=a_0\otimes b_0$ put
$$
H_T(z)x=\sum_j a_0\wedge a_j\wedge x(b_0,c_j)\otimes b_j\in W.
$$
Extend linearly to $A\otimes B$ and form the map quadratic in $T$
$$
F_T x=\sum_i H_T(a_i\otimes b_i)x\otimes c_i .
$$
Multilinearity makes both definitions independent of the expansion.

Choose **any** projection or linear measurement $\pi:W\to K^h$, $h\ge1$. Form a single matrix with target $(X^*)^h$,
$$
J_T=\left[\ I_h\otimes F_T^{\mathsf T}\ \middle|\ z\mapsto\operatorname{vec}(\pi H_T(z))\ \right].
$$
Vectorization stacks the $h$ rows, each of which is an element of $X^*$. If the geometric border rank of $T$ is at most $r\ge1$, then
$$
\boxed{\operatorname{rank}J_T\le h\binom{a-2}{p} r(r-1)+ab-r.}
$$

**Proof.** First take a shortest exact expansion of length $m\le r$. Then $z_i=a_i\otimes b_i$ are linearly independent. Any dependence would eliminate a term by changing the $c_i$. Let $L\subseteq X^*$ be the sum of the row spaces of the $H_T(z_i)$. Each ordered pair $i,j$ contributes rank at most $\binom{a-2}{p}$ by wedging with $a_i,a_j$, and $i=j$ gives zero. Thus $\dim L\le\binom{a-2}{p}m(m-1)$.

Thus $L^h$ contains the first block and the images of all $z_i$ under the second. A complement costs at most $ab-m$ more dimensions. The resulting bound increases with $m\ge1$ and zero is immediate. Larger minors vanish on the closure since the entries are polynomial.

### A hand calculation for every weighting

Here $a=b=c=4$, $p=1$ and $h=3$. The ceiling for six products is $3\cdot60+16-6=190$. We show that $J_T$ has all 192 rows independent. The calculation uses only nonvanishing of weights.

Index $A$ by a two-by-two square in row order. Write $\bar i=1-i$. A coordinate of $W$ specifies the missing square in a triple wedge and a $B$ label. For
$$
    (j,k)=(0,0),\ (1,0),\ (1,1)
$$
take as measurement $\pi_{jk}$ the sum over $q=0,1$ of the coordinates with missing square $(q,k)$ and label $(j,q)$. A vector in $\ker J_T^{\mathsf T}$ consists of three inputs $X^{jk}$ in $\ker F_T$ with
$$
              \sum_{jk}\pi_{jk} H_T(z)X^{jk}=0\quad\text{for all }z\in A\otimes B.
$$

**One copy.** Fix bits $p,q$ (from now on $p$ is a bit). Write $X_{hg}=X(e_{hp},e_{qg})\in A$. At labels $(j,q),(p,i)$ the equation $F_TX=0$ reads
$$
       \sum_{h,g}t_{ihp}t_{gjq}\ e_{ih}\wedge e_{gj}\wedge X_{hg}=0.
$$
Omitting $(i,j)$ forces $h=\bar j,g=\bar i$. Omitting $(i,\bar j)$ or $(\bar i,j)$ forces respectively $(h,g)=(j,\bar i)$ or $(\bar j,i)$. In each case the coefficient of $e_{\bar i\bar j}$ in that $X_{hg}$ vanishes. Varying $i,j$ leaves only
$$
                     X_{hg}=u_{gh}\,e_{\bar g\bar h}.
$$

If any one scalar vanishes then all four vanish. Indeed let $(A,B,C,D)$ list the weights at $p$ in row order, $(E,F,G,H)$ those at $q$ in **column** order. Omitting $(\bar i,\bar j)$ gives
$$
 \begin{pmatrix}
 BF&-AF&-BE&0\\ BH&-AH&0&AG\\ -DF&0&DE&-CE\\ 0&CH&DG&-CG
 \end{pmatrix}
 \begin{pmatrix}u_{11}\\u_{10}\\u_{01}\\u_{00}\end{pmatrix}=0 .
$$
Subtract multiples of rows three and four to cancel their last two entries, and likewise of rows one and two to cancel their first two. Thus $u_{11},u_{10}$ vanish together, as do $u_{01},u_{00}$. Rows one and three link the two pairs.

**All three copies.** Fix $p,q$ again. In the measurement equation test $z=e_{\bar q\,l}\otimes e_{hp}$. Only the summand with missing row $q$ can survive once $X_{hg}$ has the form above. For $(j,k)=(0,0),(1,1)$ the wedge forces
$$
       (h,l)=(j,\bar j),\qquad g=\bar q .
$$
For $(j,k)=(1,0)$ it allows $(h,l)=(1,1)$ with $g=q$, or $(h,l)=(0,0)$. This follows by filling the three squares other than $(q,k)$ with $(\bar q,l),(g,j),(\bar g,\bar h)$. Thus $(h,l)=(0,1),(1,1),(1,0)$ each isolates one scalar of a different copy, multiplied by a signed nonzero weight. All three blocks vanish. This proves rank 192, ruling out six even on the closure.

## 3. Passing to arbitrary corners

For invertible $X$, triangularize over the algebraic closure. Conjugation by a diagonal one-parameter group tending to zero on the upper-right entry leaves a diagonal corner with both diagonal entries nonzero. This limit is a fully weighted multiplication table. The augmented tangency test in Section 2 excludes border rank six, including in characteristic three. Closedness proves the lower bound for $T_X$.

For the other cases project the four coordinates of the first input to a three-space $U$ and use the degree-one Koszul map from the output dual tensored with $U$ to $\Lambda^2 U$ tensored with the second input forms. For a decomposable term $a\otimes b\otimes c$ this map takes $\phi\otimes x$ to $\phi(c)(a\wedge x)\otimes b$. Each product costs at most two in matrix rank, and the same bound per term holds on the closure by minors. For a nonzero singular corner choose a basis giving last column $(s,t)^{\mathsf T}=(1,0)^{\mathsf T}$ or $(0,\operatorname{tr}X)^{\mathsf T}$, first column zero, so $s+t\ne0$. For the zero corner put $s=t=0$.

Send $a,b,c,d$ to $e_0,e_1,e_1+e_2,e_2$. The two output columns contribute disjoint blocks. For the first, the kernel equations are
$$
    e_0\wedge x+(e_1+e_2)\wedge y=0,\qquad
    e_1\wedge x+e_2\wedge y=0.
$$
Their coordinates give $x_1=x_2=y_0$, $y_2=y_1$, $x_0=y_0=0$ and $x_2=y_1$, hence rank six. For the other column we get
$$
     e_0\wedge x=0,\qquad e_1\wedge x+w\wedge y=0,\qquad w=s e_1+(s+t)e_2.
$$
When $s+t\ne0$, wedging with $w$ forces $x=0$ since $x$ is parallel to $e_0$. Then $y$ is parallel to $w$, giving rank five. When $w=0$ the rank is three. The totals eleven and nine imply border ranks at least six and five respectively.

In the normal form $N=E_{01}$, the trace-zero rank-one corner is a limit of rank-one corners $N+t E_{00}$ of nonzero trace, hence has border rank at most six. For zero corner a form of the [BCLR degeneration](https://arxiv.org/pdf/1509.08323#page=5) suffices. Label the three outputs $\gamma,\beta,\alpha$ in that order. The sum
$$
\begin{aligned}
 &\alpha(e+g)(a+td)-(\alpha-t\gamma)e(a+t(d-c))\\
 &\quad+\beta(g+tf)(a+b)+(\beta-t\gamma)(-g+t(h-f))b-(\beta+\alpha)ga
\end{aligned}
$$
has constant term zero and linear coefficient $\gamma(ae+bg)+\beta(af+bh)+\alpha(ce+dg)$. Divide by $t$ and specialize at zero. This argument uses polynomial identities over the integers and survives in characteristic two.

## 4. When the commutator bound is tight

For ordinary rank the missing question is why the corner $N=E_{01}$ costs one more product than its limit cost. The following argument works over the original field. It counts the terms needed for two different jobs.

**Lemma.** Suppose $I,U,V$ on $K^n$ are linear combinations of the same $r$ rank-one matrices, and put $L=\ker(I-V)$, $\ell=\dim L$. Assume
$$
       \ker(UV-VU)\subseteq L,\qquad 2r+\ell\le 3n.
$$
Then $U$ preserves $L$. If $U$ acts nilpotently there and $\operatorname{im}U+\operatorname{im}(I-V)=K^n$, then $r\ge n+\ell$.

**Proof.** Write the matrices as columns times rows $p_i q_i$ with weights $(f_i,d_i,e_i)$ in the three slices. Discard unused terms. For three unknown vectors $s,t,w$ impose
$$
        (q_i s,q_i t,q_i w)\in K(f_i,d_i,e_i)\quad\text{for each }i .
$$
These are just two linear conditions per product, even when $f_i=0$. Multiply the three cross-relations by $p_i$ and sum. This gives
$$
                  t=Us,\qquad w=Vs,\qquad Uw=Vt .
$$
Projection to $s$ is therefore injective into $\ker(UV-VU)$. The solution space has dimension at least $3n-2r\ge\ell$. It fills $L$. Thus $VUs=UVs=Us$ there, and the cross-relations hold **term by term** for every $s\in L$.

At least $\ell$ rows $q_i$ are nonzero on $L$, since the first slice is the identity. Each of them has $e_i=f_i$ and $d_i=0$. Indeed $d_i q_i s=f_i q_i Us$ on $L$, so a nonzero $d_i$ would force $q_i$ to vanish there by iteration. These terms contribute nothing to $U$ or $I-V$. The remaining columns must span $K^n$, proving the lemma.

**Application.** Add arbitrary multiples $x,y,z$ of $ch$ to the first three outputs. In row and column groups $(a,b),(c,d)$ and $(e,g),(f,h)$ the slices are
$$
 A=\begin{pmatrix}I&0\\0&xN\end{pmatrix},\quad
 B=\begin{pmatrix}0&I\\0&yN\end{pmatrix},\quad
 C=\begin{pmatrix}0&0\\I&zN\end{pmatrix}.
$$
Multiply $B+C,A,B$ on the left by $\left(\begin{smallmatrix}I&0\\-yN&I\end{smallmatrix}\right)$ and on the right by $\left(\begin{smallmatrix}-zN&I\\ I&0\end{smallmatrix}\right)$. Since $N^2=0$ this gives $I,U,V$ with
$$
 U=\begin{pmatrix}-zN&I\\xN&-yN\end{pmatrix},\qquad
 V=\begin{pmatrix}I&0\\0&0\end{pmatrix},\qquad
 UV-VU=\begin{pmatrix}0&-I\\xN&0\end{pmatrix}.
$$
Five terms would put us exactly at $2\cdot5+2=3\cdot4$. The kernel lies in the top plane $L$, so $U$ must preserve it and act there by $-zN$. The upper-right identity and the bottom projection give the required joint image. The lemma demands **six** terms.

Taking $x=y=z=0$ proves the lower bound six for the first three outputs alone. For $T_N$ any six-product formula uses some term in the last output $ch$. Subtract multiples of that output from the other three to eliminate this term, then drop the last output. The remaining five terms contradict the result for arbitrary corrections. This elimination concerns exact rank only.

## Verification and scope

The Lean theorems `Corner.classify` and `Corner.weighted_exact` quantify over arbitrary fields. The original-field argument of Section 4 is implemented by `Corner.saturated` and `Corner.saturation_cost` for general matrix sizes, then applied to the corrected slices in `WThree.lean`. Its six local modules can be checked separately.

For Section 2 the formal proof uses $J_T^{\mathsf T}$ with exactly the three measurements above. `Corner.secant` proves the ceiling and `Corner.rank192` verifies the pivots directly in the eight weights. The exterior-power construction in arbitrary dimensions is given on paper. Lean verifies the common-space dimension lemma and the specific polynomial obstruction used here.

**Larger blocks.** In Section 4 take $V=\operatorname{diag}(I_d,0)$ and $U=\left(\begin{smallmatrix}A&I_d\\X&B\end{smallmatrix}\right)$ for any $d>0$ with $A$ nilpotent. For $2r\le 5d$, the lemma first forces $X=0$ and then $r\ge 3d$, impossible. Thus the three slices cost at least $\lfloor5d/2\rfloor+1$. This deduction from the formal lemma is on paper. Only the required four-dimensional case is instantiated in Lean.

The proof guide explains the pivot choices and the second formal route to the corrected-slice obstruction.

The classification requires three invertible blocks. It makes no assertion about two singular blocks, larger arrays or the asymptotic matrix multiplication exponent.

## References

* M. Bläser, M. Christandl and J. Zuiddam. [The border support rank of two-by-two matrix multiplication is seven](https://doi.org/10.4086/cjtcs.2018.005). *Chicago Journal of Theoretical Computer Science* (2018), Article 5. See Theorems 1 and 2.
* M. Doležálek and M. Michałek. [Nonlinear methods for tensors: determinantal equations for secant varieties beyond cactus](https://arxiv.org/abs/2602.12762). arXiv:2602.12762 (2026), Proposition 5.1.
* J. M. Landsberg and N. Ryder. [On the geometry of border rank algorithms for $n\times2$ by $2\times2$ matrix multiplication](https://arxiv.org/abs/1509.08323). arXiv:1509.08323 (2015), Section 6, for the Bini--Capovani--Lotti--Romani degeneration.
* V. Strassen. [Gaussian elimination is not optimal](https://doi.org/10.1007/BF02165411). *Numerische Mathematik* **13** (1969), 354--356.
