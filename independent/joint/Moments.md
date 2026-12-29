# Which additional moments would suffice?

A written follow-up on the binary transfer. No new Lean claim.

Let the large-label score be the logarithm of the product of distinct forbidden primes divided by $\log X$, as in Joint.pdf. Write $V=\min(1,U)$ and $Y=1_{V>0}$. The identity $Y=1-F_X$ is exact for positive inputs. Positive values of $V$ lie in $(1/2,1]$ even if the original window exceeds $X$.

## A sufficient diagonal sequence

Set $P_k(v)=1-(1-v)^k$. Then $|Y-P_k(V)|\le2^{-k}$. Let the total oriented row volume coefficient be $H_P=2\sum_{q>r\in P}1/q$. For either the full rows or any subset of lags, keeping the original center $\beta_X$, the absolute difference of the doubled signed sums made with $Y-\beta_X$ and $P_k(V)-\beta_X$ is at most
$$
 2^{1-k} H_P\,B X .
$$
This follows by telescoping the product of two factors bounded by one and using the original limits $t\le N/q$. No substitution of limits or change of centering is needed. To pay at most $\varepsilon M^2X$, it suffices to choose $k$ with $2^{k-1}\ge B H_P/(\varepsilon M^2)$. Thus it suffices to prove the signed upper estimate for this one chosen polynomial per finite pool. A bound only at one fixed degree cannot be justified by this approximation while the pool grows. If bounds are available for every fixed pair and every degree, take the degree after choosing the pool, before sending $X$ to infinity. The existing centered readout addresses only the first degree after its own centering.

## Why finitely many unquantified moment identities are insufficient

On the probability space from section 5 of Joint.pdf, let $f=1_{u>0}$. For a fixed $k$ take $g=f-\Pi f$, where $\Pi$ is the orthogonal projection in $L^2(\mu)$ onto polynomials through degree $k$, including constants. The projection exists by finite-dimensional linear algebra. The residual is bounded, is orthogonal to every polynomial in this space and has positive norm: a polynomial equal to one almost everywhere on $(1/2,1]$ is identically one and cannot equal zero at the atom. In particular $\int fg\,d\mu=\|g\|_2^2>0$.

For $0<\theta<1/\|g\|_\infty^2$, the probability measure with density $1+\theta g(u)g(v)$ relative to the product measure has unchanged marginals. It gives independent mixed moments whenever either exponent is at most $k$, but the joint failure probability increases by $\theta\|g\|_2^4$. The argument concerns the logical power of moment identities alone. This artificial coupling does not enforce all prime divisibility relations. Its excess need not be uniform in $k$.
