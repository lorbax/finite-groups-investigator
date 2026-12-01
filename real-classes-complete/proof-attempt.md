**The conjecture is false.** There is a group \(G=P\rtimes C_5\) of order \(10{,}240\) whose real class sizes are exactly \(\{1,5,16\}\). The automorphism of order \(5\) moves a central involution of \(P\) and fixes each of its four noncentral real conjugacy classes as a set.

## The counterexample

Let \(F=\mathbb F_4\) and \(E=\mathbb F_{16}\). Write \(\bar u=u^4\) for conjugation over \(F\), and \(\sqrt u=u^8\) for the unique square root in \(E\). Choose \(c\in F\setminus\mathbb F_2\) and an \(F\)-linear projection \(\pi:E\to F\) that is the identity on \(F\).

On \(P=\mathbb F_2\times E\times E\times F\), define multiplication by
\[
(a,u,z,t)(b,v,w,s)
=\bigl(a+b,\ u+v,\ z+w+av+c\sqrt{uv},\
                  t+s+\pi(u\bar v)\bigr).
\]
The correction terms in the last two coordinates are bilinear over \(\mathbb F_2\), which gives associativity. The zero tuple is the identity, and every square lies in the central elementary abelian subgroup formed by the last two coordinates. Thus \(P\) is a group of order \(2^{11}\).

Choose \(\lambda\in E^\times\) of order \(5\). Since \(\lambda\bar\lambda=1\) and \(\sqrt{\lambda^2uv}=\lambda\sqrt{uv}\), the map
\[
\alpha(a,u,z,t)=(a,\lambda u,\lambda z,t)
\]
is an automorphism of order \(5\). Set \(G=P\rtimes\langle\alpha\rangle\).

## Determining every real class

For \(x=(a,u,z,t)\) and \(y=(b,v,w,s)\), the group law gives
\[
\begin{aligned}
x^2   &=(0,0,(a+c)u,\ u\bar u),\\
[x,y] &=(0,0,av+bu,\ u\bar v+v\bar u).
\end{aligned}
\]
Both last coordinates already lie in \(F\), so \(\pi\) fixes them. With \([x,y]=x^{-1}x^y\), the element \(y\) inverts \(x\) exactly when \([x,y]=x^2\), because \(x^4=1\).

Suppose \(u\ne0\) and put \(r=v/u\). Equating the two displayed expressions forces
\[
a+c=ar+b,\qquad 1=r+\bar r.
\]
If \(a=0\), the first equation gives \(c=b\), impossible since \(b\in\mathbb F_2\). If \(a=1\), it gives \(r=1+c+b\in F\), so \(r+\bar r=0\). Thus **no element with \(u\ne0\) is real**. Conversely, every element with \(u=0\) has square \(1\).

The commutator formula gives \(Z(P)=\{(0,0,z,t)\}\). For \(a=1\) and \(u=0\), the commutators range over all \((0,0,v,0)\). Hence the noncentral real \(P\)-classes are precisely
\[
C_t=\{(1,0,z,t)\mid z\in E\},\qquad t\in F.
\]
Each has size \(16\), and \(\alpha\) preserves each \(C_t\). Meanwhile, \(\alpha\) sends the central involution \((0,0,1,0)\) to \((0,0,\lambda,0)\).

A real element of \(G\) has trivial image in \(G/P=C_5\). Moreover, if \(h\in G\) inverts it, then \(h^5\in P\) also inverts it. Thus the calculation in \(P\) accounts for every real element of \(G\).

| Real elements | \(G\)-class size | Number of \(G\)-classes |
|---|---:|---:|
| \((0,0,0,t)\) | 1 | 4 |
| \((0,0,z,t)\) with \(z\ne0\) | 5 | 12 |
| \((1,0,z,t)\) | 16 | 4 |

I independently checked this table in GAP 4.14.0 by representing the right translations of \(P\) and \(\alpha\) as permutations of the \(2{,}048\) tuples. GAP found \(88\) conjugacy classes in \(G\), of which exactly the \(20\) counted above contain the inverse of their representative. I also reproduced the catalogue counts through order \(384\) with SmallGrp 1.5.4: \(26{,}858\) groups, \(4{,}129\) with normal Sylow \(2\)-subgroup, and \(152\) with both pure sizes, all \(152\) having a mixed size. The indicated product in `SmallGroup(96,70)` had class size \(4\).

## Reductions and sources

The reductions hold. In particular, the \(W\)-divisibility condition can attain equality in a counterexample.

- For \(G=P\rtimes Q\), a \(G\)-class in \(P\) is the disjoint union of the \(P\)-classes in one \(Q\)-orbit. Tong-Viet’s Lemma 2.1(5) applies because \(P\) is normal of odd index, giving \(\operatorname{Real}(G)=\operatorname{Real}(P)\). Thus a counterexample is exactly an action that moves an element of \(V\), fixes every noncentral real \(P\)-class, and has at least one such class. [Tong-Viet, Lemma 2.1(5)](https://arxiv.org/pdf/1803.01717#page=3)
- For \(K=C_Q(V)\), the same lemma applies in \(PK\). Every real \(P\)-class is \(K\)-stable, so all real \(PK\)-class sizes are powers of \(2\). The Navarro–Sanus–Tiep theorem therefore gives a normal \(2\)-complement in \(PK\). This is its unique Sylow \(p\)-subgroup \(K\), hence \([P,K]\le P\cap K=1\). It follows that \(K=C_Q(P)\triangleleft G\). Quotienting by \(K\) preserves \(P\) and its conjugacy orbits, and the odd-index lemma accounts for every real element of the quotient. The faithful action of \(Q/K\) on \(V\) then permits restriction to any subgroup of order \(p\). The theorem used here was published in 2009 and is restated as Theorem (2.3) by Dolfi, Pacifici and Sanus in 2010. [Navarro–Sanus–Tiep, *Real characters and degrees*](https://link.springer.com/article/10.1007/s11856-009-0045-6), [Dolfi–Pacifici–Sanus, Theorem (2.3)](https://air.unimi.it/retrieve/dfa8b99d-c9c2-748b-e053-3a05fe0a3a96/2010PrimeRealClasses.pdf)
- For a noncentral real \(P\)-class \(C\), the fixed-representative argument is valid by orbit counting. One can also work directly with \(C\). Each \(Cz\), for \(z\in V\), is another noncentral real class, so \(Cz=(Cz)^q=Cz^q\). Hence \(W=[V,Q]\) stabilizes \(C\) by central multiplication. This action is free, and \(xw\in x^P\) implies \(w\in P'\). Thus \(|W|\mid |C|\) and \(W\le P'\). If \(|W|=2\), the odd-order group \(Q\) fixes every point of every two-element coset of \(W\) in \(V\), contradicting its action on \(V\). The size-\(2\) and cyclic-\(P'\) special cases follow. In the example, \(W=\{(0,0,z,0)\mid z\in E\}\) acts **regularly** on every \(C_t\).

The real class-size prime graph of this \(G\) consists of the two isolated vertices \(2\) and \(5\). It therefore also disproves the connectedness assertion proposed after Theorem 3.7 of Tong-Viet’s published 2018 paper. The example realizes case (1) of that theorem. Lemma 3.6 requires \(\operatorname{Real}(P)\subseteq Z(P)\), a hypothesis violated by every \(C_t\). Sotomayor recounts the assertion after Theorem 4.7 in his 2024 survey, published by Cambridge University Press. [Tong-Viet, journal record](https://link.springer.com/article/10.1007/s11856-018-1776-z), [discussion after Theorem 3.7](https://arxiv.org/pdf/1803.01717#page=10), [Sotomayor, p. 11](https://arxiv.org/pdf/2211.09842v8#page=11), [published chapter](https://doi.org/10.1017/9781009563208.009)

Bonazzi’s v2 Theorem 2.9 has exactly the relevant prime-index hypotheses, and this group falsifies its conclusion. The stated iteration error is genuine. From \(x^h=xn^{-1}n^g\) and \(h|_N=g|_N\), induction gives \(x^{h^k}=xn^{-1}n^{g^k}\). At \(k=p\) this returns \(x\) automatically. The author withdrew the preprint in December 2022. [Bonazzi, v2, pp. 4–5](https://arxiv.org/pdf/2108.06304v2#page=5), [withdrawal record](https://arxiv.org/abs/2108.06304)