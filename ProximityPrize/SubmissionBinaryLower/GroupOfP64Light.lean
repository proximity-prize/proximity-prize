import ProximityPrize.SubmissionBinaryLower.P64Charging
import ArkLib.Data.Polynomial.ResultantDegree
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoN
open Polynomial BCHKSSubstitutionVanish usk
section Helpers
variable {F:Type} [Field F]
noncomputable def urG (Q:Polynomial (Polynomial (Polynomial F)))(a:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.evalRingHom (Polynomial.C a)) Q
noncomputable def bnf (H:Polynomial (Polynomial F))(y z:F):F:=
 Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom z) H)
lemma lLT(A:Polynomial (Polynomial F))(x z:F):
  Polynomial.eval x (Polynomial.map (Polynomial.evalRingHom z) A)=
   Polynomial.eval z (Polynomial.eval (Polynomial.C x) A):=by
 induction A using Polynomial.induction_on' with
 | add A B hA hB=>simp[hA,hB]
 | monomial n a=>simp[Polynomial.map_monomial,Polynomial.eval_monomial]
lemma dh2(Q:Polynomial (Polynomial (Polynomial F)))
  (P:Polynomial F)(a z:F):
  Polynomial.eval a (triEval Q z P)=
   bnf (urG Q a) (Polynomial.eval a P) z:=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    Polynomial.eval a (triEval (Q+R) z P)=
      Polynomial.eval a (triEval Q z P) +
       Polynomial.eval a (triEval R z P):=by simp[triEval,aqI]
    _=bnf (urG Q a) (Polynomial.eval a P) z +
       bnf (urG R a) (Polynomial.eval a P) z:=by rw[hQ,hR]
    _=bnf (urG (Q+R) a) (Polynomial.eval a P) z:=by
       simp[urG,bnf]
 | monomial n A=>
   simp[triEval,aqI,urG,bnf,Polynomial.map_monomial,
    Polynomial.eval_monomial,lLT]
lemma di6(c:Polynomial (Polynomial F))(x:F)(D:ℕ)
  (h: ∀ a,(c.coeff a).natDegree<=D):(c.eval (Polynomial.C x)).natDegree<=D:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a _
 rw[<- Polynomial.C_pow]
 exact(Polynomial.natDegree_mul_le).trans (by simpa using h a)
lemma lNk[Fintype F](p:Polynomial (RatFunc F))(c:p≠0)
  (b:p.natDegree<Fintype.card F):
  ∃ x₀:F,Polynomial.eval (algebraMap F (RatFunc F) x₀) p≠0:=by
 by_contra a
 push Not at a
 exact c (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
  p (FaithfulSMul.algebraMap_injective F (RatFunc F)) a b)
lemma u7K{P H:F[X]}{m n:ℕ}{y:F}
  (d:P.natDegree<=m)(c:H.natDegree<=n)
  (h:0 < m+n)(k:P.eval y=0)(j:H.eval y=0):
  Polynomial.resultant P H m n=0:=by
 by_cases f:P≠0\/H≠0
 ·have g:Polynomial.resultant P H=0:=by
   rw[Polynomial.resultant_eq_zero_iff]
   refine⟨f, ?_⟩
   rintro⟨a,b,hab⟩
   have e:=congrArg (fun q:F[X]=>q.eval y) hab
   simp[Polynomial.eval_add,Polynomial.eval_mul,k,j] at e
  have l:P.natDegree+(m-P.natDegree)=m:=Nat.add_sub_of_le d
  have o:H.natDegree+(n-H.natDegree)=n:=Nat.add_sub_of_le c
  rw[<- l,<- o,Polynomial.resultant_add_left_deg]
  ·rw[Polynomial.resultant_add_right_deg]
   ·simp[g]
   ·exact le_rfl
  ·exact le_rfl
 ·push Not at f
  rcases f with ⟨rfl,rfl⟩
  rcases m with _ | m<;>rcases n with _ | n<;>simp_all
end Helpers
section LemmaR
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
lemma ed5(R G:Polynomial (Polynomial (Polynomial F)))
  (u:Irreducible R)(wc:0<R.natDegree)(E: ¬ R∣G)
  (f e p:ℕ)
  (wa: ∀ j a,((R.coeff j).coeff a).natDegree<=f)
  (i: ∀ j a,((G.coeff j).coeff a).natDegree<=e)
  (W: ∀ j,(R.coeff j).natDegree<=p)(V: ∀ j,(G.coeff j).natDegree<=p)
  (hF:(G.natDegree+R.natDegree)*p<Fintype.card F)
  (S:Finset F)(P:F->Polynomial F)
  (w: ∀ z∈S,triEval R z (P z)=0/\triEval G z (P z)=0):
  S.card<=G.natDegree*f+R.natDegree*e:=by
 classical
 let m:=R.natDegree
 let n:=G.natDegree
 have o:R.IsPrimitive:=u.isPrimitive (by omega)
 let A:=Polynomial (Polynomial F)
 let K:=FractionRing A
 have t:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let s:K[X]:=R.map (algebraMap A K)
 let B:K[X]:=G.map (algebraMap A K)
 have D:Irreducible s:=o.irreducible_iff_irreducible_map_fraction_map.mp u
 have H: ¬ s∣B:=fun h=>E (o.dvd_of_fraction_map_dvd_fraction_map h)
 have Q:IsCoprime s B:=by
  by_contra T
  exact H ((D.dvd_iff_not_isCoprime).2 T)
 have J:s.resultant B≠0:=Polynomial.resultant_ne_zero s B Q
 have r:s.natDegree=m:=Polynomial.natDegree_map_eq_of_injective t R
 have q:B.natDegree=n:=Polynomial.natDegree_map_eq_of_injective t G
 have M:Polynomial.resultant R G m n≠0:=by
  intro x
  apply J
  have v:=Polynomial.resultant_map_map R G m n (algebraMap A K)
  rw[x,map_zero] at v
  change s.resultant B s.natDegree B.natDegree=0
  rw[r,q]
  exact v
 have k:(Polynomial.resultant R G m n).natDegree<=n*p+m*p:=
  Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R G m n p p W V
 let g:Polynomial F →+* RatFunc F:=algebraMap _ _
 have hg:Function.Injective g:=IsFractionRing.injective _ _
 have U:(Polynomial.resultant R G m n).map g≠0:=(Polynomial.map_ne_zero_iff hg).mpr M
 have I:((Polynomial.resultant R G m n).map g).natDegree<Fintype.card F:=by
  rw[Polynomial.natDegree_map_eq_of_injective hg]
  calc
   _<=n*p+m*p:=k
   _=(n+m)*p:=by ring
   _<_:=hF
 obtain⟨x₁,hx₁⟩:=lNk _ U I
 let b:Polynomial F:=(Polynomial.resultant R G m n).eval (Polynomial.C x₁)
 have l:b≠0:=by
  intro x
  apply hx₁
  rw[<- Polynomial.eval₂_eq_eval_map]
  have wb:g (Polynomial.C x₁)=algebraMap F (RatFunc F) x₁:=by simp[g]
  rw[<- wb,Polynomial.eval₂_hom]
  change g b=0
  rw[x,map_zero]
 have c:b=Polynomial.resultant (urG R x₁) (urG G x₁) m n:=by
  simp only[b,urG]
  rw[<- Polynomial.coe_evalRingHom,<- Polynomial.resultant_map_map]
 have O: ∀ j,((urG R x₁).coeff j).natDegree<=f:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact di6 _ x₁ f (wa j)
 have N: ∀ j,((urG G x₁).coeff j).natDegree<=e:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact di6 _ x₁ e (i j)
 have d:b.natDegree<=n*f+m*e:=by
  rw[c]
  exact Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ m n f e O N
 have L: ∀ z∈S,b.eval z=0:=by
  intro z x
  rw[c,<- Polynomial.coe_evalRingHom,<- Polynomial.resultant_map_map]
  apply u7K (y:=(P z).eval x₁)
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·omega
  ·have h:=dh2 R (P z) x₁ z
   rw[(w z x).1] at h
   simpa [bnf] using h.symm
  ·have h:=dh2 G (P z) x₁ z
   rw[(w z x).2] at h
   simpa [bnf] using h.symm
 calc
  S.card<=b.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z x
    rw[Multiset.mem_toFinset,Polynomial.mem_roots l]
    exact L z x
  _<=b.roots.card:=Multiset.toFinset_card_le _
  _<=b.natDegree:=Polynomial.card_roots' _
  _<=n*f+m*e:=d
end LemmaR
section Pairs
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
omit [Fintype F] in
lemma mGX(Q R:Tri)(e:R∈factors Q)
  (h0:R.natDegree=0)(z:F)(P:F[X])(d:triEval R z P=0):
  aqI Q z=0:=by
 have b:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have a:aqI R z=0:=by
  have:triEval R z P=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[b]
   simp[triEval,aqI]
  rw[this] at d
  rw[b]
  simp[aqI,d]
 obtain⟨c,hc⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp e)
 rw[hc,<- eh5,map_mul,eh5,a,zero_mul]
omit [Fintype F] in
lemma l63(Q R G:Tri)(j:R∈factors Q)(g:G∈factors Q)(f:R≠G):
  ¬ R∣G:=by
 intro a
 have c:=Multiset.mem_toFinset.mp j
 have b:=Multiset.mem_toFinset.mp g
 have e:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R c).irreducible
 have d:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) G b).irreducible
 have h:=normalize_eq_normalize a (e.dvd_symm d a)
 rw[UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) R c,
  UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) G b] at h
 exact f h
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma eek(R:Tri)(j a:ℕ):
  ((R.coeff j).coeff a).natDegree<=Fe.YZ.uiM R 1:=by
 by_cases b:R.coeff j=0
 ·simp[b]
 ·have c:=Fe.YZ.ukg R 1 j b
  have d:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (R.coeff j) a
  omega
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma u32(R:Tri)(k j:ℕ):
  (R.coeff j).natDegree<=Fe.Gl.tG R k:=by
 by_cases a:R.coeff j=0
 ·simp[a]
 ·have:=Fe.Gl.ukg R k j a
  omega
noncomputable def cdP (Q:Tri)(S:Finset F)(P:F->F[X])(e:Tri×Tri):Finset F:=
 (a5y Q S P).filter fun z=>triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0
lemma lkw(Q:Tri)(w:Q≠0)(k:ℕ)
  (E:2*Q.natDegree*Fe.Gl.tG Q k<Fintype.card F)
  (S:Finset F)(P:F->F[X]):
  (a5y Q S P).card<=Q.natDegree*Fe.YZ.uiM Q 1:=by
 classical
 set s:=factors Q
 set b:Tri->ℕ:=fun R=>R.natDegree
 set c:Tri->ℕ:=fun R=>Fe.YZ.uiM R 1
 set x:=Fe.Gl.tG Q k
 have g: ∀ R∈s,b R<=Q.natDegree:=fun R n=>
  (Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) n).trans (fwh Q w)
 have l: ∀ R∈s,Fe.Gl.tG R k<=x:=fun R n=>
  (Finset.single_le_sum (f:=fun R=>Fe.Gl.tG R k)
   (fun _ _=>Nat.zero_le _) n).trans (mKr Q w k)
 have p: ∀ e∈s.offDiag,(cdP Q S P e).card<=b e.2*c e.1+b e.1*c e.2:=by
  rintro⟨R,G⟩ a
  rw[Finset.mem_offDiag] at a
  obtain⟨hRs,hGs,hne⟩:=a
  by_cases B:R.natDegree=0
  ·have:cdP Q S P (R,G)= ∅ :=by
    apply Finset.eq_empty_of_forall_notMem
    intro z m
    simp only[cdP,a5y,Finset.mem_filter] at m
    exact m.1.2.1 (mGX Q R hRs B z (P z) m.2.1)
   simp[this]
  have r:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp hRs)).irreducible
  apply ed5 R G r (by omega) (l63 Q R G hRs hGs hne) _ _ x
   (eek R) (eek G)
   (fun j=>(u32 R k j).trans (l R hRs))
   (fun j=>(u32 G k j).trans (l G hGs))
  ·have C:=g R hRs
   have D:=g G hGs
   calc
    (G.natDegree+R.natDegree)*x<=(2*Q.natDegree)*x:=
      Nat.mul_le_mul_right _ (by simp only[b] at C D;omega)
    _<_:=E
  ·intro z m
   simp only[cdP,Finset.mem_filter] at m
   exact m.2
 have q:2*(a5y Q S P).card <= ∑ e∈s.offDiag,(cdP Q S P e).card:=by
  have d: ∀ e∈s.offDiag,(cdP Q S P e).card=
    ∑ z∈a5y Q S P,
     if triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0 then 1 else 0:=by
   intro e _
   rw[cdP,Finset.card_filter]
  rw[Finset.sum_congr rfl d,Finset.sum_comm,
   show 2*(a5y Q S P).card= ∑ z∈a5y Q S P,2 by simp[mul_comm]]
  apply Finset.sum_le_sum
  intro z m
  rw[<- Finset.card_filter]
  have v:=m
  simp only[a5y,Finset.mem_filter] at v
  obtain⟨_,_,R,hRs,G,hGs,hne,hR0,hG0⟩:=v
  have t:({(R,G),(G,R)}:Finset (Tri×Tri)) ⊆
    s.offDiag.filter fun e=>triEval e.1 z (P z)=0/\triEval e.2 z (P z)=0:=by
   intro e a
   simp only[Finset.mem_insert,Finset.mem_singleton] at a
   rcases a with rfl | rfl
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact⟨⟨hRs,hGs,hne⟩,hR0,hG0⟩
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact⟨⟨hGs,hRs,Ne.symm hne⟩,hG0,hR0⟩
  have o:({(R,G),(G,R)}:Finset (Tri×Tri)).card=2:=by
   rw[Finset.card_pair]
   intro h
   exact hne (Prod.ext_iff.mp h).1
  rw[<- o]
  exact Finset.card_le_card t
 have u: ∑ e∈s.offDiag,(b e.2*c e.1+b e.1*c e.2)=
   2 * ∑ e∈s.offDiag,b e.2*c e.1:=by
  rw[Finset.sum_add_distrib,two_mul]
  congr 1
  apply Finset.sum_nbij' Prod.swap Prod.swap
  ·intro e a
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at a ⊢
   exact⟨a.2.1,a.1,fun h=>a.2.2 h.symm⟩
  ·intro e a
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at a ⊢
   exact⟨a.2.1,a.1,fun h=>a.2.2 h.symm⟩
  ·intro e _;rfl
  ·intro e _;rfl
  ·intro e _;rfl
 have A: ∑ e∈s.offDiag,b e.2*c e.1<=(∑ R∈s,b R) * ∑ R∈s,c R:=by
  calc
   ∑ e∈s.offDiag,b e.2*c e.1 <= ∑ e∈s×ˢ s,b e.2*c e.1:=
     Finset.sum_le_sum_of_subset_of_nonneg (fun e a=>by
      rw[Finset.mem_offDiag] at a
      exact Finset.mem_product.mpr ⟨a.1,a.2.1⟩) (by simp)
   _=(∑ R∈s,b R) * ∑ R∈s,c R:=by
     rw[Finset.sum_product]
     simp only[<- Finset.sum_mul,<- Finset.mul_sum]
 have H:=Finset.sum_le_sum p
 have y:(∑ R∈s,b R) * ∑ R∈s,c R<=Q.natDegree*Fe.YZ.uiM Q 1:=
  Nat.mul_le_mul (fwh Q w) (fRl Q w 1)
 rw[u] at H
 omega
end Pairs
end uoN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unf
open Polynomial BCHKSSubstitutionVanish Fa uoN
section Line
variable {F:Type} [Field F]
noncomputable def bsN (G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  F[X]:=
 (urG G x).eval y
lemma lMN(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X])(z:F):
  (bsN G x y).eval z=bnf (urG G x) (y.eval z) z:=by
 unfold bsN bnf
 rw[eval_map,<- coe_evalRingHom,<- Polynomial.eval₂_hom]
lemma l0q(G:Polynomial (Polynomial (Polynomial F)))(x z:F)(y P:F[X])
  (h0:triEval G z P=0)(a:P.eval x=y.eval z):(bsN G x y).eval z=0:=by
 rw[lMN,<- a,<- dh2,h0,eval_zero]
lemma hyY(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  bsN G x y=((ad8 G x y).coeff 0).coeff 0:=by
 rw[dii,coeff_zero_eq_eval_zero,eval_comp]
 simp[bsN,GU,urG]
lemma l0p{G:Polynomial (Polynomial (Polynomial F))}(c:G≠0)(x:F)
  (y:F[X]):bsN G x y=0↔0<Da G x y:=by
 rw[hyY,<- Nat.one_le_iff_ne_zero.trans (Nat.pos_iff_ne_zero.symm),
  <- aOZ c]
 constructor
 ·intro h a b e
  have d:a=0:=by omega
  have f:b=0:=by omega
  subst d f
  exact h
 ·intro h
  exact h 0 0 (by omega)
end Line
section Counts
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def lam (ω:ι ↪ F)(y:ι->F[X])(R:Polynomial (Polynomial (Polynomial F))):
  Finset ι:=
 Finset.univ.filter fun i=>0<Da R (ω i) (y i)
lemma mJo(ω:ι ↪ F)(y:ι->F[X])
  (R:Polynomial (Polynomial (Polynomial F)))(j:R≠0)(d:ℕ)
  (c: ∀ i,(bsN R (ω i) (y i)).natDegree<=d)(b:Finset F)(P:F->F[X])
  (Az:F->Finset ι)(h0: ∀ z∈b,triEval R z (P z)=0)
  (a: ∀ z∈b,∀ i∈Az z,(P z).eval (ω i)=(y i).eval z):
  ∑ z∈b,(Az z \ lam ω y R).card <=
   (Finset.univ \ lam ω y R).card*d:=by
 classical
 have f: ∑ z∈b,(Az z \ lam ω y R).card=
   ∑ i∈Finset.univ \ lam ω y R,(b.filter fun z=>i∈Az z).card:=by
  have g: ∀ z,(Az z \ lam ω y R).card=
    ∑ i∈Finset.univ \ lam ω y R,if i∈Az z then 1 else 0:=by
   intro z
   rw[<- Finset.card_filter]
   congr 1
   ext i
   simp[and_comm]
  have h: ∀ i,(b.filter fun z=>i∈Az z).card=
    ∑ z∈b,if i∈Az z then 1 else 0:=fun i=>Finset.card_filter _ _
  simp only[g,h]
  exact Finset.sum_comm
 rw[f,<- smul_eq_mul]
 apply Finset.sum_le_card_nsmul
 intro i l
 have k:bsN R (ω i) (y i)≠0:=by
  rw[Ne,l0p j]
  simpa [lam] using l
 calc
  (b.filter fun z=>i∈Az z).card<=(bsN R (ω i) (y i)).roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z e
    rw[Finset.mem_filter] at e
    rw[Multiset.mem_toFinset,mem_roots k,IsRoot.def]
    exact l0q R (ω i) z (y i) (P z) (h0 z e.1) (a z e.1 i e.2)
  _<=(bsN R (ω i) (y i)).roots.card:=Multiset.toFinset_card_le _
  _<=(bsN R (ω i) (y i)).natDegree:=card_roots' _
  _<=_:=c i
end Counts
section FullLine
variable {F:Type} [Field F] [DecidableEq F]
lemma lMJ{R:Polynomial (Polynomial (Polynomial F))}(f:Irreducible R)
  (l:1<=R.natDegree)(x:F)(y:F[X])(g:Da R x y=R.natDegree):
  ∃ c:F[X],c≠0/\c.natDegree<=Fe.YZ.uiM R 1 /\
   GU R x=C c*((Polynomial.X:Polynomial (Polynomial F))-C y)^R.natDegree:=by
 have o:R≠0:=f.ne_zero
 have s:GU R x≠0:=fpU f l x
 set h:=R.natDegree
 set e:=(GU R x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)
 have k:=(aOZ o x y h).mpr g.ge
 have m:e.natDegree<=h:=by
  simp only[e,natDegree_comp,natDegree_X_add_C,mul_one]
  exact natDegree_map_le
 have n:e=C (e.coeff h)*(Polynomial.X:Polynomial (Polynomial F))^h:=by
  refine Polynomial.ext_iff.2 fun b=> ?_
  rw[coeff_C_mul_X_pow]
  split_ifs with p
  ·rw[p]
  ·rcases Nat.lt_or_gt_of_ne p with w | v
   ·have:=k 0 b (by omega)
    rwa [dii] at this
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have d:GU R x=C (e.coeff h)*((Polynomial.X:Polynomial (Polynomial F))-C y)^h:=by
  have j:GU R x=e.comp ((Polynomial.X:Polynomial (Polynomial F))-C y):=by
   simp only[e,comp_assoc]
   simp
  rw[j,n]
  simp[mul_comp]
 refine⟨e.coeff h, ?_, ?_,d⟩
 ·intro r
  apply s
  rw[d,r]
  simp
 ·have t:e.coeff h=(GU R x).coeff h:=by
   rw[d,coeff_C_mul]
   have:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).coeff h=1:=by
    have z:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).Monic:=(monic_X_sub_C y).pow h
    have u:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).natDegree=h:=by
     rw[natDegree_pow,natDegree_X_sub_C,mul_one]
    have:=z.coeff_natDegree
    rwa [u] at this
   rw[this,mul_one]
  rw[t]
  simp only[GU,coeff_map,coe_evalRingHom]
  calc
   ((R.coeff h).eval (C x)).natDegree<=Polynomial.Bivariate.degreeX (R.coeff h):=
     di6 _ x _
      (fun a=>Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a)
   _<=Fe.YZ.uiM R 1:=by
     by_cases q:R.coeff h=0
     ·simp[q,Polynomial.Bivariate.degreeX]
     ·have:=Fe.YZ.ukg R 1 h q
      omega
lemma lkB{ι:Type} [DecidableEq ι](ω:ι ↪ F)(y:ι->F[X])
  {R:Polynomial (Polynomial (Polynomial F))}(b:Irreducible R)(d:1<=R.natDegree)
  (i:ι)(a:Da R (ω i) (y i)=R.natDegree)(e:Finset F)(P:F->F[X])
  (Az:F->Finset ι)(h0: ∀ z∈e,triEval R z (P z)=0)
  (h: ∀ z∈e,(P z).eval (ω i)=(y i).eval z->i∈Az z):
  (e.filter fun z=>i ∉ Az z).card<=Fe.YZ.uiM R 1:=by
 classical
 obtain⟨c,hc0,hcdeg,hEeq⟩:=lMJ b d (ω i) (y i) a
 calc
  (e.filter fun z=>i ∉ Az z).card<=c.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z g
    rw[Finset.mem_filter] at g
    rw[Multiset.mem_toFinset,mem_roots hc0,IsRoot.def]
    by_contra j
    apply g.2
    apply h z g.1
    have f:=dh2 R (P z) (ω i) z
    rw[h0 z g.1,eval_zero] at f
    have k:urG R (ω i)=GU R (ω i):=rfl
    rw[k,hEeq] at f
    simp only[bnf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
     map_C,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_sub,eval_X] at f
    have:=(mul_eq_zero.mp f.symm).resolve_left j
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp this)
  _<=c.roots.card:=Multiset.toFinset_card_le _
  _<=c.natDegree:=card_roots' _
  _<=_:=hcdeg
end FullLine
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def aHn (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem coeff_dXPoly (f:Polynomial (Polynomial A))(j:ℕ):
  (aHn f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[aHn,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases c:j∈f.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro b _ a
   simp[a]
  ·intro h
   exact absurd c h
 ·rw[Finset.sum_eq_zero]
  ·rw[Polynomial.notMem_support_iff.mp c,Polynomial.derivative_zero]
  ·intro b a
   have:b≠j:=fun h=>c (h ▸ a)
   simp[this]
lemma hBJ(f:Polynomial (Polynomial A)):
  (aHn f).natDegree<=f.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro j a
 rw[coeff_dXPoly,Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast a),
  Polynomial.derivative_zero]
lemma iyH{B:Type*} [CommRing B](φ:A →+* B)(f:Polynomial (Polynomial A)):
  (aHn f).map (Polynomial.mapRingHom φ)=
   aHn (f.map (Polynomial.mapRingHom φ)):=by
 refine Polynomial.ext_iff.2 fun j=> ?_
 simp[Polynomial.coeff_map,Polynomial.derivative_map]
lemma lvf
  (f:Polynomial (Polynomial A))(P:Polynomial A)(b:f.derivative=0):
  Polynomial.derivative (f.eval P)=(aHn f).eval P:=by
 rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
  Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hBJ f)
   (Nat.lt_succ_self f.natDegree)),
  Polynomial.derivative_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Polynomial.derivative_mul,coeff_dXPoly]
 have a:f.coeff j*Polynomial.derivative (P^j)=0:=by
  cases j with
  | zero=>simp
  | succ i=>
   have h:=congrArg (fun g=>g.coeff i) b
   simp only[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h
   rw[Polynomial.derivative_pow]
   calc
    f.coeff (i+1) *
      (Polynomial.C ((↑(i+1):A))*P^(i+1-1)*Polynomial.derivative P)=
     (f.coeff (i+1)*(↑i+1))*(P^(i+1-1)*Polynomial.derivative P):=by
      rw[Polynomial.C_eq_natCast]
      push_cast
      ring
    _=0:=by rw[h,zero_mul]
 rw[a,add_zero]
end DerivX
section Dead
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
lemma luV(R:Polynomial (Polynomial (Polynomial F)))
  (g:aHn R≠0):
  Polynomial.Bivariate.degreeX (aHn R)<Polynomial.Bivariate.degreeX R:=by
 classical
 obtain⟨j₀,hj₀⟩:=Polynomial.support_nonempty.mpr g
 have c: ∀ j∈(aHn R).support,
   ((aHn R).coeff j).natDegree<Polynomial.Bivariate.degreeX R:=by
  intro j k
  have a:(aHn R).coeff j≠0:=Polynomial.mem_support_iff.mp k
  rw[coeff_dXPoly] at a ⊢
  have h:R.coeff j≠0:=by
   intro e
   rw[e,Polynomial.derivative_zero] at a
   exact a rfl
  have b:(R.coeff j).natDegree≠0:=by
   intro e
   apply a
   rw[Polynomial.eq_C_of_natDegree_eq_zero e,Polynomial.derivative_C]
  have l:=Polynomial.natDegree_derivative_lt b
  have m:(R.coeff j).natDegree<=Polynomial.Bivariate.degreeX R:=by
   unfold Polynomial.Bivariate.degreeX
   exact Finset.le_sup (f:=fun n=>(R.coeff n).natDegree)
    (Polynomial.mem_support_iff.mpr h)
  omega
 have d:0<Polynomial.Bivariate.degreeX R:=by
  have:=c j₀ hj₀
  omega
 unfold Polynomial.Bivariate.degreeX
 exact(Finset.sup_lt_iff (by exact d)).mpr c
lemma l62(R:Polynomial (Polynomial (Polynomial F)))
  (c:aHn R≠0): ¬ R∣aHn R:=by
 rintro⟨M,hM⟩
 have d:R≠0:=by
  rintro rfl
  simp at hM
  exact c hM
 have b:M≠0:=by
  rintro rfl
  simp at hM
  exact c hM
 have a:=Polynomial.Bivariate.degreeX_mul R M d b
 rw[<- hM] at a
 have:=luV R c
 omega
lemma hCY(R:Polynomial (Polynomial (Polynomial F)))
  (g:Irreducible R)(h:0<R.natDegree)(t:R.derivative=0)
  (s:aHn R≠0)(k:ℕ)(c: ∀ j,(R.coeff j).natDegree<=k)
  (u:2*R.natDegree*k<Fintype.card F)(S:Finset F)(P:F->Polynomial F)
  (d: ∀ z∈S,triEval R z (P z)=0):
  S.card<=2*R.natDegree*Fe.YZ.uiM R 1:=by
 classical
 have e: ∀ z∈S,triEval (aHn R) z (P z)=0:=by
  intro z l
  have r:=d z l
  have m:(R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))).derivative=0:=by
   rw[Polynomial.derivative_map,t,Polynomial.map_zero]
  have b:=lvf
   (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))) (P z) m
  rw[<- iyH] at b
  unfold triEval aqI at r ⊢
  rw[<- b,r,Polynomial.derivative_zero]
 have f: ∀ j a,((R.coeff j).coeff a).natDegree<=Fe.YZ.uiM R 1:=
  eek R
 have o: ∀ j a,(((aHn R).coeff j).coeff a).natDegree <=
   Fe.YZ.uiM R 1:=by
  intro j a
  rw[coeff_dXPoly,Polynomial.coeff_derivative]
  calc
   ((R.coeff j).coeff (a+1)*(↑a+1)).natDegree <=
     ((R.coeff j).coeff (a+1)).natDegree+((↑a+1:Polynomial F)).natDegree:=
    Polynomial.natDegree_mul_le
   _<=Fe.YZ.uiM R 1+0:=by
    apply Nat.add_le_add (f j (a+1))
    rw[show ((↑a+1:Polynomial F))=Polynomial.C ((↑a+1:F)) by simp]
    simp
   _=_:=by simp
 have n: ∀ j,((aHn R).coeff j).natDegree<=k:=by
  intro j
  rw[coeff_dXPoly]
  exact(Polynomial.natDegree_derivative_le _).trans (by have:=c j;omega)
 have q:=hBJ R
 have p:=ed5 R (aHn R) g h (l62 R s) _ _ k f o
  c n (by nlinarith) S P (fun z l=>⟨d z l,e z l⟩)
 have:=Nat.mul_le_mul_right (Fe.YZ.uiM R 1) q
 nlinarith
end Dead
end unf
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uzz
open Polynomial ReedSolomon ReedSolomon.HiddenDerivative
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
lemma u4u{p:F[X]}{c D:ℕ}(h:p.degree<c)(b:c<=D+1):
  p.natDegree<=D:=by
 by_cases a:p=0
 ·simp[a]
 ·have:=(natDegree_lt_iff_degree_lt a).mpr h
  omega
end uzz
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3e
open Polynomial BCHKSSubstitutionVanish Fa unf uzz uiw
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def ceG (a b:ι->F)(i:ι):F[X]:=
 (Polynomial.C (a i):F[X])+Polynomial.X*Polynomial.C (b i)
