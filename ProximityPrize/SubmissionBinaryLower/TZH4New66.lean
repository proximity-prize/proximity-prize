import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower
section UnitTShape60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
structure aBV (avK:Bool)(j l:ℕ)(i b v k r e w g a z u n D:ℤ):Prop where
 st:ugh.Site i b v k r e w
 an:0<=a
 zn:0<=z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo:-(u%2)<=D
 cases:
  let h:=(2:ℤ)^l
  let d:=h*D
  (g=0/\w<=r+i/\(w<0 -> -w<=k)/\(v=1->2<=r/\w<=0/\(w<0->1-w<=k)) /\
    (-(k-r+w)<=d\/k-r+w<=d)) \/
  (4<=g/\z=0/\(v=1->e=1) /\
   ((g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r) /\
      (w<=r+i\/w=2*g+a-r)/\w<=2*r+i) \/
    (k=r-w/\cond avK (g-d<=r+i) (n-n%2<=D)/\(v=1->2<=r)/\u=0/\0<n /\
      (a+2*g-w-r<=h*n\/2*g-r-i<=2*(h*n))) \/
    (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(v=1->a=1))))
abbrev Frame:=aBV true
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private lemma l1q{F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F){B:FractionRing F[X]}(c:B≠0)(b:rationalDerivative B≠0)
  (e:B+1≠0)(a:ord x B=0):
  ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[Xq x b c,a,sub_zero,<- d]
 have f:=ugV x e (d.symm ▸ b)
 omega
private lemma iON(data:A.OR B r)(x:L){f:EL}
  (q:rationalDerivative f≠0){l:ℕ}(C:rho data=f^(2^l))
  {d:oY}{m:ℤ}(o:aaH d (data.Em x m))
  (H:(data.Em x m).secondDenominator=0)
  (w:0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
   ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
   (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
  (y:0<(data.Em x m).ayf):
  let n:=data.Em x m
  ord x f=0/\f+1≠0 /\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.ayf <=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.Em x m
 have g:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply q
  rw[e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have p:rho data+1=(f+1)^(2^l):=by rw[C,add_pow_char_pow _ _ 2 l,one_pow]
 have s:ext (apk data)≠0:=agx
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (adZ B.abU)
   (mul_ne_zero (pow_ne_zero _ (adZ (C_ne_zero.mpr A.gamma_ne))) (adZ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B)))
 have t:ext (aQ5 A B)≠0:=agx
  (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have v:ext (apk data)+ext (aQ5 A B)≠0:=by
  rw[<- uwA data,p]
  exact pow_ne_zero _ g
 have j:=ulG x s t v
 rw[<- uwA data,p,tI x g] at j
 have⟨oa,ob⟩:=u2r data x
 change ord x (ext (apk data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (aQ5 A B))=n.ayf at ob
 have k:ord x (ext (apk data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,H,o.V_eq,o.S_eq,o.det_eq]
 rw[k,ob] at j
 have G:0<ord x (f+1):=by
  have b:=lt_min w y
  have c:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! z
  exact(not_le_of_gt b) (j.trans (mul_nonpos_of_nonneg_of_nonpos c.le z))
 have u:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have a:=uiJ x (one_ne_zero:(1:EL)≠0) g (by simpa only[ord_one] using G)
 rw[u,ord_one] at a
 exact⟨a.2,g,j⟩
lemma bhJ(c:Bool)(data:A.OR B r)(b:aeF A r)
  (j l:ℕ)(j1:l+1<=j)(jj:2<=j)(wg:c=true->l+2<=j)
  (J e:K[X])(Jn:J≠0)(en:e≠0)
  (wc:A.tA B=J^(2^j))(F:B.den=e^(2^j))
  (f:EL)(df:rationalDerivative f≠0)(hf:rho data=f^(2^l))(x:L):
  aBV c j l (Fb D x) (TN D x) (PA D x)
   (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
   (ord x (ext (A.Rq B))) (ord x (ext (ji (A.tA B)))-ord x (ext R))
   (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2))))
   (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 obtain⟨kind,Sp⟩:=ujT D b.cap x
 obtain⟨m,pr⟩:=data.alx b.p0 b.bn b.qn b.p2 b.q2 b.r2
  b.Tn b.norm b.width b.cap b.aij x Sp
 obtain⟨_,ai,av⟩:=Sp.aiF
 let n:=data.Em x m
 change aaH kind n at pr
 let i:=n.determinantRoot
 let g:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let h:ℤ:=((2^l:ℕ):ℤ)
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=ord x (rationalDerivative f/f)
 have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have W:0<h:=by dsimp[h];positivity
 have fn:f≠0:=by
  intro z
  exact aXd data (by rw[hf,z,zero_pow (by positivity)])
 have q:=b0a data x m pr
 rw[hf,tI x fn] at q
 change h*ord x f=n.secondDenominator+i-g+w at q
 have lo:-(ord x f % 2)<=d:=drC x fn df
 have P:=uk9 j J Jn x
 have O:=uk9 j e en x
 dsimp only at P O
 rw[<- wc] at P
 rw[<- F] at O
 have u:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr P.2.1
 have M:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr O.2.1
 have o:(2:ℤ)^j∣n.secondNumerator:=by rw[<- hH];exact u
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have s:=u6G data b Sp pr
 have hS:=s.so
 rw[ai,av]
 change aBV c j l kind.qW (TN D x) kind.RO i g
   n.finalSource w n.secondNumerator n.leading n.secondDenominator (ord x f) (ord x (f+1)) d
 refine⟨s,pr.leading_nonneg,pr.second_denominator_nonneg,o,by rw[<-hH];exact M,
  by rw[<-he];exact q,lo,?_⟩
 dsimp only
 rw[<-he]
 by_cases g0:n.secondNumerator=0
 ·obtain⟨_,_,_,hw,bUu,hthree⟩:=ul6 pr g0
  exact Or.inl ⟨g0,hw,bUu,hthree,ugh.edc W (h2.trans M)
    (by linarith only[q]) lo⟩
 have p:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
 have ve (hv:kind.RO=1):n.finalSource=1:=by
  have nd:∀ k:oY,k.RO=1->k.isNode=1:=by
   intro k;cases k<;>decide
  rw[pr.originY1 (nd kind hv),ite_eq_left p]
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with a | a
  ·exact(g0 a).elim
  ·exact a
 have wd (U:c=true):4*h<=n.secondNumerator:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,<-pow_add,add_comm]
   exact pow_dvd_pow _ (wg U)
  exact Int.le_of_dvd p (h4.trans u)
 have V:4<=n.secondNumerator:=by
  have:=Int.le_of_dvd p ((pow_dvd_pow (2:ℤ) jj).trans o)
  exact this
 refine Or.inr ⟨V,hz,ve,?_⟩
 by_cases t:n.secondNumerator<=g /\
   (2*n.secondNumerator<=w+g\/2*n.secondNumerator-kind.qW<=g)
 ·have wu:w<=2*g+kind.qW:=by
   by_cases wr:w<=g
   ·have:=s.ii
    omega
   obtain⟨_,_,_,_,main | corner⟩:=fwM pr V (lt_of_not_ge wr)
   ·obtain⟨_,_,cap,_⟩:=main
    have:=s.vn
    unfold w g at *
    omega
   ·obtain⟨one,_,eq,_⟩:=corner
    unfold w g at *
    omega
  have wf:5*n.secondNumerator<=4*g\/2*n.secondNumerator<=w+g:=by
   rcases t.2 with h1|h2
   ·exact Or.inr h1
   ·have:=s.iv
    have:=s.vn
    exact Or.inl (by omega)
  have S:w<=g+kind.qW\/w=2*n.secondNumerator+n.leading-g:=by
   by_cases lt:w<=g+kind.qW
   ·exact Or.inl lt
   have wr:g<w:=by have:=s.ii;omega
   obtain⟨_,_,_,_,main | corner⟩:=fwM pr V wr
   ·exact Or.inr main.1
   ·obtain⟨one,_,eq,_⟩:=corner
    unfold w g at *
    omega
  exact Or.inl ⟨t.1,t.2,wf,S,wu⟩
 right
 have wa:g<2*n.secondNumerator-kind.qW:=by
  by_contra! h
  have:=s.iv
  have:=s.vn
  exact t ⟨by omega,Or.inr h⟩
 have wb (Q:w<=g):w+g<2*n.secondNumerator:=by
  by_contra! h
  exact t ⟨by omega,Or.inl h⟩
 have I (hC:n.crossPolynomial<n.secondNumerator)
   (hF:0<n.leading+2*n.secondNumerator-w-g)
   (wBound:c=true->i=g-w->g+kind.qW<n.secondNumerator->w-n.secondNumerator+h<=kind.qW):
   i=g-w/\cond c (n.secondNumerator-h*d<=g+kind.qW) (ord x (f+1)-ord x (f+1)%2<=d) /\
    (kind.RO=1->2<=g)/\ord x f=0/\0<ord x (f+1) /\
    (n.leading+2*n.secondNumerator-w-g<=h*ord x (f+1) \/
     2*n.secondNumerator-g-kind.qW<=2*(h*ord x (f+1))):=by
  obtain⟨_,_,_,hLS,hthree⟩:=ukb pr p hC
  obtain⟨unit,h1,hn⟩:=iON data x df hf pr hz hF hLS
  have hK:i=g-w:=by rw[unit,hz,mul_zero,zero_add] at q;omega
  have G:=l1q x fn df h1 unit
  have hc:2*n.crossPolynomial<=g+kind.qW:=by
   have hp:=(uod pr).1
   have hl:=pr.uiX
   linarith only[hp,hl]
  have N:=mul_le_mul_of_nonneg_left G W.le
  refine⟨hK,?_,hthree,unit,?_,?_⟩
  ·cases U:c
   ·exact G
   by_cases C:n.secondNumerator<=g+kind.qW
   ·have y:0<=d:=by rw[unit] at lo;omega
    have:=mul_nonneg W.le y
    exact(sub_le_self _ this).trans C
   exact ugh.eg3 W (h2.trans u) hc pr.cross_polynomial_nonneg
     pr.first_denominator_nonneg pr.leading_nonneg (wBound U hK (lt_of_not_ge C)) N hn
  ·by_contra! hp
   exact(not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos W.le hp))
  rcases min_le_iff.mp hn with ha|hb
  ·exact Or.inl ha
  ·right
   have fd:=pr.first_denominator_nonneg
   unfold TerminalPointNumbers.ayf at hb
   linarith only[fd,hb,hc]
 by_cases Q:w<=g
 ·have hC:n.crossPolynomial<n.secondNumerator:=by
   by_contra! hc
   have hb:=(unb pr p hc).2.1
   linarith only[hb,wa,s.iv,s.vn,V]
  left
  apply I hC
  ·linarith only[pr.leading_nonneg,wb Q]
  ·intro U hK T
   linarith only[hS,hK,s.vn,s.bn,s.ii,wd U,T,W]
 ·obtain⟨hC,_,_,_,main | corner⟩:=fwM pr V (lt_of_not_ge Q)
  ·obtain⟨we,_,wu,_,pay,_⟩:=main
   exact Or.inr ⟨we,wu,pay,fun v=>((uod pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  ·obtain⟨i1,_,ww,_,rr,hF,_⟩:=corner
   left
   exact I hC hF (by intro U _ _;linarith only[ww,rr,wd U,V,i1])
lemma aWT(data:A.OR B r)(a:aeF A r)
  (j l:ℕ)(m:l+2<=j)(n:l+3<=j\/l<=1)
  (J e:K[X])(d:J≠0)(h:e≠0)
  (c:A.tA B=J^(2^j))(b:B.den=e^(2^j))
  (f:EL)(g:rationalDerivative f≠0)(k:rho data=f^(2^l))(x:L):
  Frame j l (Fb D x) (TN D x) (PA D x)
   (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
   (ord x (ext (A.Rq B))) (ord x (ext (ji (A.tA B)))-ord x (ext R))
   (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2))))
   (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 exact bhJ true data a j l (by omega) (by omega) (fun _=>m)
  J e d h c b f g k x
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTShape60
section UnitTThird60
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial ubQ ufC
open scoped BigOperators Classical
section
set_option maxHeartbeats 360000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def ad4 (a:F)(p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma eDk(a:F)(p q:F[X]):
  ad4 a (p*q)=p*ad4 a q+p.derivative*q.derivative+ad4 a p*q:=by
 unfold ad4
 rw[hasseDeriv_mul,derivative_mul]
 have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma eDj(a:F)(p q:F[X]):ad4 a (p+q)=ad4 a p+ad4 a q:=by
 unfold ad4
 rw[map_add,map_add,mul_add]
 ring
lemma dDP(a:F)(p q:F[X]):ad4 a (p^4*q)=p^4*ad4 a q:=by
 have b:(p^4).derivative=0:=by
  rw[<-hasseDeriv_one]
  exact unl 2 1 (by decide) p
 have c:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
 rw[eDk]
 simp only[ad4,b,c,zero_mul,mul_zero,add_zero]
lemma jWq(a x:F)(p:F[X]):
  ad4 a ((X-C x)^2*p)=(X-C x)^2*ad4 a p+p:=by
 have b:((X-C x)^2).derivative=0:=by
  rw[<- hasseDeriv_one]
  exact unl 1 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x)^2)=1:=by
  have d:=uw0 1 (X-C x:F[X])
  simpa only[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using d
 rw[eDk]
 simp only[ad4,b,c,zero_mul,mul_zero,add_zero,one_mul]
lemma fk6(a:F)(p q:F[X]):ad4 (a^2) (Kr (C a) p q)=0:=by
 have d:ad4 (a^2) (p^4)=0:=by
  unfold ad4
  have b:(p^4).derivative=0:=by
   rw[<- hasseDeriv_one]
   exact unl 2 1 (by decide) p
  have c:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
  rw[b,c,mul_zero,add_zero]
 have b:hasseDeriv 2 (X:F[X])=0:=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have c:ad4 (a^2) (X^2)=1:=by
  have f:((X:F[X])^2).derivative=0:=by
   rw[<-hasseDeriv_one]
   exact unl 1 1 (by decide) _
  have g:=uw0 1 (X:F[X])
  rw[ad4,f,mul_zero,add_zero]
  simpa only[mul_one,hasseDeriv_one,derivative_X,one_pow] using g
 have e:ad4 (a^2) (C (a^2))=0:=by
  rw[ad4,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[Kr,eDj,d,dDP,eDj,<-map_pow,eDk,e,derivative_C,c]
 simp only[ad4,b,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma fUu(a x:F)(p:F[X])(h:ad4 a p≠0):
  4*(p.rootMultiplicity x/4)<=(ad4 a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p:=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain⟨u,hu⟩:=d
 apply(le_rootMultiplicity_iff h).mpr
 change (X-C x)^(4*n)∣ad4 a p
 rw[hu,mul_comm 4 n,pow_mul,dDP]
 exact dvd_mul_right _ _
lemma iPD(a x:F)(p:F[X])(h:2<=p.rootMultiplicity x % 4)(q:p≠0):
  ad4 a p≠0/\p.rootMultiplicity x<=(ad4 a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4
 let j:=p.rootMultiplicity x % 4-2
 let z:=X-C x
 have f:p.rootMultiplicity x=4*n+2+j:=by unfold n j;omega
 obtain⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have d:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[<- pow_mul,mul_comm n,<- mul_assoc,<- mul_assoc,<- pow_add,<- pow_add,<-f];exact hu
 have c:ad4 a p=(z^n)^4*(z^2*ad4 a (z^j*u)+z^j*u):=by
  rw[d,dDP,jWq]
 have o:z≠0:=X_sub_C_ne_zero x
 have g:ad4 a p≠0:=by
  rw[c]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) ?_
  intro m
  have b:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right m]
   exact dvd_neg.mpr (dvd_mul_right _ _)
  have k:z^(4*n+2+2)∣p:=by
   rw[d,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul]
   exact mul_dvd_mul_left _ (mul_dvd_mul_left _ b)
  have e:=(le_rootMultiplicity_iff q).mpr k
  unfold j at f
  omega
 refine⟨g,?_⟩
 have l:z^j∣z^2*ad4 a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have b:z^(4*n+j)∣ad4 a p:=by
  rw[c,pow_add,mul_comm 4 n,pow_mul]
  exact mul_dvd_mul_left _ l
 have:=(le_rootMultiplicity_iff g).mpr b
 omega
lemma gbZ[IsAlgClosed F](a:F)(p:F[X])(S:Finset F)
  (b:p.roots.toFinset⊆S):
  ∑ x∈S,(((ad4 a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)<=0:=by
 rw[Finset.sum_sub_distrib,<-Nat.cast_sum,<-Nat.cast_sum,
  ujo p S b,sub_nonpos,Int.ofNat_le]
 apply(uj9 _ S).trans
 apply(natDegree_add_le _ _).trans
 refine max_le (natDegree_hasseDeriv_le _ _) ?_
 apply(natDegree_mul_le.trans ?_)
 rw[natDegree_C,zero_add]
 exact(natDegree_derivative_le _).trans (Nat.sub_le _ _)
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
variable [PerfectRing F 2]
noncomputable def bgz (y:F[X])(f:E):F[X]:=
 y*(ratModel f).num*(ratModel f).denom^3
lemma iXc{y:F[X]}{f:E}(yn:y≠0)(a:f≠0):bgz y f≠0:=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr a)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def bQZ (a:F)(p:F[X])(x:F):ℤ:=
 ((ad4 a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma fTt{y:F[X]}{f:E}(yn:y≠0)(c:f≠0)(x:F):
  ((bgz y f).rootMultiplicity x:ℤ)=
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have b:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr c)
 have a:Q≠0:=(ratModel f).denom_ne_zero
 have d:bgz y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x) +
   4*(Q.rootMultiplicity x:ℤ)
 rw[d,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn b) a) a) a),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn b) a) a),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn b) a),rootMultiplicity_mul (mul_ne_zero yn b)]
 omega
lemma dz8{y:F[X]}{f:E}(yn:y≠0)(b:f≠0)(x a:F):
  let p:=bgz y f
  let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (ad4 a p=0->m<=1) /\
  (ad4 a p≠0 -> -2<=bQZ a p x/\-m<=bQZ a p x):=by
 intro p m
 have j:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[fTt yn b];omega
 have c:=fun h=>iPD a x p h (iXc yn b)
 constructor
 ·intro e
  by_contra! k
  exact(c (by omega)).1 e
 intro d
 unfold bQZ
 have g:=fUu a x p d
 by_cases h:2<=p.rootMultiplicity x % 4
 ·have:=(c h).2
  omega
 omega
lemma f3E{y:F[X]}{f:E}(yn:y≠0)(j:f≠0)(k:f+1≠0)
  (x a:F)(q:ord x f=0)(p:ad4 a y=0)(o:ad4 a (bgz y f)≠0):
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4) <=
   y.rootMultiplicity x+bQZ a (bgz y f) x:=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have b:Q≠0:=(ratModel f).denom_ne_zero
 have g:f+1=ι (P+Q)/ι Q:=by
  have l:f=ι P/ι Q:=by
   apply ratModel.injective
   rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
   exact(ratModel f).num_div_denom.symm
  have n:ι Q≠0:=by
   intro h;exact b (IsFractionRing.injective F[X] E (by rw[h,map_zero]))
  rw[map_add,add_div,div_self n,<-l]
 have d:P+Q≠0:=by
  intro h;apply k;rw[g,h,map_zero,zero_div]
 let r:=y*(P+Q)*Q^3
 have c:ad4 a r=ad4 a (bgz y f):=by
  have e:r=bgz y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[e,eDj,dDP,p,mul_zero,add_zero]
 have h:=fUu a x r (by rw[c];exact o)
 rw[c] at h
 have s:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1) +
   4*(Q.rootMultiplicity x:ℤ):=by
  have e:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[e,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn d) b) b) b),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn d) b) b),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn d) b),rootMultiplicity_mul (mul_ne_zero yn d),
   g,uo4 x d b]
  omega
 unfold bQZ
 have m:=fTt yn j x
 change ((bgz y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at m
 omega
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
structure biJ (g u n y:ℤ):Prop where
 hl:-2<=y
 h0:g=0->u%4=0->0<=y
 h1:u%4=0 -> -1<=y
 hs:g=8->0<u->u%4=1->0<=y
 hn:u=0->0<n->n-2<=y/\(4<=n->3<=y)
def bRo(g z u n d:ℤ):Prop:=
 u=0->0<n->z=0->g=8->4<=d/\(4<=n->12<=d)
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma add_one{f:E}(a:rationalDerivative f≠0):f+1≠0:=by
 intro h
 have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 apply a
 rw[e,<- map_one (algebraMap F[X] E),ufU,derivative_one,map_zero]
lemma dLW(x:F)(J e:F[X])(b:J≠0)(n:e≠0)
   (f:E)(o:f≠0)(l:rationalDerivative f≠0)
   (g z:ℤ)(u:g=8*(J.rootMultiplicity x:ℤ))(zm:z=8*(e.rootMultiplicity x:ℤ)):
  let m:=ajD J e (ratModel f).num (ratModel f).denom
  (m≠0->biJ g (ord x f) (ord x (f+1)) (ord x m - |ord x f|)) /\
  (m=0->bRo g z (ord x f) (ord x (f+1)) (2*ord x (rationalDerivative f/f))):=by
 intro m
 obtain⟨pn,qn,XA,ofr,lr,_,nu⟩:=utr f o
 have j:=nu (add_one l) x
 constructor
 ·intro d
  refine⟨?_,?_,?_,?_,?_⟩
  ·exact diH x b pn qn XA d
  ·intro s h
   exact(u0Q x b pn qn XA d (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  ·intro h
   exact(u0Q x b pn qn XA d (Int.dvd_iff_emod_eq_zero.mpr h)).1
  ·intro p q h
   exact diI x b pn qn XA d (by omega) q h
  ·intro a k
   have c:=u2H x b pn qn XA d a
   rw[a,abs_zero,sub_zero,j a]
   rw[j a] at k
   exact⟨c.1 (by omega),fun t=>c.2 (by omega)⟩
 ·intro r a k y p
  obtain⟨wn,wo⟩:=lr l
  have c:=hNM x b n pn qn XA wn r (by omega) (by omega) a
  rw[wo x,a,abs_zero,sub_zero,j a]
  rw[j a] at k
  have v:=c.1 (by omega)
  have w:=c.2
  omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
end
section
end
section
end
section
end
section
end
section
variable {D:ℤ}{j l:ℕ}
end
section
end
section
end
section
variable {D:ℤ}{j l:ℕ}
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTThird60
section UnitTZHNilNew66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTZHNilNew66
section UnitTZH4New66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTZH4New66
section UnitTDeep66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.u3X
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 900000
section
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma nz{a:E}(b:rationalDerivative a≠0):a≠0:=by
 intro c
 apply b
 exact(uh9 a).mpr ⟨0,by rw[c,zero_pow (by decide)]⟩
lemma fpO(x:F){A R:E}(c:A≠0)(d:rationalDerivative A≠0)
    (b:rationalDerivative R≠0)(l:ℕ)(a:rationalDerivative A=R^(2^l)):
    ord x A-ord x A%2-(2:ℤ)^l <=
      (2:ℤ)^l*ord x (rationalDerivative R):=by
 have h:=ugV x c d
 rw[a,tI x (nz b),Nat.cast_pow,Nat.cast_ofNat] at h
 have p:=ugV x (nz b) b
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1<=ord x (rationalDerivative R) by omega)
    (show 0<=(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q
 omega
lemma iz2(x:F){a f R U:E}(d:a≠0)(e:rationalDerivative f≠0)
   (k:rationalDerivative R≠0)(l:ℕ)(c:rationalDerivative (a*f)=R^(2^l))
   (dy:rationalDerivative a=(U^2)^(2^l)):
   ord x a+ord x (f+1)-(ord x a+ord x (f+1))%2-(2:ℤ)^l <=
    (2:ℤ)^l*ord x (rationalDerivative R):=by
 have g:rationalDerivative (R+U^2)=rationalDerivative R:=by
  rw[ufR,(uh9 (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have b:rationalDerivative (R+U^2)≠0:=by rw[g];exact k
 have j:rationalDerivative (a*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,ufR,c,dy,add_pow_char_pow _ _ 2 l]
 have m:rationalDerivative (a*(f+1))≠0:=by rw[j];exact pow_ne_zero _ (nz b)
 have h:=fpO x (mul_ne_zero d (add_one e)) m b l j
 rw[sC x d (add_one e),g] at h
 exact h
lemma iYv{E₀ W z d:ℤ}(f:0<d)(b:2*d∣W-z)
   (a:z+E₀-E₀%2-d<=W):
   (0<=E₀->0<=W-z)/\(E₀<0->2*E₀-2<=W-z):=by
 have h:0<=W-z\/W-z<=-(2*d):=by
  by_cases c:0<=W-z
  ·exact .inl c
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr b)
  exact .inr (by omega)
 rcases h with h|h
 ·omega
 have g:E₀≠0:=by intro e;rw[e] at a;omega
 omega
lemma small_zero(x:F){A R:E}(e:A≠0)(g:rationalDerivative A≠0)
   (c:rationalDerivative R≠0)(l:ℕ)(b:rationalDerivative A=R^(2^l))
   (z:ℤ)(zd:2*(2:ℤ)^l∣z):
   let m:=ord x A-z
   let y:=(2:ℤ)^l*ord x (rationalDerivative R)-ord x A
   (0<=m -> -m<=y)/\(m<0->m-2<=y):=by
 dsimp only
 have n:=fpO x e g c l b
 have d:2∣z:=dvd_trans (dvd_mul_right _ _) zd
 have a:(ord x A-z)%2=ord x A%2:=by omega
 have j:2∣ord x (rationalDerivative R):=by
  have k:Hj R≠0:=by intro h;apply c;rw[rationalDerivative,h,zero_pow (by decide)]
  rw[rationalDerivative,tI x k,Nat.cast_ofNat];exact dvd_mul_right _ _
 have f:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (rationalDerivative R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ j
 have h:=iYv (E₀:=ord x A-z) (by positivity) (dvd_sub f zd) (by rw[a];omega)
 omega
lemma iIn[IsAlgClosed F]{A R:E}(e:A≠0)(f:rationalDerivative A≠0)
    (c:rationalDerivative R≠0)(l:ℕ)(d:rationalDerivative A=R^(2^l))
    (S:Finset F)(b:HQ (rationalDerivative R)⊆S)
    (a:HQ A⊆S):
    (∑x∈S,((2:ℤ)^l*ord x (rationalDerivative R)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Fh _ _ b,Fh _ _ a]
 have h:=utG e f
 have g:=utG (nz c) c
 rw[ufz f e,d,El (nz c),Nat.cast_pow,Nat.cast_ofNat] at h
 rw[ufz c (nz c)] at g
 have k:=mul_le_mul_of_nonneg_left (show jO (rationalDerivative R)<=jO R by omega)
  (show 0<=(2:ℤ)^l by positivity)
 omega
lemma dyY[IsAlgClosed F]{A:E}(c:A≠0)(d:rationalDerivative A≠0)
  (S:Finset F)(b:HQ (rationalDerivative A)⊆S)
  (a:HQ A⊆S):
  (∑x∈S,(ord x (rationalDerivative A)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,Fh _ _ b,Fh _ _ a]
 have h:=utG c d
 rw[ufz d c] at h
 omega
