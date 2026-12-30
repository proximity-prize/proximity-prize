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
open Polynomial ubl ubY ucB ubQ
structure EFrame (strong:Bool)(j l:ℕ)(i b v k r e w g a z u n D:ℤ):Prop where
 st:ugh.Site i b v k r e w
 an:0<=a
 zn:0<=z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo : -(u%2)<=D
 cases :
  let h:=(2:ℤ)^l;let d:=h*D
  (g=0/\w<=r+i/\(w<0 -> -w<=k)/\(v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) /\
    (-(k-r+w)<=d\/k-r+w<=d)) \/
  (4<=g/\z=0/\(v=1 -> e=1) /\
   ((g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r) /\
      (w<=r+i\/w=2*g+a-r)/\w<=2*r+i) \/
    (k=r-w/\cond strong (g-d<=r+i) (n-n%2<=D)/\(v=1 -> 2<=r)/\u=0/\0<n /\
      (a+2*g-w-r<=h*n\/2*g-r-i<=2*(h*n))) \/
    (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(v=1 -> a=1))))
abbrev Frame:=EFrame true
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private lemma uCTx {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2](x:F) {B:FractionRing F[X]}(b:B≠0)(a:rationalDerivative B≠0)(c:B+1≠0)(unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[ord_div x a b,unit,sub_zero,<- d];have e:=ugV x c (d.symm ▸ a);omega
private lemma rho_near (data:A.TerminalData B r)(x:L) {f:EL}(o:rationalDerivative f≠0) {l:ℕ}(t:rho data=f^(2^l))
  {j:TerminalSiteKind} {m:ℤ}(b:TerminalPointRows j (data.pointNumbers x m))(w:(data.pointNumbers x m).secondDenominator=0)(q:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))(s:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0 /\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond <=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h;have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _);apply o;rw[e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have d:rho data+1=(f+1)^(2^l):=by rw[t,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have p:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[<- uwA data,d];exact pow_ne_zero _ h1
 have a:=ulG x ea eb p;rw[<- uwA data,d,ord_pow x h1] at a;have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have k:ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,w,b.V_eq,b.S_eq,b.det_eq]
 rw[k,ob] at a
 have v:0<ord x (f+1):=by
  have g:=lt_min q s;have i:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt g) (a.trans (mul_nonpos_of_nonneg_of_nonpos i.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have c:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using v)
 rw[eq,ord_one] at c;exact ⟨c.2,h1,a⟩
lemma flex_frame (i:Bool)(data:A.TerminalData B r)(g:NativeInputs A r)(j l:ℕ)(j1:l+1<=j)(jj:2<=j)(ar:i=true -> l+2<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(ap:A.secondG B=J^(2^j))(am:B.den=e^(2^j))(f:EL)(df:rationalDerivative f≠0)(hf:rho data=f^(2^l))(x:L) :
  EFrame i j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,atSite⟩:=ujT D g.cap x
 obtain ⟨m,pr⟩:=data.point_rows g.p0 g.bn g.qn g.p2 g.q2 g.r2
  g.Tn g.norm g.width g.cap g.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values;let n:=data.pointNumbers x m;change TerminalPointRows kind n at pr;let y:=n.determinantRoot;let b:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let h:ℤ:=((2^l:ℕ):ℤ);let H:ℤ:=((2^j:ℕ):ℤ);let d:=ord x (rationalDerivative f/f);have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have p:0<h:=by dsimp[h];positivity
 have fn:f≠0:=by
  intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have s:=rho_order data x m pr;rw[hf,ord_pow x fn] at s;change h*ord x f=n.secondDenominator+y-b+w at s;have lo : -(ord x f % 2)<=d:=uAPy x fn df;have ac:=uk9 j J Jn x;have ab:=uk9 j e en x;dsimp only at ac ab;rw[<- ap] at ac;rw[<- am] at ab;have aa:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr ac.2.1;have ah:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr ab.2.1;have ad:(2:ℤ)^j∣n.secondNumerator:=by rw[<- hH];exact aa
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have c:=u6G data g atSite pr;have hS:=c.so;rw[ai,av]
 change EFrame i j l kind.lowAllowance (uem D x) kind.threeCredit y b
   n.finalSource w n.secondNumerator n.leading n.secondDenominator (ord x f) (ord x (f+1)) d
 refine ⟨c,pr.leading_nonneg,pr.second_denominator_nonneg,ad,by rw[<-hH];exact ah,
  by rw[<-he];exact s,lo,?_⟩
 dsimp only;rw[<-he]
 by_cases g0:n.secondNumerator=0
 .obtain ⟨_,_,_,hw,hneg,hthree⟩:=ul6 pr g0
  exact Or.inl ⟨g0,hw,hneg,hthree,ugh.uAR7 p (h2.trans ah)
    (by linarith only[s]) lo⟩
 have q:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
 have ve (hv:kind.threeCredit=1):n.finalSource=1:=by
  have nd:∀ k:TerminalSiteKind,k.threeCredit=1 -> k.isNode=1:=by
   intro k;cases k<;>decide
  rw[pr.originY1 (nd kind hv),ite_eq_left q]
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with a | a
  .exact (g0 a).elim
  .exact a
 have aj (st:i=true):4*h<=n.secondNumerator:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,<-pow_add,add_comm]
   exact pow_dvd_pow _ (ar st)
  exact Int.le_of_dvd q (h4.trans aa)
 have o:4<=n.secondNumerator:=by
  have:=Int.le_of_dvd q ((pow_dvd_pow (2:ℤ) jj).trans ad);exact this
 refine Or.inr ⟨o,hz,ve,?_⟩
 by_cases t:n.secondNumerator <= b /\
   (2*n.secondNumerator<=w+b\/2*n.secondNumerator-kind.lowAllowance<=b)
 .have wu:w<=2*b+kind.lowAllowance:=by
   by_cases wr:w <= b
   .have:=c.ii
    omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr o (lt_of_not_ge wr)
   .obtain ⟨_,_,cap,_⟩:=main
    have:=c.vn;unfold w b at *;omega
   .obtain ⟨one,_,eq,_⟩:=corner
    unfold w b at *;omega
  have aq:5*n.secondNumerator<=4*b\/2*n.secondNumerator<= w+b:=by
   rcases t.2 with h1|h2
   .exact Or.inr h1
   .have:=c.iv
    have:=c.vn;exact Or.inl (by omega)
  have al:w<=b+kind.lowAllowance\/w=2*n.secondNumerator+n.leading-b:=by
   by_cases lt:w<=b+kind.lowAllowance
   .exact Or.inl lt
   have wr:b<w:=by have:=c.ii;omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr o wr
   .exact Or.inr main.1
   .obtain ⟨one,_,eq,_⟩:=corner
    unfold w b at *;omega
  exact Or.inl ⟨t.1,t.2,aq,al,wu⟩
 right
 have an:b<2*n.secondNumerator-kind.lowAllowance:=by
  by_contra! h
  have:=c.iv;have:=c.vn;exact t ⟨by omega,Or.inr h⟩
 have ao (hwr:w<= b):w+b<2*n.secondNumerator:=by
  by_contra! h
  exact t ⟨by omega,Or.inl h⟩
 have ag (hC:n.crossPolynomial<n.secondNumerator)
   (hF:0<n.leading+2*n.secondNumerator-w-b)
   (wBound:i=true -> y=b-w -> b+kind.lowAllowance<n.secondNumerator -> w-n.secondNumerator+h<=kind.lowAllowance) :
   y=b-w/\cond i (n.secondNumerator-h*d<=b+kind.lowAllowance) (ord x (f+1)-ord x (f+1)%2<=d) /\
    (kind.threeCredit=1 -> 2<=b)/\ord x f=0/\0<ord x (f+1) /\
    (n.leading+2*n.secondNumerator-w-b<=h*ord x (f+1) \/
     2*n.secondNumerator-b-kind.lowAllowance<=2*(h*ord x (f+1))):=by
  obtain ⟨_,_,_,hLS,hthree⟩:=ukb pr q hC;obtain ⟨unit,h1,hn⟩:=rho_near data x df hf pr hz hF hLS;have hK:y=b-w:=by rw[unit,hz,mul_zero,zero_add] at s;omega
  have af:=uCTx x fn df h1 unit
  have hc:2*n.crossPolynomial <= b+kind.lowAllowance:=by
   have hp:=(uod pr).1;have hl:=pr.uiX;linarith only[hp,hl]
  have ak:=mul_le_mul_of_nonneg_left af p.le;refine ⟨hK,?_,hthree,unit,?_,?_⟩
  .cases st:i
   .exact af
   by_cases ae:n.secondNumerator<=b+kind.lowAllowance
   .have nonneg:0<=d:=by rw[unit] at lo;omega
    have:=mul_nonneg p.le nonneg;exact (sub_le_self _ this).trans ae
   exact ugh.uAVj p (h2.trans aa) hc pr.cross_polynomial_nonneg
     pr.first_denominator_nonneg pr.leading_nonneg (wBound st hK (lt_of_not_ge ae)) ak hn
  .by_contra! hp
   exact (not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos p.le hp))
  rcases min_le_iff.mp hn with ha|hb
  .exact Or.inl ha
  .right
   have fd:=pr.first_denominator_nonneg;unfold TerminalPointNumbers.logSecond at hb;linarith only[fd,hb,hc]
 by_cases hwr:w <= b
 .have hC:n.crossPolynomial<n.secondNumerator:=by
   by_contra! hc
   have hb:=(unb pr q hc).2.1;linarith only[hb,an,c.iv,c.vn,o]
  left
  apply ag hC
  .linarith only[pr.leading_nonneg,ao hwr]
  .intro st hK small
   linarith only[hS,hK,c.vn,c.bn,c.ii,aj st,small,p]
 .obtain ⟨hC,_,_,_,main | corner⟩:=uAnQ pr o (lt_of_not_ge hwr)
  .obtain ⟨we,_,wu,_,pay,_⟩:=main
   exact Or.inr ⟨we,wu,pay,fun v=>((uod pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  .obtain ⟨i1,_,ww,_,rr,hF,_⟩:=corner
   left
   exact ag hC hF (by intro st _ _;linarith only[ww,rr,aj st,o,i1])
lemma at_frame (data:A.TerminalData B r)(a:NativeInputs A r)(j l:ℕ)(k:l+2<=j)(m:l+3<=j\/l<=1)(J e:K[X])(d:J≠0)(h:e≠0)(c:A.secondG B=J^(2^j))(b:B.den=e^(2^j))(f:EL)(g:rationalDerivative f≠0)(i:rho data=f^(2^l))(x:L) :
  Frame j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 exact flex_frame true data a j l (by omega) (by omega) (fun _=>k)
  J e d h c b f g i x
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
local notation (priority := high) "X" => Polynomial.X
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def twist (a:F)(p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma tw_mul (a:F)(p q:F[X]) :
  twist a (p*q)=p*twist a q+p.derivative*q.derivative+twist a p*q:=by
 unfold twist;rw[hasseDeriv_mul,derivative_mul];have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma tw_add (a:F)(p q:F[X]):twist a (p+q)=twist a p+twist a q:=by
 unfold twist;rw[map_add,map_add,mul_add];ring
lemma tw_four (a:F)(p q:F[X]):twist a (p^4*q)=p^4*twist a q:=by
 have h1:(p^4).derivative=0:=by
  rw[<-hasseDeriv_one];exact unl 2 1 (by decide) p
 have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
 rw[tw_mul];simp only[twist,h1,h2,zero_mul,mul_zero,add_zero]
lemma tw_sq (a x:F)(p:F[X]) :
  twist a ((X-C x)^2*p)=(X-C x)^2*twist a p+p:=by
 have h1:((X-C x)^2).derivative=0:=by
  rw[<- hasseDeriv_one];exact unl 1 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^2)=1:=by
  have b:=uw0 1 (X-C x:F[X]);simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using b
 rw[tw_mul];simp only[twist,h1,h2,zero_mul,mul_zero,add_zero,one_mul]
lemma tw_Y (a:F)(p q:F[X]):twist (a^2) (alphaY (C a) p q)=0:=by
 have h0:twist (a^2) (p^4)=0:=by
  unfold twist
  have h1:(p^4).derivative=0:=by
   rw[<- hasseDeriv_one];exact unl 2 1 (by decide) p
  have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
  rw[h1,h2,mul_zero,add_zero]
 have h1:hasseDeriv 2 (X:F[X])=0 :=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have h2:twist (a^2) (X^2)=1:=by
  have b:((X:F[X])^2).derivative=0:=by
   rw[<-hasseDeriv_one];exact unl 1 1 (by decide) _
  have c:=uw0 1 (X:F[X]);rw[twist,b,mul_zero,add_zero];simpa only [mul_one,hasseDeriv_one,derivative_X,one_pow] using c
 have h3:twist (a^2) (C (a^2))=0:=by
  rw[twist,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[alphaY,tw_add,h0,tw_four,tw_add,<-map_pow,tw_mul,h3,derivative_C,h2];simp only[twist,h1,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma tw_bound (a x:F)(p:F[X])(h:twist a p≠0) :
  4*(p.rootMultiplicity x/4)<=(twist a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p :=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain ⟨u,hu⟩:=d;apply (le_rootMultiplicity_iff h).mpr;change (X-C x)^(4*n)∣twist a p;rw[hu,mul_comm 4 n,pow_mul,tw_four];exact dvd_mul_right _ _
lemma tw_sharp (a x:F)(p:F[X])(h:2<=p.rootMultiplicity x % 4)(l:p≠0) :
  twist a p≠0/\p.rootMultiplicity x<=(twist a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4;let j:=p.rootMultiplicity x % 4-2;let z:=X-C x;have d:p.rootMultiplicity x=4*n+2+j:=by unfold n j;omega
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have c:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[<- pow_mul,mul_comm n,<- mul_assoc,<- mul_assoc,<- pow_add,<- pow_add,<-d];exact hu
 have b:twist a p=(z^n)^4*(z^2*twist a (z^j*u)+z^j*u):=by
  rw[c,tw_four,tw_sq]
 have k:z≠0:=X_sub_C_ne_zero x
 have e:twist a p≠0:=by
  rw[b];refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ k)) ?_;intro i
  have dd:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right i];exact dvd_neg.mpr (dvd_mul_right _ _)
  have f:z^(4*n+2+2)∣p:=by
   rw[c,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul];exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dd)
  have m:=(le_rootMultiplicity_iff l).mpr f;unfold j at d;omega
 refine ⟨e,?_⟩
 have g:z^j∣z^2*twist a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _);exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have dd:z^(4*n+j)∣twist a p:=by
  rw[b,pow_add,mul_comm 4 n,pow_mul];exact mul_dvd_mul_left _ g
 have:=(le_rootMultiplicity_iff e).mpr dd;omega
lemma tw_sum [IsAlgClosed F](a:F)(p:F[X])(S:Finset F)(b:p.roots.toFinset ⊆ S) :
  ∑ x∈S,(((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)<=0:=by
 rw[Finset.sum_sub_distrib,<-Nat.cast_sum,<-Nat.cast_sum,
  ujo p S b,sub_nonpos,Int.ofNat_le]
 apply (uj9 _ S).trans;apply (natDegree_add_le _ _).trans;refine max_le (natDegree_hasseDeriv_le _ _) ?_;apply (natDegree_mul_le.trans ?_);rw[natDegree_C,zero_add];exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
variable [PerfectRing F 2]
noncomputable def mpol (y:F[X])(f:E):F[X] :=
 y*(ratModel f).num*(ratModel f).denom^3
lemma mpol_ne {y:F[X]} {f:E}(yn:y≠0)(a:f≠0):mpol y f≠0 :=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr a)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def twcost (a:F)(p:F[X])(x:F):ℤ :=
 ((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma mpol_ord {y:F[X]} {f:E}(yn:y≠0)(c:f≠0)(x:F) :
  ((mpol y f).rootMultiplicity x:ℤ) =
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num;let Q:=(ratModel f).denom;have b:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr c);have a:Q≠0:=(ratModel f).denom_ne_zero;have d:mpol y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x) +
   4*(Q.rootMultiplicity x:ℤ)
 rw[d,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn b) a) a) a),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn b) a) a),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn b) a),rootMultiplicity_mul (mul_ne_zero yn b)]
 omega
lemma tw_local {y:F[X]} {f:E}(yn:y≠0)(b:f≠0)(x a:F) :
  let p:=mpol y f;let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (twist a p=0 -> m<=1) /\
  (twist a p≠0 -> -2<=twcost a p x /\ -m<=twcost a p x):=by
 intro p m
 have i:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[mpol_ord yn b];omega
 have c:=fun h=>tw_sharp a x p h (mpol_ne yn b)
 constructor
 .intro e
  by_contra! ng
  exact (c (by omega)).1 e
 intro d;unfold twcost;have g:=tw_bound a x p d
 by_cases h:2<=p.rootMultiplicity x % 4
 .have:=(c h).2
  omega
 omega
lemma tw_near {y:F[X]} {f:E}(yn:y≠0)(i:f≠0)(j:f+1≠0)(x a:F)(o:ord x f=0)(n:twist a y=0)(m:twist a (mpol y f)≠0) :
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4) <=
   y.rootMultiplicity x+twcost a (mpol y f) x:=by
 let P:=(ratModel f).num;let Q:=(ratModel f).denom;have b:Q≠0:=(ratModel f).denom_ne_zero
 have g:f+1=ι (P+Q)/ι Q:=by
  have k:f=ι P/ι Q:=by
   apply ratModel.injective;rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes];exact (ratModel f).num_div_denom.symm
  have ne:ι Q≠0:=by
   intro h;exact b (IsFractionRing.injective F[X] E (by rw[h,map_zero]))
  rw[map_add,add_div,div_self ne,<-k]
 have c:P+Q≠0:=by
  intro h;apply j;rw[g,h,map_zero,zero_div]
 let r:=y*(P+Q)*Q^3
 have e:twist a r=twist a (mpol y f):=by
  have d:r=mpol y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[d,tw_add,tw_four,n,mul_zero,add_zero]
 have h:=tw_bound a x r (by rw[e];exact m)
 rw[e] at h
 have p:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1) +
   4*(Q.rootMultiplicity x:ℤ):=by
  have d:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[d,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn c) b) b) b),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn c) b) b),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn c) b),rootMultiplicity_mul (mul_ne_zero yn c),
   g,uo4 x c b]
  omega
 unfold twcost;have l:=mpol_ord yn i x;change ((mpol y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at l;omega
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
structure HPass (g u n y:ℤ):Prop where
 hl : -2<=y
 h0:g=0 -> u%4=0 -> 0<=y
 h1:u%4=0 -> -1<=y
 hs:g=8 -> 0<u -> u%4=1 -> 0<=y
 hn:u=0 -> 0<n -> n-2<=y/\(4<=n -> 3<=y)
def HFlat (g z u n d:ℤ):Prop :=
 u=0 -> 0<n -> z=0 -> g=8 -> 4<=d/\(4<=n -> 12<=d)
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma add_one {f:E}(a:rationalDerivative f≠0):f+1≠0:=by
 intro h;have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _);apply a;rw[e,<- map_one (algebraMap F[X] E),ufU,derivative_one,map_zero]
lemma hpass (x:F)(J e:F[X])(a:J≠0)(i:e≠0)(f:E)(j:f≠0)(d:rationalDerivative f≠0)(g z:ℤ)(o:g=8*(J.rootMultiplicity x:ℤ))(zm:z=8*(e.rootMultiplicity x:ℤ)) :
  let m:=hasseR J e (ratModel f).num (ratModel f).denom
  (m≠0 -> HPass g (ord x f) (ord x (f+1)) (ord x m - |ord x f|)) /\
  (m=0 -> HFlat g z (ord x f) (ord x (f+1)) (2*ord x (rationalDerivative f/f))):=by
 intro m;obtain ⟨pn,qn,cop,ofr,lr,_,nu⟩:=utr f j;have no:=nu (add_one d) x;constructor
 .intro c
  refine ⟨?_,?_,?_,?_,?_⟩
  .exact uAFp x a pn qn cop c
  .intro n h
   exact (u0Q x a pn qn cop c (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  .intro h
   exact (u0Q x a pn qn cop c (Int.dvd_iff_emod_eq_zero.mpr h)).1
  .intro k hp h
   exact uAFq x a pn qn cop c (by omega) hp h
  .intro u0 np
   have b:=u2H x a pn qn cop c u0;rw[u0,abs_zero,sub_zero,no u0];rw[no u0] at np;exact ⟨b.1 (by omega),fun ge=>b.2 (by omega)⟩
 .intro l u0 np z0 k
  obtain ⟨wn,wo⟩:=lr d;have b:=uAzn x a i pn qn cop wn l (by omega) (by omega) u0
  rw[wo x,u0,abs_zero,sub_zero,no u0];rw[no u0] at np;have h2:=b.1 (by omega)
  have h6:=b.2;omega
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
variable {D:ℤ} {j l:ℕ}
end
section
end
section
end
section
variable {D:ℤ} {j l:ℕ}
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTThird60
section UnitTZHNilNew66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTZHNilNew66
section UnitTZH4New66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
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
lemma nz {a:E}(b:rationalDerivative a≠0) : a≠0:=by
 intro c;apply b;exact (uh9 a).mpr ⟨0,by rw[c,zero_pow (by decide)]⟩
lemma uAcw (x:F) {A R:E}(c:A≠0)(d:rationalDerivative A≠0)(a:rationalDerivative R≠0)(l:ℕ)(b:rationalDerivative A=R^(2^l)) :
    ord x A-ord x A%2-(2:ℤ)^l <=
      (2:ℤ)^l*ord x (rationalDerivative R):=by
 have h:=ugV x c d;rw[b,ord_pow x (nz a),Nat.cast_pow,Nat.cast_ofNat] at h;have p:=ugV x (nz a) a
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1<=ord x (rationalDerivative R) by omega)
    (show 0<=(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q;omega
lemma near_bound (x:F) {a f R U:E}(c:a≠0)(d:rationalDerivative f≠0)(j:rationalDerivative R≠0)(l:ℕ)(i:rationalDerivative (a*f)=R^(2^l))(dy:rationalDerivative a=(U^2)^(2^l)) :
    ord x a+ord x (f+1)-(ord x a+ord x (f+1))%2-(2:ℤ)^l <=
      (2:ℤ)^l*ord x (rationalDerivative R):=by
 have e:rationalDerivative (R+U^2)=rationalDerivative R:=by
  rw[ufR,(uh9 (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have b:rationalDerivative (R+U^2)≠0:=by rw[e];exact j
 have g:rationalDerivative (a*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,ufR,i,dy,add_pow_char_pow _ _ 2 l]
 have k:rationalDerivative (a*(f+1))≠0:=by rw[g];exact pow_ne_zero _ (nz b)
 have h:=uAcw x (mul_ne_zero c (add_one d)) k b l g;rw[ord_mul x c (add_one d),e] at h;exact h
lemma rounded {E₀ W z d:ℤ}(f:0<d)(b:2*d∣W-z)(a:z+E₀-E₀%2-d<=W) :
    (0<=E₀ -> 0<=W-z) /\ (E₀<0 -> 2*E₀-2<=W-z):=by
 have h:0<=W-z \/ W-z<= -(2*d):=by
  by_cases c:0<=W-z
  .exact .inl c
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr b)
  exact .inr (by omega)
 rcases h with h|h
 .omega
 have ne:E₀≠0:=by intro e;rw[e] at a;omega
 omega
lemma small_zero (x:F) {A R:E}(d:A≠0)(f:rationalDerivative A≠0)(a:rationalDerivative R≠0)(l:ℕ)(c:rationalDerivative A=R^(2^l))(z:ℤ)(zd:2*(2:ℤ)^l∣z) :
    let m:=ord x A-z;let y:=(2:ℤ)^l*ord x (rationalDerivative R)-ord x A
    (0<=m -> -m<=y) /\ (m<0 -> m-2<=y):=by
 dsimp only;have j:=uAcw x d f a l c;have i:2∣z:=dvd_trans (dvd_mul_right _ _) zd;have b:(ord x A-z)%2=ord x A%2:=by omega
 have ds:2∣ord x (rationalDerivative R):=by
  have g:rationalOdd R≠0:=by intro h;apply a;rw[rationalDerivative,h,zero_pow (by decide)]
  rw[rationalDerivative,ord_pow x g,Nat.cast_ofNat];exact dvd_mul_right _ _
 have e:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (rationalDerivative R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ ds
 have h:=rounded (E₀:=ord x A-z) (by positivity) (dvd_sub e zd) (by rw[b];omega)
 omega
lemma sum_power [IsAlgClosed F] {A R:E}(b:A≠0)(c:rationalDerivative A≠0)(a:rationalDerivative R≠0)(l:ℕ)(f:rationalDerivative A=R^(2^l))(S:Finset F)(e:terminalSupport (rationalDerivative R) ⊆ S)(d:terminalSupport A ⊆ S) :
    (∑x∈S,((2:ℤ)^l*ord x (rationalDerivative R)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ucW _ _ e,ucW _ _ d];have h:=utG b c;have g:=utG (nz a) a;rw[ufz c b,f,udA (nz a),Nat.cast_pow,Nat.cast_ofNat] at h;rw[ufz a (nz a)] at g
 have k:=mul_le_mul_of_nonneg_left (show spatialDegree (rationalDerivative R)<=spatialDegree R by omega)
  (show 0<=(2:ℤ)^l by positivity)
 omega
lemma sum_first [IsAlgClosed F] {A:E}(a:A≠0)(b:rationalDerivative A≠0)(S:Finset F)(d:terminalSupport (rationalDerivative A) ⊆ S)(c:terminalSupport A ⊆ S) :
    (∑x∈S,(ord x (rationalDerivative A)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,ucW _ _ d,ucW _ _ c];have h:=utG a b;rw[ufz b a] at h;omega
end
end ProximityPrize.SubmissionBinaryLower.T60.u3X
end UnitTDeep66
