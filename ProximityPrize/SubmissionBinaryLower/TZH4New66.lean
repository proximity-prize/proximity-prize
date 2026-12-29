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
structure EFrame (strong:Bool) (j l:ℕ) (i b v k r e w g a z u n D:ℤ):Prop where
 st:ugh.Site i b v k r e w
 an:0<=a
 zn:0<=z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo : -(u%2)<=D
 cases :
  let h:=(2:ℤ)^l
  let d:=h*D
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
private theorem uCTx {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:rationalDerivative B≠0)
  (ne:B+1≠0) (unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[ord_div x dB Bn,unit,sub_zero,<- d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem rho_near (data:A.TerminalData B r) (x:L) {f:EL}
  (df:rationalDerivative f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (hS:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0 /\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond <=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[<- uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[<- uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hunit:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at hunit
 exact ⟨hunit.2,h1,hm⟩
theorem flex_frame (strong:Bool) (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j1:l+1<=j) (jj:2<=j) (val:strong=true -> l+2<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  EFrame strong j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 let Kx:=n.determinantRoot
 let rX:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let h:ℤ:=((2^l:ℕ):ℤ)
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=ord x (rationalDerivative f/f)
 have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have hh:0<h:=by dsimp[h]; positivity
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hord:=rho_order data x m pr
 rw[hf,ord_pow x fn] at hord
 change h*ord x f=n.secondDenominator+Kx-rX+w at hord
 have lo : -(ord x f % 2)<=d:=uAPy x fn df
 have hoG:=uk9 j J Jn x
 have hoD:=uk9 j e en x
 dsimp only at hoG hoD
 rw[<- gPow] at hoG
 rw[<- dPow] at hoD
 have gdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hoG.2.1
 have zdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hoD.2.1
 have gdivInt:(2:ℤ)^j∣n.secondNumerator:=by rw[<- hH]; exact gdiv
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have sI:=u6G data input atSite pr
 have hS:=sI.so
 rw[ai,av]
 change EFrame strong j l kind.lowAllowance (uem D x) kind.threeCredit Kx rX
   n.finalSource w n.secondNumerator n.leading n.secondDenominator (ord x f) (ord x (f+1)) d
 refine ⟨sI,pr.leading_nonneg,pr.second_denominator_nonneg,gdivInt,by rw[<-hH];exact zdiv,
  by rw[<-he];exact hord,lo,?_⟩
 dsimp only
 rw[<-he]
 by_cases g0:n.secondNumerator=0
 .obtain ⟨_,_,_,hw,hneg,hthree⟩:=ul6 pr g0
  exact Or.inl ⟨g0,hw,hneg,hthree,ugh.uAR7 hh (h2.trans zdiv)
    (by linarith only[hord]) lo⟩
 have gpos:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
 have ve (hv:kind.threeCredit=1):n.finalSource=1:=by
  have nd:∀ k:TerminalSiteKind,k.threeCredit=1 -> k.isNode=1:=by
   intro k; cases k<;>decide
  rw[pr.originY1 (nd kind hv),ite_eq_left gpos]
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with a | a
  .exact (g0 a).elim
  .exact a
 have hG4 (st:strong=true):4*h<=n.secondNumerator:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,<-pow_add,add_comm]
   exact pow_dvd_pow _ (val st)
  exact Int.le_of_dvd gpos (h4.trans gdiv)
 have G8:4<=n.secondNumerator:=by
  have:=Int.le_of_dvd gpos ((pow_dvd_pow (2:ℤ) jj).trans gdivInt)
  exact this
 refine Or.inr ⟨G8,hz,ve,?_⟩
 by_cases far:n.secondNumerator <= rX /\
   (2*n.secondNumerator<=w+rX\/2*n.secondNumerator-kind.lowAllowance<=rX)
 .have wu:w<=2*rX+kind.lowAllowance:=by
   by_cases wr:w <= rX
   .have:=sI.ii
    omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr G8 (lt_of_not_ge wr)
   .obtain ⟨_,_,cap,_⟩:=main
    have:=sI.vn
    unfold w rX at *
    omega
   .obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  have wide:5*n.secondNumerator<=4*rX\/2*n.secondNumerator<= w+rX:=by
   rcases far.2 with h1|h2
   .exact Or.inr h1
   .have:=sI.iv
    have:=sI.vn
    exact Or.inl (by omega)
  have shape:w<=rX+kind.lowAllowance\/w=2*n.secondNumerator+n.leading-rX:=by
   by_cases lt:w<=rX+kind.lowAllowance
   .exact Or.inl lt
   have wr:rX<w:=by have:=sI.ii; omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr G8 wr
   .exact Or.inr main.1
   .obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  exact Or.inl ⟨far.1,far.2,wide,shape,wu⟩
 right
 have far0:rX<2*n.secondNumerator-kind.lowAllowance:=by
  by_contra! h
  have:=sI.iv
  have:=sI.vn
  exact far ⟨by omega,Or.inr h⟩
 have far1 (hwr:w<= rX):w+rX<2*n.secondNumerator:=by
  by_contra! h
  exact far ⟨by omega,Or.inl h⟩
 have near (hC:n.crossPolynomial<n.secondNumerator)
   (hF:0<n.leading+2*n.secondNumerator-w-rX)
   (wBound:strong=true -> Kx=rX-w -> rX+kind.lowAllowance<n.secondNumerator -> w-n.secondNumerator+h<=kind.lowAllowance) :
   Kx=rX-w/\cond strong (n.secondNumerator-h*d<=rX+kind.lowAllowance) (ord x (f+1)-ord x (f+1)%2<=d) /\
    (kind.threeCredit=1 -> 2<=rX)/\ord x f=0/\0<ord x (f+1) /\
    (n.leading+2*n.secondNumerator-w-rX<=h*ord x (f+1) \/
     2*n.secondNumerator-rX-kind.lowAllowance<=2*(h*ord x (f+1))):=by
  obtain ⟨_,_,_,hLS,hthree⟩:=ukb pr gpos hC
  obtain ⟨unit,h1,hn⟩:=rho_near data x df hf pr hz hF hLS
  have hK:Kx=rX-w:=by rw[unit,hz,mul_zero,zero_add] at hord; omega
  have hlog:=uCTx x fn df h1 unit
  have hc:2*n.crossPolynomial <= rX+kind.lowAllowance:=by
   have hp:=(uod pr).1
   have hl:=pr.uiX
   linarith only[hp,hl]
  have hlog':=mul_le_mul_of_nonneg_left hlog hh.le
  refine ⟨hK,?_,hthree,unit,?_,?_⟩
  .cases st:strong
   .exact hlog
   by_cases easy:n.secondNumerator<=rX+kind.lowAllowance
   .have nonneg:0<=d:=by rw[unit] at lo;omega
    have :=mul_nonneg hh.le nonneg
    exact (sub_le_self _ this).trans easy
   exact ugh.uAVj hh (h2.trans gdiv) hc pr.cross_polynomial_nonneg
     pr.first_denominator_nonneg pr.leading_nonneg (wBound st hK (lt_of_not_ge easy)) hlog' hn
  .by_contra! hp
   exact (not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hp))
  rcases min_le_iff.mp hn with ha|hb
  .exact Or.inl ha
  .right
   have fd:=pr.first_denominator_nonneg
   unfold TerminalPointNumbers.logSecond at hb
   linarith only[fd,hb,hc]
 by_cases hwr:w <= rX
 .have hC:n.crossPolynomial<n.secondNumerator:=by
   by_contra! hc
   have hb:=(unb pr gpos hc).2.1
   linarith only[hb,far0,sI.iv,sI.vn,G8]
  left
  apply near hC
  .linarith only[pr.leading_nonneg,far1 hwr]
  .intro st hK small
   linarith only[hS,hK,sI.vn,sI.bn,sI.ii,hG4 st,small,hh]
 .obtain ⟨hC,_,_,_,main | corner⟩:=uAnQ pr G8 (lt_of_not_ge hwr)
  .obtain ⟨we,_,wu,_,pay,_⟩:=main
   exact Or.inr ⟨we,wu,pay,fun v => ((uod pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  .obtain ⟨i1,_,ww,_,rr,hF,_⟩:=corner
   left
   exact near hC hF (by intro st _ _; linarith only[ww,rr,hG4 st,G8,i1])
theorem at_frame (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j2:l+2<=j) (hl:l+3<=j\/l<=1)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  Frame j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 exact flex_frame true data input j l (by omega) (by omega) (fun _ => j2)
  J e Jn en gPow dPow f df hf x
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
noncomputable def twist (a:F) (p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma tw_mul (a:F) (p q:F[X]) :
  twist a (p*q)=p*twist a q+p.derivative*q.derivative+twist a p*q:=by
 unfold twist
 rw[hasseDeriv_mul,derivative_mul]
 have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma tw_add (a:F) (p q:F[X]):twist a (p+q)=twist a p+twist a q:=by
 unfold twist
 rw[map_add,map_add,mul_add]
 ring
lemma tw_four (a:F) (p q:F[X]):twist a (p^4*q)=p^4*twist a q:=by
 have h1:(p^4).derivative=0:=by
  rw[<-hasseDeriv_one]
  exact unl 2 1 (by decide) p
 have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero]
lemma tw_sq (a x:F) (p:F[X]) :
  twist a ((X-C x)^2*p)=(X-C x)^2*twist a p+p:=by
 have h1:((X-C x)^2).derivative=0:=by
  rw[<- hasseDeriv_one]
  exact unl 1 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^2)=1:=by
  have hh:=uw0 1 (X-C x:F[X])
  simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using hh
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero,one_mul]
lemma tw_Y (a:F) (p q:F[X]):twist (a^2) (alphaY (C a) p q)=0:=by
 have h0:twist (a^2) (p^4)=0:=by
  unfold twist
  have h1:(p^4).derivative=0:=by
   rw[<- hasseDeriv_one]
   exact unl 2 1 (by decide) p
  have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
  rw[h1,h2,mul_zero,add_zero]
 have h1:hasseDeriv 2 (X:F[X])=0 :=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have h2:twist (a^2) (X^2)=1:=by
  have hd:((X:F[X])^2).derivative=0:=by
   rw[<-hasseDeriv_one]
   exact unl 1 1 (by decide) _
  have hh:=uw0 1 (X:F[X])
  rw[twist,hd,mul_zero,add_zero]
  simpa only [mul_one,hasseDeriv_one,derivative_X,one_pow] using hh
 have h3:twist (a^2) (C (a^2))=0:=by
  rw[twist,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[alphaY,tw_add,h0,tw_four,tw_add,<-map_pow,tw_mul,h3,derivative_C,h2]
 simp only[twist,h1,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma tw_bound (a x:F) (p:F[X]) (h:twist a p≠0) :
  4*(p.rootMultiplicity x/4)<=(twist a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p :=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain ⟨u,hu⟩:=d
 apply (le_rootMultiplicity_iff h).mpr
 change (X-C x)^(4*n)∣twist a p
 rw[hu,mul_comm 4 n,pow_mul,tw_four]
 exact dvd_mul_right _ _
lemma tw_sharp (a x:F) (p:F[X]) (h:2<=p.rootMultiplicity x % 4) (pn:p≠0) :
  twist a p≠0/\p.rootMultiplicity x<=(twist a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4
 let j:=p.rootMultiplicity x % 4-2
 let z:=X-C x
 have he:p.rootMultiplicity x=4*n+2+j:=by unfold n j; omega
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have eq:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[<- pow_mul,mul_comm n,<- mul_assoc,<- mul_assoc,<- pow_add,<- pow_add,<-he]; exact hu
 have de:twist a p=(z^n)^4*(z^2*twist a (z^j*u)+z^j*u):=by
  rw[eq,tw_four,tw_sq]
 have hz:z≠0:=X_sub_C_ne_zero x
 have nh:twist a p≠0:=by
  rw[de]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) ?_
  intro ht
  have dd:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right ht]
   exact dvd_neg.mpr (dvd_mul_right _ _)
  have dh:z^(4*n+2+2)∣p:=by
   rw[eq,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul]
   exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dd)
  have hbig:=(le_rootMultiplicity_iff pn).mpr dh
  unfold j at he
  omega
 refine ⟨nh,?_⟩
 have dj:z^j∣z^2*twist a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have dd:z^(4*n+j)∣twist a p:=by
  rw[de,pow_add,mul_comm 4 n,pow_mul]
  exact mul_dvd_mul_left _ dj
 have:=(le_rootMultiplicity_iff nh).mpr dd
 omega
lemma tw_sum [IsAlgClosed F] (a:F) (p:F[X]) (S:Finset F)
  (sub:p.roots.toFinset ⊆ S) :
  ∑ x∈S,(((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)<=0:=by
 rw[Finset.sum_sub_distrib,<-Nat.cast_sum,<-Nat.cast_sum,
  ujo p S sub,sub_nonpos,Int.ofNat_le]
 apply (uj9 _ S).trans
 apply (natDegree_add_le _ _).trans
 refine max_le (natDegree_hasseDeriv_le _ _) ?_
 apply (natDegree_mul_le.trans ?_)
 rw[natDegree_C,zero_add]
 exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
variable [PerfectRing F 2]
noncomputable def mpol (y:F[X]) (f:E):F[X] :=
 y*(ratModel f).num*(ratModel f).denom^3
lemma mpol_ne {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0):mpol y f≠0 :=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def twcost (a:F) (p:F[X]) (x:F):ℤ :=
 ((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma mpol_ord {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x:F) :
  ((mpol y f).rootMultiplicity x:ℤ) =
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have pn:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have hm:mpol y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x) +
   4*(Q.rootMultiplicity x:ℤ)
 rw[hm,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn pn) qn),rootMultiplicity_mul (mul_ne_zero yn pn)]
 omega
lemma tw_local {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x a:F) :
  let p:=mpol y f
  let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (twist a p=0 -> m<=1) /\
  (twist a p≠0 -> -2<=twcost a p x /\ -m<=twcost a p x):=by
 intro p m
 have hm:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[mpol_ord yn fn];omega
 have hs:=fun h => tw_sharp a x p h (mpol_ne yn fn)
 constructor
 .intro hz
  by_contra! ng
  exact (hs (by omega)).1 hz
 intro hn
 unfold twcost
 have hb:=tw_bound a x p hn
 by_cases h:2<=p.rootMultiplicity x % 4
 .have:=(hs h).2
  omega
 omega
lemma tw_near {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (fp:f+1≠0)
  (x a:F) (hu:ord x f=0) (ty:twist a y=0) (nz:twist a (mpol y f)≠0) :
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4) <=
   y.rootMultiplicity x+twcost a (mpol y f) x:=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have eq:f+1=ι (P+Q)/ι Q:=by
  have fr:f=ι P/ι Q:=by
   apply ratModel.injective
   rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
   exact (ratModel f).num_div_denom.symm
  have ne:ι Q≠0:=by
   intro h;exact qn (IsFractionRing.injective F[X] E (by rw[h,map_zero]))
  rw[map_add,add_div,div_self ne,<-fr]
 have nn:P+Q≠0:=by
  intro h;apply fp;rw[eq,h,map_zero,zero_div]
 let r:=y*(P+Q)*Q^3
 have eq':twist a r=twist a (mpol y f):=by
  have hr:r=mpol y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[hr,tw_add,tw_four,ty,mul_zero,add_zero]
 have h:=tw_bound a x r (by rw[eq'];exact nz)
 rw[eq'] at h
 have rm:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1) +
   4*(Q.rootMultiplicity x:ℤ):=by
  have hr:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[hr,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn nn) qn),rootMultiplicity_mul (mul_ne_zero yn nn),
   eq,uo4 x nn qn]
  omega
 unfold twcost
 have ho:=mpol_ord yn fn x
 change ((mpol y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at ho
 omega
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
lemma add_one {f:E} (df:rationalDerivative f≠0):f+1≠0:=by
 intro h
 have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 apply df
 rw[e,<- map_one (algebraMap F[X] E),ufU,derivative_one,map_zero]
theorem hpass (x:F) (J e:F[X]) (Jn:J≠0) (en:e≠0)
   (f:E) (fn:f≠0) (df:rationalDerivative f≠0)
   (g z:ℤ) (gm:g=8*(J.rootMultiplicity x:ℤ)) (zm:z=8*(e.rootMultiplicity x:ℤ)) :
  let m:=hasseR J e (ratModel f).num (ratModel f).denom
  (m≠0 -> HPass g (ord x f) (ord x (f+1)) (ord x m - |ord x f|)) /\
  (m=0 -> HFlat g z (ord x f) (ord x (f+1)) (2*ord x (rationalDerivative f/f))):=by
 intro m
 obtain ⟨pn,qn,cop,ofr,lr,_,nu⟩:=utr f fn
 have no:=nu (add_one df) x
 constructor
 .intro nz
  refine ⟨?_,?_,?_,?_,?_⟩
  .exact uAFp x Jn pn qn cop nz
  .intro g0 h
   exact (u0Q x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  .intro h
   exact (u0Q x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).1
  .intro g8 hp h
   exact uAFq x Jn pn qn cop nz (by omega) hp h
  .intro u0 np
   have hn:=u2H x Jn pn qn cop nz u0
   rw[u0,abs_zero,sub_zero,no u0]
   rw[no u0] at np
   exact ⟨hn.1 (by omega),fun ge => hn.2 (by omega)⟩
 .intro hz u0 np z0 g8
  obtain ⟨wn,wo⟩:=lr df
  have hn:=uAzn x Jn en pn qn cop wn hz (by omega) (by omega) u0
  rw[wo x,u0,abs_zero,sub_zero,no u0]
  rw[no u0] at np
  have h2:=hn.1 (by omega)
  have h6:=hn.2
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
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma nz {a:E} (da:rationalDerivative a≠0) : a≠0 := by
 intro eq
 apply da
 exact (uh9 a).mpr ⟨0,by rw[eq,zero_pow (by decide)]⟩
lemma uAcw (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l)) :
    ord x A-ord x A%2-(2:ℤ)^l <=
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have h:=ugV x An dA
 rw[form,ord_pow x (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 have p:=ugV x (nz dR) dR
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1<=ord x (rationalDerivative R) by omega)
    (show 0<=(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q
 omega
lemma near_bound (x:F) {y₀ f R U:E} (Yn:y₀≠0) (df:rationalDerivative f≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative (y₀*f)=R^(2^l))
    (dy:rationalDerivative y₀=(U^2)^(2^l)) :
    ord x y₀+ord x (f+1)-(ord x y₀+ord x (f+1))%2-(2:ℤ)^l <=
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have dx:rationalDerivative (R+U^2)=rationalDerivative R:=by
  rw[ufR,(uh9 (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have dxn:rationalDerivative (R+U^2)≠0:=by rw[dx];exact dR
 have eq:rationalDerivative (y₀*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,ufR,form,dy,add_pow_char_pow _ _ 2 l]
 have de:rationalDerivative (y₀*(f+1))≠0:=by rw[eq]; exact pow_ne_zero _ (nz dxn)
 have h:=uAcw x (mul_ne_zero Yn (add_one df)) de dxn l eq
 rw[ord_mul x Yn (add_one df),dx] at h
 exact h
lemma rounded {E₀ W z d:ℤ} (dp:0<d) (dv:2*d∣W-z)
    (low:z+E₀-E₀%2-d<=W) :
    (0<=E₀ -> 0<=W-z) /\ (E₀<0 -> 2*E₀-2<=W-z) := by
 have h:0<=W-z \/ W-z<= -(2*d):=by
  by_cases hn:0<=W-z
  .exact .inl hn
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr dv)
  exact .inr (by omega)
 rcases h with h|h
 .omega
 have ne:E₀≠0:=by intro e;rw[e] at low;omega
 omega
lemma small_zero (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (z:ℤ) (zd:2*(2:ℤ)^l∣z) :
    let m:=ord x A-z
    let y:=(2:ℤ)^l*ord x (rationalDerivative R)-ord x A
    (0<=m -> -m<=y) /\ (m<0 -> m-2<=y) := by
 dsimp only
 have d0:=uAcw x An dA dR l form
 have even:2∣z:=dvd_trans (dvd_mul_right _ _) zd
 have parity:(ord x A-z)%2=ord x A%2:=by omega
 have ds:2∣ord x (rationalDerivative R):=by
  have rn:rationalOdd R≠0:=by intro h;apply dR;rw[rationalDerivative,h,zero_pow (by decide)]
  rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
 have d1:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (rationalDerivative R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ ds
 have h:=rounded (E₀:=ord x A-z) (by positivity) (dvd_sub d1 zd) (by rw[parity];omega)
 omega
lemma sum_power [IsAlgClosed F] {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (S:Finset F) (cover:terminalSupport (rationalDerivative R) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,((2:ℤ)^l*ord x (rationalDerivative R)-ord x A))<=0 := by
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ucW _ _ cover,ucW _ _ cover']
 have h:=utG An dA
 have h':=utG (nz dR) dR
 rw[ufz dA An,form,udA (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 rw[ufz dR (nz dR)] at h'
 have k:=mul_le_mul_of_nonneg_left (show spatialDegree (rationalDerivative R)<=spatialDegree R by omega)
  (show 0<=(2:ℤ)^l by positivity)
 omega
lemma sum_first [IsAlgClosed F] {A:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (S:Finset F) (cover:terminalSupport (rationalDerivative A) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,(ord x (rationalDerivative A)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,ucW _ _ cover,ucW _ _ cover']
 have h:=utG An dA
 rw[ufz dA An] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60.u3X
end UnitTDeep66
