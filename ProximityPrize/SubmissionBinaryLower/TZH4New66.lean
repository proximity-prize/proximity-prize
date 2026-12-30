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
structure Bc3 (AA0:Bool) (j l:ℕ) (i b v k r e w g a z u n D:ℤ):Prop where
 st:ugh.YC i b v k r e w
 an:0<=a
 zn:0<=z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo: -(u%2)<=D
 cases:
  let h:=(2:ℤ)^l
  let d:=h*D
  (g=0/\w<=r+i/\(w<0 -> -w<=k)/\(v=1 ->2<=r/\w<=0/\(w<0 ->1-w<=k))/\
    (-(k-r+w)<=d\/k-r+w<=d)) \/
  (4<=g/\z=0/\(v=1 ->e=1)/\
   ((g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\
      (w<=r+i\/w=2*g+a-r)/\w<=2*r+i) \/
    (k=r-w/\cond AA0 (g-d<=r+i) (n-n%2<=D)/\(v=1 ->2<=r)/\u=0/\0<n/\
      (a+2*g-w-r<=h*n\/2*g-r-i<=2*(h*n))) \/
    (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2/\(v=1 ->a=1))))
abbrev Frame:=Bc3 true
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
private theorem K9 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:Ou B≠0)
  (ne:B+1≠0) (unit:ord x B=0):
  ord x (B+1)-ord x (B+1) % 2<=ord x (Ou B/B):=by
 have d:Ou (B+1)=Ou B:=by
  rw[ufR,<-map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[AOi x dB Bn,unit,sub_zero,<-d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem K7 (data:A.AFC B r) (x:L) {f:EL}
  (df:Ou f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).kU=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
   ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
   (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
  (hS:0<(data.pointNumbers x m).BQj):
  let n:=data.pointNumbers x m
  ord x f=0/\f+1≠0/\
   min (n.leading+2*n.Np-(n.Np-n.W4)-
     (2*n.Xq+n.RE)) n.BQj<=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (A6U data)≠0:=AWI
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (AXR B.ASI)
   (mul_ne_zero (pow_ne_zero _ (AXR (C_ne_zero.mpr A.AoP))) (AXR D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (B04 A B)≠0:=AWI
  (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have es:ext (A6U data)+ext (B04 A B)≠0:=by
  rw[<-uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[<-uwA data,hp,Vj x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (A6U data))=n.kU+n.leading+
  2*(n.Np-3*n.Xq)+n.Akp-2*n.BmC-n.RE at oa
 change ord x (ext (B04 A B))=n.BQj at ob
 have oa':ord x (ext (A6U data))=n.leading+2*n.Np-
   (n.Np-n.W4)-(2*n.Xq+n.RE):=by
  linarith only[oa,hz,pr.CNO,pr.BTx,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have AVb:=lt_min hF hS
  have AGG:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt AVb) (hm.trans (mul_nonpos_of_nonneg_of_nonpos AGG.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have CRy:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at CRy
 exact ⟨CRy.2,h1,hm⟩
theorem DPG (AA0:Bool) (data:A.AFC B r) (input:AaX A r)
  (j l:ℕ) (j1:l+1<=j) (jj:2<=j) (val:AA0=true ->l+2<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^l)) (x:L):
  Bc3 AA0 j l (oM D x) (uem D x) (udQ D x)
   (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B)))
   (ord x (ext (A.AHp B))) (ord x (ext (KT (A.WT B)))-ord x (ext R))
   (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (D.gj 2))))
   (ord x (ext (KT B.den))) (ord x f) (ord x (f+1)) (ord x (Ou f/f)):=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 obtain ⟨_,ai,av⟩:=AGx.site_values
 let n:=data.pointNumbers x m
 change AIk kind n at pr
 let Kx:=n.tE
 let rX:=2*n.Xq+n.RE
 let w:=n.Np-n.W4
 let h:ℤ:=((2^l:ℕ):ℤ)
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=ord x (Ou f/f)
 have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have hh:0<h:=by dsimp[h];positivity
 have fn:f≠0:=by
  intro z
  exact CW2 data (by rw[hf,z,zero_pow (by positivity)])
 have AdN:=EqF data x m pr
 rw[hf,Vj x fn] at AdN
 change h*ord x f=n.kU+Kx-rX+w at AdN
 have lo: -(ord x f % 2)<=d:=HCj x fn df
 have hoG:=uk9 j J Jn x
 have hoD:=uk9 j e en x
 dsimp only at hoG hoD
 rw[<-lB] at hoG
 rw[<-Zm] at hoD
 have Dro:H∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hoG.2.1
 have K5:H∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hoD.2.1
 have K3:(2:ℤ)^j∣n.Np:=by rw[<-hH];exact Dro
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have sI:=u6G data input AGx pr
 have hS:=sI.so
 rw[ai,av]
 change Bc3 AA0 j l kind.lowAllowance (uem D x) kind.threeCredit Kx rX
   n.RE w n.Np n.leading n.kU (ord x f) (ord x (f+1)) d
 refine ⟨sI,pr.BL8,pr.BFv,K3,by rw[<-hH];exact K5,
  by rw[<-he];exact AdN,lo,?_⟩
 dsimp only
 rw[<-he]
 by_cases g0:n.Np=0
 .obtain ⟨_,_,_,hw,Aum,EH4⟩:=ul6 pr g0
  exact Or.inl ⟨g0,hw,Aum,EH4,ugh.H9v hh (h2.trans K5)
    (by linarith only[AdN]) lo⟩
 have gpos:0<n.Np:=lt_of_le_of_ne pr.Awx (Ne.symm g0)
 have ve (hv:kind.threeCredit=1):n.RE=1:=by
  have nd:∀ k:ZR,k.threeCredit=1 ->k.isNode=1:=by
   intro k;cases k<;>decide
  rw[pr.BO2 (nd kind hv),ite_eq_left gpos]
 have hz:n.kU=0:=by
  rcases pr.A3N with a | a
  .exact (g0 a).elim
  .exact a
 have hG4 (st:AA0=true):4*h<=n.Np:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,<-pow_add,add_comm]
   exact pow_dvd_pow _ (val st)
  exact Int.le_of_dvd gpos (h4.trans Dro)
 have G8:4<=n.Np:=by
  have:=Int.le_of_dvd gpos ((pow_dvd_pow (2:ℤ) jj).trans K3)
  exact this
 refine Or.inr ⟨G8,hz,ve,?_⟩
 by_cases X4:n.Np<=rX/\
   (2*n.Np<=w+rX\/2*n.Np-kind.lowAllowance<=rX)
 .have wu:w<=2*rX+kind.lowAllowance:=by
   by_cases wr:w<=rX
   .have:=sI.ii
    omega
   obtain ⟨_,_,_,_,main | A0z⟩:=Jsb pr G8 (lt_of_not_ge wr)
   .obtain ⟨_,_,Kw,_⟩:=main
    have:=sI.vn
    unfold w rX at*
    omega
   .obtain ⟨one,_,eq,_⟩:=A0z
    unfold w rX at*
    omega
  have Yw:5*n.Np<=4*rX\/2*n.Np<=w+rX:=by
   rcases X4.2 with h1|h2
   .exact Or.inr h1
   .have:=sI.iv
    have:=sI.vn
    exact Or.inl (by omega)
  have shape:w<=rX+kind.lowAllowance\/w=2*n.Np+n.leading-rX:=by
   by_cases lt:w<=rX+kind.lowAllowance
   .exact Or.inl lt
   have wr:rX<w:=by have:=sI.ii;omega
   obtain ⟨_,_,_,_,main | A0z⟩:=Jsb pr G8 wr
   .exact Or.inr main.1
   .obtain ⟨one,_,eq,_⟩:=A0z
    unfold w rX at*
    omega
  exact Or.inl ⟨X4.1,X4.2,Yw,shape,wu⟩
 right
 have Ed1:rX<2*n.Np-kind.lowAllowance:=by
  by_contra! h
  have:=sI.iv
  have:=sI.vn
  exact X4 ⟨by omega,Or.inr h⟩
 have EMp (hwr:w<=rX):w+rX<2*n.Np:=by
  by_contra! h
  exact X4 ⟨by omega,Or.inl h⟩
 have Wu (hC:n.ABa<n.Np)
   (hF:0<n.leading+2*n.Np-w-rX)
   (Inh:AA0=true ->Kx=rX-w ->rX+kind.lowAllowance<n.Np ->w-n.Np+h<=kind.lowAllowance):
   Kx=rX-w/\cond AA0 (n.Np-h*d<=rX+kind.lowAllowance) (ord x (f+1)-ord x (f+1)%2<=d)/\
    (kind.threeCredit=1 ->2<=rX)/\ord x f=0/\0<ord x (f+1)/\
    (n.leading+2*n.Np-w-rX<=h*ord x (f+1) \/
     2*n.Np-rX-kind.lowAllowance<=2*(h*ord x (f+1))):=by
  obtain ⟨_,_,_,hLS,EH4⟩:=ukb pr gpos hC
  obtain ⟨unit,h1,hn⟩:=K7 data x df hf pr hz hF hLS
  have hK:Kx=rX-w:=by rw[unit,hz,mul_zero,zero_add] at AdN;omega
  have K4:=K9 x fn df h1 unit
  have hc:2*n.ABa<=rX+kind.lowAllowance:=by
   have hp:=(uod pr).1
   have hl:=pr.uiX
   linarith only[hp,hl]
  have K8:=mul_le_mul_of_nonneg_left K4 hh.le
  refine ⟨hK,?_,EH4,unit,?_,?_⟩
  .cases st:AA0
   .exact K4
   by_cases BKK:n.Np<=rX+kind.lowAllowance
   .have nonneg:0<=d:=by rw[unit] at lo;omega
    have:=mul_nonneg hh.le nonneg
    exact (sub_le_self _ this).trans BKK
   exact ugh.ICu hh (h2.trans Dro) hc pr.A1b
     pr.AmB pr.BL8 (Inh st hK (lt_of_not_ge BKK)) K8 hn
  .by_contra! hp
   exact (not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hp))
  rcases min_le_iff.mp hn with ha|hb
  .exact Or.inl ha
  .right
   have fd:=pr.AmB
   unfold lI.BQj at hb
   linarith only[fd,hb,hc]
 by_cases hwr:w<=rX
 .have hC:n.ABa<n.Np:=by
   by_contra! hc
   have hb:=(unb pr gpos hc).2.1
   linarith only[hb,Ed1,sI.iv,sI.vn,G8]
  left
  apply Wu hC
  .linarith only[pr.BL8,EMp hwr]
  .intro st hK small
   linarith only[hS,hK,sI.vn,sI.bn,sI.ii,hG4 st,small,hh]
 .obtain ⟨hC,_,_,_,main | A0z⟩:=Jsb pr G8 (lt_of_not_ge hwr)
  .obtain ⟨we,_,wu,_,KX,_⟩:=main
   exact Or.inr ⟨we,wu,KX,fun v=>((uod pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  .obtain ⟨i1,_,ww,_,rr,hF,_⟩:=A0z
   left
   exact Wu hC hF (by intro st _ _;linarith only[ww,rr,hG4 st,G8,i1])
theorem CWZ (data:A.AFC B r) (input:AaX A r)
  (j l:ℕ) (j2:l+2<=j) (hl:l+3<=j\/l<=1)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^l)) (x:L):
  Frame j l (oM D x) (uem D x) (udQ D x)
   (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B)))
   (ord x (ext (A.AHp B))) (ord x (ext (KT (A.WT B)))-ord x (ext R))
   (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (D.gj 2))))
   (ord x (ext (KT B.den))) (ord x f) (ord x (f+1)) (ord x (Ou f/f)):=by
 exact DPG true data input j l (by omega) (by omega) (fun _=>j2)
  J e Jn en lB Zm f df hf x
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
noncomputable def ASe (a:F) (p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma GZR (a:F) (p q:F[X]):
  ASe a (p*q)=p*ASe a q+p.derivative*q.derivative+ASe a p*q:=by
 unfold ASe
 rw[hasseDeriv_mul,derivative_mul]
 have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma GZQ (a:F) (p q:F[X]):ASe a (p+q)=ASe a p+ASe a q:=by
 unfold ASe
 rw[map_add,map_add,mul_add]
 ring
lemma EXq (a:F) (p q:F[X]):ASe a (p^4*q)=p^4*ASe a q:=by
 have h1:(p^4).derivative=0:=by
  rw[<-hasseDeriv_one]
  exact unl 2 1 (by decide) p
 have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
 rw[GZR]
 simp only[ASe,h1,h2,zero_mul,mul_zero,add_zero]
lemma Pe9 (a x:F) (p:F[X]):
  ASe a ((X-C x)^2*p)=(X-C x)^2*ASe a p+p:=by
 have h1:((X-C x)^2).derivative=0:=by
  rw[<-hasseDeriv_one]
  exact unl 1 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^2)=1:=by
  have hh:=uw0 1 (X-C x:F[X])
  simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using hh
 rw[GZR]
 simp only[ASe,h1,h2,zero_mul,mul_zero,add_zero,one_mul]
lemma G0e (a:F) (p q:F[X]):ASe (a^2) (ACN (C a) p q)=0:=by
 have h0:ASe (a^2) (p^4)=0:=by
  unfold ASe
  have h1:(p^4).derivative=0:=by
   rw[<-hasseDeriv_one]
   exact unl 2 1 (by decide) p
  have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
  rw[h1,h2,mul_zero,add_zero]
 have h1:hasseDeriv 2 (X:F[X])=0:=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have h2:ASe (a^2) (X^2)=1:=by
  have hd:((X:F[X])^2).derivative=0:=by
   rw[<-hasseDeriv_one]
   exact unl 1 1 (by decide) _
  have hh:=uw0 1 (X:F[X])
  rw[ASe,hd,mul_zero,add_zero]
  simpa only [mul_one,hasseDeriv_one,derivative_X,one_pow] using hh
 have h3:ASe (a^2) (C (a^2))=0:=by
  rw[ASe,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[ACN,GZQ,h0,EXq,GZQ,<-map_pow,GZR,h3,derivative_C,h2]
 simp only[ASe,h1,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma LK7 (a x:F) (p:F[X]) (h:ASe a p≠0):
  4*(p.rootMultiplicity x/4)<=(ASe a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p:=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain ⟨u,hu⟩:=d
 apply (le_rootMultiplicity_iff h).mpr
 change (X-C x)^(4*n)∣ASe a p
 rw[hu,mul_comm 4 n,pow_mul,EXq]
 exact dvd_mul_right _ _
lemma LK8 (a x:F) (p:F[X]) (h:2<=p.rootMultiplicity x % 4) (pn:p≠0):
  ASe a p≠0/\p.rootMultiplicity x<=(ASe a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4
 let j:=p.rootMultiplicity x % 4-2
 let z:=X-C x
 have he:p.rootMultiplicity x=4*n+2+j:=by unfold n j;omega
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have eq:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[<-pow_mul,mul_comm n,<-mul_assoc,<-mul_assoc,<-pow_add,<-pow_add,<-he];exact hu
 have de:ASe a p=(z^n)^4*(z^2*ASe a (z^j*u)+z^j*u):=by
  rw[eq,EXq,Pe9]
 have hz:z≠0:=X_sub_C_ne_zero x
 have nh:ASe a p≠0:=by
  rw[de]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) ?_
  intro ht
  have dd:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right ht]
   exact dvd_neg.mpr (dvd_mul_right _ _)
  have dh:z^(4*n+2+2)∣p:=by
   rw[eq,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul]
   exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dd)
  have EeD:=(le_rootMultiplicity_iff pn).mpr dh
  unfold j at he
  omega
 refine ⟨nh,?_⟩
 have dj:z^j∣z^2*ASe a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have dd:z^(4*n+j)∣ASe a p:=by
  rw[de,pow_add,mul_comm 4 n,pow_mul]
  exact mul_dvd_mul_left _ dj
 have:=(le_rootMultiplicity_iff nh).mpr dd
 omega
lemma Im4 [IsAlgClosed F] (a:F) (p:F[X]) (S:Finset F)
  (sub:p.roots.toFinset ⊆ S):
  ∑ x∈S,(((ASe a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)<=0:=by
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
noncomputable def Bno (y:F[X]) (f:E):F[X]:=
 y*(ratModel f).num*(ratModel f).denom^3
lemma OtJ {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0):Bno y f≠0:=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def DFH (a:F) (p:F[X]) (x:F):ℤ:=
 ((ASe a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma HUp {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x:F):
  ((Bno y f).rootMultiplicity x:ℤ)=
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have pn:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have hm:Bno y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x)+
   4*(Q.rootMultiplicity x:ℤ)
 rw[hm,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn pn) qn),rootMultiplicity_mul (mul_ne_zero yn pn)]
 omega
lemma EXM {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x a:F):
  let p:=Bno y f
  let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (ASe a p=0 ->m<=1)/\
  (ASe a p≠0 -> -2<=DFH a p x/\ -m<=DFH a p x):=by
 intro p m
 have hm:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[HUp yn fn];omega
 have hs:=fun h=>LK8 a x p h (OtJ yn fn)
 constructor
 .intro hz
  by_contra! ng
  exact (hs (by omega)).1 hz
 intro hn
 unfold DFH
 have hb:=LK7 a x p hn
 by_cases h:2<=p.rootMultiplicity x % 4
 .have:=(hs h).2
  omega
 omega
lemma HXg {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (fp:f+1≠0)
  (x a:F) (hu:ord x f=0) (ty:ASe a y=0) (nz:ASe a (Bno y f)≠0):
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4)<=
   y.rootMultiplicity x+DFH a (Bno y f) x:=by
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
 have eq':ASe a r=ASe a (Bno y f):=by
  have hr:r=Bno y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[hr,GZQ,EXq,ty,mul_zero,add_zero]
 have h:=LK7 a x r (by rw[eq'];exact nz)
 rw[eq'] at h
 have rm:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1)+
   4*(Q.rootMultiplicity x:ℤ):=by
  have hr:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[hr,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn nn) qn),rootMultiplicity_mul (mul_ne_zero yn nn),
   eq,uo4 x nn qn]
  omega
 unfold DFH
 have ho:=HUp yn fn x
 change ((Bno y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at ho
 omega
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
structure DFQ (g u n y:ℤ):Prop where
 hl: -2<=y
 h0:g=0 ->u%4=0 ->0<=y
 h1:u%4=0 -> -1<=y
 hs:g=8 ->0<u ->u%4=1 ->0<=y
 hn:u=0 ->0<n ->n-2<=y/\(4<=n ->3<=y)
def EZI (g z u n d:ℤ):Prop:=
 u=0 ->0<n ->z=0 ->g=8 ->4<=d/\(4<=n ->12<=d)
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma add_one {f:E} (df:Ou f≠0):f+1≠0:=by
 intro h
 have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 apply df
 rw[e,<-map_one (algebraMap F[X] E),ufU,derivative_one,map_zero]
theorem A4y (x:F) (J e:F[X]) (Jn:J≠0) (en:e≠0)
   (f:E) (fn:f≠0) (df:Ou f≠0)
   (g z:ℤ) (gm:g=8*(J.rootMultiplicity x:ℤ)) (zm:z=8*(e.rootMultiplicity x:ℤ)):
  let m:=Axb J e (ratModel f).num (ratModel f).denom
  (m≠0 ->DFQ g (ord x f) (ord x (f+1)) (ord x m - |ord x f|))/\
  (m=0 ->EZI g z (ord x f) (ord x (f+1)) (2*ord x (Ou f/f))):=by
 intro m
 obtain ⟨pn,qn,WU,ofr,lr,_,nu⟩:=utr f fn
 have no:=nu (add_one df) x
 constructor
 .intro nz
  refine ⟨?_,?_,?_,?_,?_⟩
  .exact G2j x Jn pn qn WU nz
  .intro g0 h
   exact (u0Q x Jn pn qn WU nz (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  .intro h
   exact (u0Q x Jn pn qn WU nz (Int.dvd_iff_emod_eq_zero.mpr h)).1
  .intro g8 hp h
   exact G2k x Jn pn qn WU nz (by omega) hp h
  .intro u0 np
   have hn:=u2H x Jn pn qn WU nz u0
   rw[u0,abs_zero,sub_zero,no u0]
   rw[no u0] at np
   exact ⟨hn.1 (by omega),fun ge=>hn.2 (by omega)⟩
 .intro hz u0 np z0 g8
  obtain ⟨wn,wo⟩:=lr df
  have hn:=M1U x Jn en pn qn WU wn hz (by omega) (by omega) u0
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
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma nz {a:E} (da:Ou a≠0):a≠0:=by
 intro eq
 apply da
 exact (uh9 a).mpr ⟨0,by rw[eq,zero_pow (by decide)]⟩
lemma Jll (x:F) {A R:E} (An:A≠0) (dA:Ou A≠0)
    (dR:Ou R≠0) (l:ℕ) (form:Ou A=R^(2^l)):
    ord x A-ord x A%2-(2:ℤ)^l<=
      (2:ℤ)^l*ord x (Ou R):=by
 have h:=ugV x An dA
 rw[form,Vj x (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 have p:=ugV x (nz dR) dR
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1<=ord x (Ou R) by omega)
    (show 0<=(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q
 omega
lemma Oez (x:F) {y₀ f R U:E} (Yn:y₀≠0) (df:Ou f≠0)
    (dR:Ou R≠0) (l:ℕ) (form:Ou (y₀*f)=R^(2^l))
    (dy:Ou y₀=(U^2)^(2^l)):
    ord x y₀+ord x (f+1)-(ord x y₀+ord x (f+1))%2-(2:ℤ)^l<=
      (2:ℤ)^l*ord x (Ou R):=by
 have dx:Ou (R+U^2)=Ou R:=by
  rw[ufR,(uh9 (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have K6:Ou (R+U^2)≠0:=by rw[dx];exact dR
 have eq:Ou (y₀*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,ufR,form,dy,add_pow_char_pow _ _ 2 l]
 have de:Ou (y₀*(f+1))≠0:=by rw[eq];exact pow_ne_zero _ (nz K6)
 have h:=Jll x (mul_ne_zero Yn (add_one df)) de K6 l eq
 rw[Tp x Yn (add_one df),dx] at h
 exact h
lemma Ot8 {AS6 W z d:ℤ} (dp:0<d) (dv:2*d∣W-z)
    (low:z+AS6-AS6%2-d<=W):
    (0<=AS6 ->0<=W-z)/\ (AS6<0 ->2*AS6-2<=W-z):=by
 have h:0<=W-z \/W-z<= -(2*d):=by
  by_cases hn:0<=W-z
  .exact .inl hn
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr dv)
  exact .inr (by omega)
 rcases h with h|h
 .omega
 have ne:AS6≠0:=by intro e;rw[e] at low;omega
 omega
lemma small_zero (x:F) {A R:E} (An:A≠0) (dA:Ou A≠0)
    (dR:Ou R≠0) (l:ℕ) (form:Ou A=R^(2^l))
    (z:ℤ) (zd:2*(2:ℤ)^l∣z):
    let m:=ord x A-z
    let y:=(2:ℤ)^l*ord x (Ou R)-ord x A
    (0<=m -> -m<=y)/\ (m<0 ->m-2<=y):=by
 dsimp only
 have d0:=Jll x An dA dR l form
 have even:2∣z:=dvd_trans (dvd_mul_right _ _) zd
 have AE6:(ord x A-z)%2=ord x A%2:=by omega
 have ds:2∣ord x (Ou R):=by
  have rn:ABB R≠0:=by intro h;apply dR;rw[Ou,h,zero_pow (by decide)]
  rw[Ou,Vj x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
 have d1:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (Ou R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ ds
 have h:=Ot8 (AS6:=ord x A-z) (by positivity) (dvd_sub d1 zd) (by rw[AE6];omega)
 omega
lemma OkJ [IsAlgClosed F] {A R:E} (An:A≠0) (dA:Ou A≠0)
    (dR:Ou R≠0) (l:ℕ) (form:Ou A=R^(2^l))
    (S:Finset F) (cover:AAa (Ou R) ⊆ S)
    (K2:AAa A ⊆ S):
    (∑x∈S,((2:ℤ)^l*ord x (Ou R)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,yA _ _ cover,yA _ _ K2]
 have h:=utG An dA
 have h':=utG (nz dR) dR
 rw[ufz dA An,form,udA (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 rw[ufz dR (nz dR)] at h'
 have k:=mul_le_mul_of_nonneg_left (show Mb (Ou R)<=Mb R by omega)
  (show 0<=(2:ℤ)^l by positivity)
 omega
lemma LJQ [IsAlgClosed F] {A:E} (An:A≠0) (dA:Ou A≠0)
    (S:Finset F) (cover:AAa (Ou A) ⊆ S)
    (K2:AAa A ⊆ S):
    (∑x∈S,(ord x (Ou A)-ord x A))<=0:=by
 rw[Finset.sum_sub_distrib,yA _ _ cover,yA _ _ K2]
 have h:=utG An dA
 rw[ufz dA An] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60.u3X
end UnitTDeep66
