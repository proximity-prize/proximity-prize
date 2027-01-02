import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthSquareR47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem atD.liB (afX:f.atD) (aIp:f.axo) (hs:S.Nonempty)
  (btO:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  (∃k den:ℕ,∃p:f.cx7 k den 0,
   k<=382597/\160072<=den/\(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3555731+7*den)/\
    4*k+p.r.l.natDegree<=1150145+den/\k+p.r.l.natDegree<=405064)/\∀ z∈S,f.b z≠0:=by
 obtain⟨den,st⟩:=btO
 obtain⟨_,_,r,w⟩:=afX
 let k:=min (min 382597 ((1150145+den-r.l.natDegree)/4))
    (min (max ((1048577+den-r.l.natDegree)/4) ((3555731+7*den-r.l.natDegree)/16)) (405064-r.l.natDegree))
 have ln:r.l≠0:=right_ne_zero_of_mul (show f.H*r.l≠0 by rw[r.hl];exact aat)
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,UZ] at hn
 have wd:160072<=den:=by
  obtain⟨z,hz⟩:=hs
  rw[<-st z hz]
  exact aIp z hz
 have costs (z:K) (hz:z∈S):(f.a z).natDegree+r.l.natDegree<=k /\
   (f.b z).natDegree<=k/\(f.c z).natDegree+r.l.natDegree<=4194300+k:=by
  obtain⟨D,s,ha,hb,hc,hh,cap,_⟩:=(w z hz).2
  have v:=st z hz
  rw[ha] at v
  have hl:=congrArg natDegree hh
  rw[ada,uk0] at hl
  have:=D.asJ
  norm_num[N] at this
  have bound:cost D+(D.n0+D.n1)<=k:=by unfold k;omega
  obtain⟨a,b,c⟩:=afM D
  rw[<-ha] at a
  rw[<-hb,natDegree_mul f.hn (w z hz).1] at b
  rw[<-hc] at c
  norm_num[wY] at b c
  omega
 refine⟨⟨k,den,⟨r,fun z hz=>(costs z hz).1,fun z hz=>(costs z hz).2.1,
   fun z hz=>(costs z hz).2.2,fun z hz=>le_of_eq (st z hz).symm,
   fun z _=>Nat.zero_le _,fun _=>r.ld⟩,?_⟩,fun z h=>(w z h).1⟩
 change _/\_/\(4*k+r.l.natDegree<=1048577+den\/16*k+r.l.natDegree<=3555731+7*den)/\
    4*k+r.l.natDegree<=1150145+den/\k+r.l.natDegree<=405064
 have:=r.ld
 unfold k
 omega
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem l2e (hq:q=1\/q=2) (hs:100000001<=S.card) (dep:f.aAR)
  (afX:f.atD) (aIp:f.axo) (choice:f.urN\/f.utM)
  (stable49:∃den:ℕ,∀z∈S,(denominator (f.a z)).natDegree=den) :
  ∃ U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).atD /\
    (f.restrict sub).axo/\((f.restrict sub).urN\/(f.restrict sub).utM) /\
    (f.restrict sub).Linear:=by
 rcases f.iIx hq hs dep with aa|⟨U,sub,EV,lin⟩
 ·obtain⟨a⟩:=aa
  exfalso
  obtain⟨⟨k,den,p,pick⟩,bn⟩:=afX.liB aIp (Finset.card_pos.mp (by omega)) stable49
  exact a.impossible p hq (by omega) aIp bn afX pick.2.2
 ·refine⟨U,sub,EV,afX.restrict sub,aIp.restrict sub,?_,lin⟩
  exact choice.imp (fun g=>g.restrict sub) (fun ab=>ab.restrict sub)
end ubr
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} {f:ubr S q}
theorem Linear.luh (h:f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty) :
  f.aAR:=by
 obtain⟨U,V,R,rn,e⟩:=h
 refine⟨U^2,V^2,R*U,R*V,?_,?_⟩
 ·obtain⟨z,hz⟩:=hn
  by_cases u:U=0
  ·have v:V≠0:=by
    intro vz
    have b:=e z hz
    rw[u,vz,mul_zero,zero_add,mul_zero] at b
    exact(mul_ne_zero (hb z hz) rn) b.symm
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z hz
  rw[show U^2+C (z^q)^4*V^2=(U+C (z^q)^2*V)^2 by
     rw[add_pow_char _ _ 2,mul_pow,<-pow_mul],
    pow_two (U+C (z^q)^2*V),<-mul_assoc,e z hz]
  ring
variable (f)
theorem hSB (afX:f.atD) (pa:TD.ueG S 84 f.a) (pb:TD.ueG S 84 (fun z=>f.H*f.b z)) (hq:q=1\/q=2) (hs:10000000000<=S.card)
  (flat:∀s:f.TD,(∀i,s.T i=0) ->
   ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).aAR) :
  ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).aAR:=by
 by_cases dep:f.aAR
 ·exact⟨S,Finset.Subset.rfl,by omega,dep⟩
 obtain⟨s,root⟩:=f.jcn dep
 by_cases h:∀i,s.T i=0
 ·exact flat s h
 push Not at h
 obtain⟨i,n⟩:=h
 obtain⟨_,_,_,rows⟩:=afX
 obtain⟨U,sub,sz,lin⟩:=s.l0L root hq hs pa pb (fun z hz=>(rows z hz).1) i n
 exact⟨U,sub,by omega,lin.luh (fun z hz=>(rows z (sub hz)).1)
  (Finset.card_pos.mp (by omega))⟩
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
section
open sY (denominator)
noncomputable def fsk (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):ℤ :=
   4*jO (ext A.adO)+4*(2*jO (ext (A.aeo B))+
    jO (ext (A.Rq B)))+jO (ext R)-
    5*jO (ext (ji (A.tA B)))+
    4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))
structure ct1 {D:kA} (s:pX D) where
 p:K[X]
 q:K[X]
 r:K[X]
 R:E
 T:E
 A:CQ s p q R T
 B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q
 input:aeF A r
 data:A.OR B r
 variation:fsk A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-jO (ext (A.Rq B)))
 volume:2*jO R+3*((Kr (C A.eta) B.num B.den).natDegree:ℤ)+
  2*(D.n0:ℤ)+2*(D.n1:ℤ)<=174500
 joint:4*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((Kr (C A.eta) B.num B.den).natDegree:ℤ)+8*jO R+
   8*((D.n0:ℤ)+(D.n1:ℤ))+
   12*((D.W_F:ℤ)-5242874+D.n0+D.n1)<=4194303+8*(D.n3:ℤ) \/
   8*((D.W_F:ℤ)-5242874+D.n0+D.n1)+
   6*(((D.gj 2).natDegree:ℤ)-(denominator (D.gj 2)).natDegree)+
   6*((D.n0:ℤ)+(D.n1:ℤ))+6*jO R+
   6*((Kr (C A.eta) B.num B.den).natDegree:ℤ)<=3145727+6*(D.n3:ℤ)
theorem hNF (unpaid:uqd s):Nonempty (ct1 s):=by
 obtain⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,jR,zero,_,fit,_⟩:=unpaid
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have var:=fit.variation
 have vol:=fit.volume
 have amH:=fit.close67
 have cu:=u5t (A:=A) (B:=B) (r:=r)
 have cy:=umx (A:=A) (B:=B) (r:=r)
 unfold nJ jH at cu
 unfold jH at cy
 rw[<- cu,<- uqq (A:=A) (B:=B) (r:=r),<- cy] at var
 rw[<- cy] at vol amH
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 refine⟨⟨p,q,r,R,T,A,B,input,data,?_,?_,?_⟩⟩
 ·have t:2*jO (PE p q r)+
    4*(jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ))+
    jO R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
    10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-((Kr (C A.eta) B.num B.den).natDegree:ℤ)):=by
   apply(Int.cast_lt (R:=ℚ)).mp
   simp only[pU] at var
   push_cast at var ⊢
   rw[max_eq_right (show (0:ℚ)<=max (D.n3:ℚ) (uqW A B:ℚ) from (Nat.cast_nonneg _).trans (le_max_left _ _))] at var
   have hn3:(0:ℚ)<=(D.n3:ℚ):=Nat.cast_nonneg _
   linarith only[var,hn3]
  unfold fsk
  rw[hy]
  linarith only[t,hg,hk,hy,hr,hd]
 ·apply(Int.cast_le (R:=ℚ)).mp
  simp only[pU] at vol
  push_cast at vol ⊢
  exact vol
 ·simp only[pU] at amH
  rcases amH with h|h|h
  ·left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
  ·right
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   linarith only[h,Nat.cast_nonneg (α:=ℚ) (Kr (C A.eta) B.num B.den).natDegree]
  ·right
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
end
section
noncomputable def aRw (a b G e:K[X]) :=
 e^4*(a*b).derivative*jF^2+G^4*(a*b*jF).derivative
noncomputable def btN (a b G e t:K[X]):=aRw a b G e^2*t^4
noncomputable def bQF (a b G e H t m:K[X]) :=
  e^4*((C (jF.coeff 1))^2*a^4*G^8*H^4*m^4+
    (a*b).derivative*aRw a b G e*jF^2*t^4)
noncomputable def j47 (A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q) :=
 A.lU.next*(A.arz B)^2
theorem i9g (data:A.OR B r):j47 A B≠0 :=
 mul_ne_zero A.lU.next_ne (pow_ne_zero _ data.aOH)
theorem lYQ (data:A.OR B r) :
  (j47 A B)^2=(ji B.den)^4*(ji q)^2+
   (ji (A.tA B))^4*(Hj (St D))^2:=by
 have qeq:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 conv_rhs =>
  lhs
  rhs
  arg 1
  rw[qeq]
 have oe:Hj (St D)=A.lU.next*(ji A.lU.den)^2:=A.lU.odd_eq
 rw[j47,data.aIC,oe,add_pow_char _ _ 2]
 rw[mul_pow A.lU.next,add_pow_char _ _ 2]
 ring
theorem lYP (data:A.OR B r) (input:aeF A r) :
  ji (aRw (D.gj 2) (D.gj 1) (A.tA B) B.den)=
   (ji jF)^2*(j47 A B)^2:=by
 have n:ji jF≠0:=adZ (by intro h;have d:=Hv.UZ;rw[h,natDegree_zero] at d;omega)
 have h:(Hj (St D))^2 =
   ji ((D.gj 2*D.gj 1)*jF).derivative/(ji jF)^2:=by
  change rationalDerivative (ji (D.gj 2*D.gj 1)/ji jF)=_
  rw[uv7 _ _ n,ufU,
   ufU,derivative_mul (g:=jF)]
  simp only[map_add,map_mul (ji)]
 rw[lYQ data,h,aRw,<-input.q2]
 simp only[map_add,map_mul,map_pow]
 field_simp
<;>ring
theorem lZB (data:A.OR B r) :
  A.adO^2=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*
   (ji (A.tA B))^4*data.direction^4+ji q*j47 A B*data.direction^2:=by
 have qeq:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have gam:ji (C (jF.coeff 1))=ji (C A.gamma)^4:=by
  rw[<-map_pow,<-C_pow,A.gamma_eq]
 conv_rhs =>
  rhs
  lhs
  lhs
  rw[qeq]
 rw[data.K_eq,add_pow_char _ _ 2,gam,j47]
 ring
theorem hRo (data:A.OR B r) :
  rho data=ext (ji B.den*A.adO/(j47 A B*data.direction)):=by
 have fact:A.aeo B^2*A.Rq B=j47 A B:=by
  rw[j47,CQ.aeo,CQ.Rq,mul_pow,
   mul_right_comm,<-B.factor]
 have e:ji B.den*(A.aeo B*A.apl B)^4/
   (A.apl B*data.S*A.Rq B)=ji B.den*A.adO/(j47 A B*data.direction):=by
  rw[<-fact,CQ.apl,CQ.OR.S,data.det]
  field_simp[data.abU,data.root_ne,data.direction_ne,A.ulL B]
 rw[<-e]
 simp only[rho,map_mul,map_pow,map_div₀]
end
section
private theorem iWo (e G P m M H l t a b d k j q F:E)
  (jn:j≠0) (dn:d≠0)
  (hl:H*l=M) (pm:P*m=t*l*d)
  (kd:k^2=b*a^2*G^4*d^4+q*j*d^2)
  (fd:F=P^4*(M^2*j^2)) :
  (e*P)^4*(b^2*a^4*(G*P)^8*H^4*m^4+q^2*F*M^2*t^4)=
   (e*k/(j*d))^4*(F^2*t^4):=by
 have k4:k^4=b^2*a^4*G^8*d^8+q^2*j^2*d^4:=by
  rw[show k^4=(k^2)^2 by ring,kd,add_pow_char _ _ 2];ring
 have pm4:=congrArg (fun x:E=>x^4) pm
 rw[fd,<-hl,div_pow,mul_pow e k,k4]
 field_simp[jn,dn]
 linear_combination e^4*P^8*H^4*b^2*a^4*G^8*pm4
theorem luf (a b G e P:K[X]) :
  aRw a b (G*P) (e*P)=P^4*aRw a b G e:=by
 unfold aRw
 ring
theorem mgo (data:A.OR B r) (input:aeF A r)
  {G e H l t m P:K[X]} (pn:P≠0)
  (g:G=A.tA B*P) (e0:e=B.den*P)
  (hl:H*l=jF) (tn:t≠0)
  (pm:ji (P*m)=ji (t*l)*data.direction) :
  btN (D.gj 2) (D.gj 1) G e t≠0 /\
   ext (ji (bQF (D.gj 2) (D.gj 1) G e H t m))=
    (rho data)^4*ext (ji (btN (D.gj 2) (D.gj 1) G e t)):=by
 have dn:jF≠0:=by
  intro h
  have d:=Hv.UZ
  rw[h,natDegree_zero] at d
  omega
 have jn:=i9g data
 have h:ji H*ji l=ji jF:=by rw[<-map_mul,hl]
 have fd:ji (aRw (D.gj 2) (D.gj 1) G e)=
   ji P^4*(ji jF^2*j47 A B^2):=by
  rw[g,e0,luf,map_mul,map_pow,lYP data input]
 constructor
 ·have an:ji (aRw (D.gj 2) (D.gj 1) G e)≠0:=by
   rw[fd]
   exact mul_ne_zero (pow_ne_zero _ (adZ pn))
    (mul_ne_zero (pow_ne_zero _ (adZ dn)) (pow_ne_zero _ jn))
  have nt:aRw (D.gj 2) (D.gj 1) G e≠0:=by intro n;exact an (by rw[n,map_zero])
  exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
 ·rw[hRo,<-map_pow,<-map_mul]
  apply congrArg ext
  rw[map_mul,map_mul] at pm
  have u:=iWo (ji B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.direction_ne h pm
   (lZB data) fd
  rw[bQF,btN,<-input.q2]
  simp only[map_mul,map_add,map_pow]
  rw[<-map_mul ji B.den P,<-e0,<-map_mul ji (A.tA B) P,<-g] at u
  exact u
end
section
theorem lSp {k u w i v:ℤ} (ui:0<=i) (ku:-i<=k) (un:0<=u)
  (wu:w<=u+i) (neg:w<0 -> -w<=k)
  (vn:0<=v) (vu:v<=1) (sh:v=1->2<=u/\w<=0/\(w<0->1-w<=k))
  (so:w+4*v-3*i<=2*k) :
  4*|k-u+w|+v<=4*k+4*u-w+10*i-6*v:=by
 by_cases z:0<=k-u+w
 ·rw[abs_of_nonneg z];omega
 rw[abs_of_nonpos (le_of_not_ge z)]
 omega
theorem lSo {k u w i g h v:ℤ}
  (ui:0<=i) (ku:-i<=k) (un:0<=u)
  (wu:w<=2*u+i) (so:w+4*v-3*i<=2*k)
  (vn:0<=v) (iv:i+v<=1) (gp:0<g)
  (mn:min (4*(2*g-w-u)) (4*g-2*(u+i))<=4*h)
  (eq:0< h->k=u-w) (vodd:v=1->u%2=1) :
  max v (2*u-w+2*i-4*v)<=4*k+4*u-w-4*g+10*i-6*v+4*max 0 h:=by
 apply max_le<;>omega
theorem iF8 {kind:oY} {n:TerminalPointNumbers}
  (pr:aaH kind n) (gp:0< n.secondNumerator)
  (rn:0<=2*n.terminalDenominator+n.finalSource) :
  n.secondNumerator-n.firstDirection<=2*(2*n.terminalDenominator+n.finalSource)+kind.qW:=by
 have ip:0<=kind.qW:=by cases kind<;>decide
 by_cases hc:n.crossPolynomial< n.secondNumerator
 ·have eq:=(ukb pr gp hc).2.1
  have cap:=pr.effective_pole_cap
  have sh:=pr.aJQ
  have Di:=pr.Di
  have phi:=pr.amv
  have co:=pr.second_factor
  have d:=pr.D_eq
  omega
 ·have e:=(unb pr gp (le_of_not_gt hc)).2.2
  omega
theorem lSn (data:A.OR B r) (x:L)
  {kind:oY} {m:ℤ} (pr:aaH kind (data.Em x m))
  (hz:(data.Em x m).secondDenominator=0)
  (h1:rho data+1≠0) :
  let n:=data.Em x m
  min (4*(2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
   (2*n.terminalDenominator+n.finalSource)))
   (4*n.secondNumerator-2*(2*n.terminalDenominator+n.finalSource+kind.qW))
   <=4*ord x (rho data+1):=by
 let n:=data.Em x m
 have ea:ext (apk data)≠0:=agx
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (adZ B.abU)
   (mul_ne_zero (pow_ne_zero _ (adZ (C_ne_zero.mpr A.gamma_ne))) (adZ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B)))
 have eb:ext (aQ5 A B)≠0:=agx
  (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have es:ext (apk data)+ext (aQ5 A B)≠0:=by
  rw[<- uwA data]
  exact h1
 have hm:=ulG x ea eb es
 rw[<- uwA data] at hm
 have⟨oa,ob⟩:=u2r data x
 change ord x (ext (apk data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (aQ5 A B))=n.secondNumerator+n.firstDenominator-n.crossPolynomial at ob
 have oa':ord x (ext (apk data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 change aaH kind n at pr
 have l:=pr.leading_nonneg
 have d:=pr.first_denominator_nonneg
 have e:=pr.D_eq
 have c:=pr.uiX
 have f:=pr.second_factor
 dsimp only
 unfold n at *
 omega
end
section
noncomputable def cYZ (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q) (x:L):ℤ :=
   4*ord x (ext A.adO)+4*(2*ord x (ext (A.aeo B))+
    ord x (ext (A.Rq B)))+ord x (ext R)-
    5*ord x (ext (ji (A.tA B)))+
    4*ord x (ext (ji B.den))+10*Fb D x-6*PA D x
theorem lSk (data:A.OR B r) (input:aeF A r) (x:L)
  (zero:ord x (ext (ji (A.tA B)))=0) :
  |ord x ((rho data)^4)|+PA D x<=cYZ A B x:=by
 obtain⟨kind,Sp⟩:=ujT D input.cap x
 obtain⟨m,pr⟩:=data.alx input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.aij x Sp
 obtain⟨_,ai,av⟩:=Sp.aiF
 let n:=data.Em x m
 change aaH kind n at pr
 change n.secondNumerator=0 at zero
 have si:=u6G data input Sp pr
 obtain⟨_,_,_,wu,neg,sh⟩:=ul6 pr zero
 have bound:=lSp si.ii si.k si.rn wu neg si.vn (by linarith only[si.iv,si.ii]) sh
   (by linarith only[si.so,si.bn])
 have zd:=pr.second_denominator_nonneg
 have o:=b0a data x m pr
 dsimp only at o
 rw[tI x (aXd data),o,cYZ,ai,av]
 change |((4:ℕ):ℤ)*(n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))|+kind.RO <=
  4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.qW-6*kind.RO
 clear*-bound zd zero
 have pos71:=le_abs_self (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 have neg71:=neg_le_abs (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))
 rw [<- le_sub_iff_add_le,abs_le]
 dsimp only [n] at bound zd zero pos71 neg71 ⊢
 constructor<;>omega
theorem lSl (data:A.OR B r) (input:aeF A r) (x:L)
  (nz:ord x (ext (ji (A.tA B)))≠0)
  (sn:(rho data)^4+1≠0) :
  max (PA D x) (upo A B x)<=cYZ A B x+max 0 (ord x ((rho data)^4+1)):=by
 obtain⟨kind,Sp⟩:=ujT D input.cap x
 obtain⟨m,pr⟩:=data.alx input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.aij x Sp
 obtain⟨_,ai,av⟩:=Sp.aiF
 let n:=data.Em x m
 change aaH kind n at pr
 change n.secondNumerator≠0 at nz
 have si:=u6G data input Sp pr
 have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm nz)
 have sw:=iF8 pr gp si.rn
 have pw:(rho data)^4+1=(rho data+1)^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow]
 have h1:rho data+1≠0:=by
  intro e
  exact sn (by rw[pw,e,zero_pow (by decide:4≠0)])
 have hz:n.secondDenominator=0:=pr.coprime_second.resolve_left nz
 have mn:=lSn data x pr hz h1
 have so:=si.so
 have vn:=si.vn
 have bn:=si.bn
 have bound:=lSo (v:=kind.RO) si.ii si.k si.rn sw
  (by linarith only[so,vn,bn]) vn si.iv gp mn
 have hunit (h:0< ord x (rho data+1)):ord x (rho data)=0:=by
  have e:(1:EL)+(rho data+1)=rho data:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have eq:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using h)
  rw[e,ord_one] at eq
  exact eq.2
 have o:=b0a data x m pr
 change ord x (rho data)=n.secondDenominator+n.determinantRoot-
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at o
 have hvo:kind.RO=1->(2*n.terminalDenominator+n.finalSource)%2=1:=by
  intro hv;have hn:=pr.originY1;cases kind<;>try (norm_num [oY.RO] at hv)
  norm_num [oY.isNode,gp] at hn;omega
 specialize bound (by intro h;have:=hunit h;unfold n at *;omega) hvo
 unfold upo Oy
 rw[cYZ,ai,av,pw,tI x h1]
 change max kind.RO (if n.secondNumerator=0 then 0 else max 0
   (2*(2*n.terminalDenominator+n.finalSource)-(n.secondNumerator-n.firstDirection)+
   2*kind.qW-4*kind.RO))<=4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
   5*n.secondNumerator+4*n.secondDenominator+10*kind.qW-6*kind.RO+
    max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
 unfold n at *
 omega
end
section
noncomputable def u5S (G:K[X]) (P:EL) (x:L):ℤ :=
 if ord x (ext (ji G))=0 then -|ord x P| else max 0 (ord x (P+1))
def u3h (G:K[X]) (P:EL):Prop :=
 P≠0/\(P+1≠0 -> ∃ A:Finset L,∀ S:Finset L,A⊆S->0 < ∑ x∈S,u5S G P x)
theorem k2t (data:A.OR B r) (input:aeF A r) (x:L):
 PA D x+upo A B x-ord x (ext (A.Rq B))<=max (PA D x) (upo A B x):=by
  obtain⟨kind,Sp⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.alx input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.aij x Sp
  let n:=data.Em x m
  change aaH kind n at pr
  have he:=pr.second_source_simple
  change PA D x+upo A B x-n.finalSource<=_
  by_cases hz:n.secondNumerator=0
  ·have hu:upo A B x=0:=by unfold upo Oy;exact if_pos hz
   clear*-hu he;omega
  obtain⟨_,_,hv⟩:=Sp.aiF
  have gp:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm hz)
  have h:kind.RO<=n.finalSource:=by
   have hn:=pr.originY1
   clear*-hn gp he
   cases kind<;>norm_num [oY.isNode,oY.RO,gp] at *<;>omega
  rw[hv]
  clear*-h;omega
theorem lSq (data:A.OR B r) (input:aeF A r)
  (var:fsk A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-jO (ext (A.Rq B)))) :
  u3h (A.tA B) ((rho data)^4):=by
 refine⟨pow_ne_zero _ (aXd data),?_⟩
 intro sn
 let g:=ext (ji (A.tA B))
 let rv:=ext R
 let k:=ext A.adO
 let d:=ext (A.aeo B)
 let y:=ext (A.Rq B)
 let e:=ext (ji B.den)
 let U:=(HQ g∪HQ rv) ∪
  (HQ k∪HQ d)∪(HQ y∪HQ e)∪uil D
 refine⟨U,?_⟩
 intro S hs
 have sg:HQ g⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sr:HQ rv⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sk:HQ k⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sd:HQ d⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sy:HQ y⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have se:HQ e⊆S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have DJ (x:L) (_:x∈S) :
   max (PA D x) (upo A B x)<=cYZ A B x+u5S (A.tA B) ((rho data)^4) x:=by
  unfold u5S
  split
  ·rename_i h
   rw[upo,Oy,if_pos h]
   have a:=lSk data input x h
   have b:0<=PA D x:=by unfold PA;split<;>decide
   omega
  ·rename_i h
   exact lSl data input x h sn
 have sm₀:=Finset.sum_le_sum DJ
 have av:=umP D S
 have cv:=uo9 D input.cap S (Finset.subset_union_right.trans hs)
 have ed:jO e=(B.den.natDegree:ℤ):=by
  rw[show e=ext (ji B.den) from rfl,uec _ _ (adZ B.abU),
   spatialDegree_algebraMap]
 have ov (x:L) (_:x∈S):PA D x+upo A B x-ord x y<=max (PA D x) (upo A B x):=k2t data input x
 have ovsum:=Finset.sum_le_sum ov
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Fh y S sy] at ovsum
 have sm:=le_trans (max_le (max_le
    (Finset.sum_le_sum (s:=S) (fun x _=>le_max_left (PA D x) (upo A B x)))
    (Finset.sum_le_sum (s:=S) (fun x _=>le_max_right (PA D x) (upo A B x)))) ovsum) sm₀
 rw[cMj A B S sg,cv] at sm
 change max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-jO (ext (A.Rq B))) <= ∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
   5*ord x g+4*ord x e+10*Fb D x-6*PA D x+
   u5S (A.tA B) ((rho data)^4) x) at sm
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<- Finset.mul_sum,
   Fh g S sg,Fh rv S sr,Fh k S sk,
   Fh d S sd,Fh y S sy,Fh e S se] at sm
 change 4*jO k+4*(2*jO d+jO y)+jO rv-
    5*jO g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-jO (ext (A.Rq B))) at var
 push_cast at av
 linarith only[sm,ed,var,av,cv]
end
section
private theorem iF7 (G:K[X]) (P Q:EL) (pn:P≠0) (qn:Q≠0)
  (ps:P+1≠0) (qs:Q+1≠0) (n:P+Q≠0) (x:L)
  (abl:ord x (ext (ji G))≠0 ->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)) :
  u5S G P x+u5S G Q x<=2*ord x (P+Q)-ord x P-ord x Q:=by
 have t:=ulG x pn qn n
 unfold u5S
 by_cases z:ord x (ext (ji G))=0
 ·rw[ite_eq_left z,ite_eq_left z]
  have a:=neg_abs_le (ord x P)
  have b:=neg_abs_le (ord x Q)
  have c:=le_abs_self (ord x P)
  have d:=le_abs_self (ord x Q)
  omega
 rw[ite_eq_right z,ite_eq_right z]
 obtain⟨pq,pq1⟩:=abl z
 have eq:P+1+(Q+1)=P+Q:=by rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
 have s:=ulG x ps qs (show P+1+(Q+1)≠0 by rw[eq];exact n)
 rw[eq] at s
 by_cases v:0< ord x (P+1)
 ·have e:(1:EL)+(P+1)=P:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have g:=uiJ x (one_ne_zero:(1:EL)≠0) ps (by simpa only [ord_one] using v)
  rw[e,ord_one] at g
  omega
 omega
theorem lSm {G:K[X]} {P Q:EL} (p:u3h G P) (q:u3h G Q)
  (d:jO P=jO Q)
  (m:P+1=0↔Q+1=0)
  (abl:∀x:L,ord x (ext (ji G))≠0 ->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)) :
  P=Q:=by
 by_cases ps:P+1=0
 ·exact add_right_cancel (ps.trans (m.mp ps).symm)
 have qs:Q+1≠0:=mt m.mpr ps
 by_contra neq
 have n:P+Q≠0:=fun h=>neq ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
 obtain⟨A,pa⟩:=p.2 ps
 obtain⟨B,pb⟩:=q.2 qs
 let S:=A∪B∪(HQ P∪HQ Q∪HQ (P+Q))
 have p1:=pa S (by intro x hx;simp[S,hx])
 have p2:=pb S (by intro x hx;simp[S,hx])
 have sp:HQ P⊆S:=by intro x hx;simp[S,hx]
 have sq:HQ Q⊆S:=by intro x hx;simp[S,hx]
 have sr:HQ (P+Q)⊆S:=by intro x hx;simp[S,hx]
 have bound:=Finset.sum_le_sum (s:=S) (fun x _=>iF7 G P Q p.1 q.1 ps qs n x (abl x))
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
   <-Finset.mul_sum,Fh P S sp,Fh Q S sq,
   Fh (P+Q) S sr] at bound
 have low:=ukm n
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace TD
variable {f} (s:f.TD)
section
def dgU (a b l A:K[X]):Prop:=
 (¬ A^3∣a*b*l^3) \/
 a.natDegree+b.natDegree+2*l.natDegree<3*A.natDegree \/
 ∃E:K[X],E≠0/\l∣b*E/\(a.natDegree+b.natDegree+l.natDegree+E.natDegree<3*A.natDegree \/
   a.natDegree+b.natDegree+3*E.natDegree<3*A.natDegree+l.natDegree)
structure dFq:Prop where
 dd:s.D.natDegree+4*(2097152-f.H.natDegree)<=(2*min 686392 ((1322000+(2097152-f.H.natDegree))/2))
 ud:∀i,(s.U i).natDegree+4*(2097152-f.H.natDegree)<=2097148+(2*min 686392 ((1322000+(2097152-f.H.natDegree))/2))
 vd:∀i,(s.V i).natDegree+4*(2097152-f.H.natDegree)<=4194300+(2*min 686392 ((1322000+(2097152-f.H.natDegree))/2))
 aIp:∀z∈S,∀r:f.abH,dgU (f.a z) (f.b z) r.l (denominator (f.a z))
structure adR where
 mass:s.dFq
 t:K[X]
 dn:s.D=t^2
 h:Fin 2->K[X]
 flat:∀ i,s.u i=(h i)^2
 κ:K[X]
 kd:κ.natDegree<=0
 mh:hasseDeriv 2 jF=κ*jF.derivative
theorem uux (h60:s.dFq) (t:K[X]) (de:s.D=t^2) (flat:∀i,s.T i=0) :
  Nonempty s.adR:=by
 obtain⟨κ,kd,mh⟩:=u7l
 have sq (i:Fin 2):∃h:K[X],s.u i=h^2:=by
  apply(uiP _).mp
  have e:=flat i
  rw[T,de,derivative_mul,RA,zero_mul,zero_add] at e
  exact(mul_eq_zero.mp e).resolve_left (de ▸ s.dn)
 choose h hh using sq
 exact⟨⟨h60,t,de,h,hh,κ,kd,mh⟩⟩
namespace adR
variable {s} (g:s.adR)
def hz (z:K):=part g.h (C (z^q))
def nz (z:K):=g.t*f.msg z+f.H*g.hz z
theorem tn:g.t≠0:=by
 intro h
 exact s.dn (by rw[g.dn,h,zero_pow (by decide:2≠0)])
theorem td:g.t.natDegree<=728352:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem boy (z:K):s.uz z=(g.hz z)^2:=by
 rw[uz,hz,part,part,g.flat,g.flat,Mt,add_pow_char _ _ 2,mul_pow]
theorem cY8 (z:K):part s.U (C (z^q)^2)=(g.nz z)^2:=by
 rw[s.dIb,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.boy z,
  nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem ekA:g.t.natDegree+2*(2097152-f.H.natDegree)<=686392:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
private theorem eqO (x:ℕ):2*min 686392 ((1322000+x)/2)<=1322000+x:=by
 have u:=min_le_left 686392 ((1322000+x)/2)
 have v:=min_le_right 686392 ((1322000+x)/2)
 omega
theorem iab:2*g.t.natDegree+3*(2097152-f.H.natDegree)<=1322000:=by
 have jlK:=eqO (2097152-f.H.natDegree)
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem nd (z:K):2*(g.nz z).natDegree+3*(2097152-f.H.natDegree)<=3419148:=by
 have jlK:=eqO (2097152-f.H.natDegree)
 have u:=g.mass.ud
 have b:=bO1 (n:=3419148-3*(2097152-f.H.natDegree)) (A:=s.U)
  (fun i=>by have:=u i;omega) (z^q) 2
 rw[g.cY8,natDegree_pow] at b
 have:=f.hd
 omega
theorem coZ (r:f.abH):r.l.natDegree=2097152-f.H.natDegree:=by
 have ln:r.l≠0:=by intro e;exact aat (by rw[<-r.hl,e,mul_zero])
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,UZ] at hd
 omega
include g in
theorem W60 (r:f.abH) (i:Fin 2):
  (s.W i).natDegree+5*r.l.natDegree<=725060:=by
 have lo:=r.ld
 rw[coZ r] at lo ⊢
 by_cases n:s.W i=0
 ·rw[n,natDegree_zero];omega
 have d:=congrArg natDegree (s.cjp i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have u:=g.mass.ud i
 have v:=g.mass.vd i
 have dd:=g.mass.dd
 have:=f.hu
 omega
theorem fPo (z:K) :
  s.wz z=f.H*(g.hz z)^4+g.t^2*s.vz z:=by
 rw[s.cBZ,g.boy,g.dn,<-pow_mul]
theorem dD0 (z:K) :
  f.H^3*s.wz z=(g.nz z)^4+g.t^2*part s.V (C (z^q)^4):=by
 rw[show (g.nz z)^4=((g.nz z)^2)^2 by ring,<-g.cY8,<-g.dn]
 rw[wz,part,part,part,Mt,add_pow_char _ _ 2,mul_pow,<-pow_mul]
 linear_combination s.cjp 0+C (z^q)^4*s.cjp 1
end adR
end
section
theorem lti (κ P t V e n:K[X]) (kd:κ.natDegree<=0)
  (mh:hasseDeriv 2 jF=κ*jF.derivative)
  (h:jF^3*P=n^4+t^2*e^4*V) (vd:V.natDegree+3*e.natDegree<=5516300)
  (pn:L κ P≠0):(L κ P).natDegree+775156<=2*t.natDegree+e.natDegree:=by
 have E:=congrArg natDegree (iyF κ jF P t V e n mh h)
 rw[natDegree_mul (pow_ne_zero _ aat) pn,natDegree_pow,UZ] at E
 let R:=t^2*e^4*V
 have rd:R.natDegree<=2*t.natDegree+5516300+e.natDegree:=by
  have d:=natDegree_mul_le (p:=t^2*e^4) (q:=V)
  have d':=natDegree_mul_le (p:=t^2) (q:=e^4)
  rw[natDegree_pow,natDegree_pow] at d'
  unfold R
  omega
 have ld:(L κ R).natDegree<=R.natDegree:=by
  refine(natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_hasseDeriv_le R 2).trans (Nat.sub_le _ _)) ?_)
  have d:=natDegree_mul_le (p:=κ) (q:=R.derivative)
  have dd:=natDegree_derivative_le R
  omega
 have dd:=natDegree_derivative_le R
 have dn:=natDegree_derivative_le jF
 have d:=natDegree_add_le (jF*L κ R) (jF.derivative*R.derivative)
 have a:=natDegree_mul_le (p:=jF) (q:=L κ R)
 have b:=natDegree_mul_le (p:=jF.derivative) (q:=R.derivative)
 rw[UZ] at dn a
 change 4*2097152+(L κ P).natDegree=(jF*L κ R+jF.derivative*R.derivative).natDegree at E
 omega
theorem iGR (t B H N y h zz:K[X])
  (m1:H^2∣zz+(H*B*y).derivative) (e:N=t*y+H*h)
  (td:2*t.natDegree+3*(2097152-H.natDegree)<=1322000) (bd:B.natDegree<=382597)
  (hd:1975069<=H.natDegree) (hu:H.natDegree<=2097152)
  (nd:2*N.natDegree+3*(2097152-H.natDegree)<=3419148) (zd:zz.natDegree+(2097152-H.natDegree)<=3528321)
  (zflat:zz.derivative=0) :
  ∃R:K[X],R.derivative=0/\H^2*R=t^2*zz+(H*B*t*N).derivative/\t∣R+t.derivative*B*h /\
   (R≠0->2*R.natDegree+(2097152-H.natDegree)+147<=2*t.natDegree):=by
 obtain⟨P,ep⟩:=m1
 have hn:H≠0:=by intro k;rw[k,natDegree_zero] at hd;omega
 have eq:H^2*((t*(B*h)).derivative+t^2*P)=t^2*zz+(H*B*t*N).derivative:=by
  rw[e,show H*B*t*(t*y+H*h)=t^2*(H*B*y)+H^2*(t*(B*h)) by ring,derivative_add,
   derivative_mul (f:=t^2),RA,zero_mul,zero_add,derivative_mul (f:=H^2),
   RA,zero_mul,zero_add]
  linear_combination -t^2*ep
 let R:=(t*(B*h)).derivative+t^2*P
 refine⟨R,?_,eq,?_,?_⟩
 ·have flat:P.derivative=0:=by
   have de:=congrArg derivative ep
   rw[derivative_add,zflat,ukK,derivative_mul,
    RA,zero_mul,zero_add,zero_add] at de
   exact(mul_eq_zero.mp de.symm).resolve_left (pow_ne_zero _ hn)
  unfold R
  rw[derivative_add,ukK,derivative_mul,RA,
   flat,mul_zero,zero_mul,zero_add,zero_add]
 ·refine⟨(B*h).derivative+t*P,?_⟩
  unfold R
  rw[derivative_mul]
  linear_combination t.derivative*B*h*CharTwo.two_eq_zero (R:=K[X])
 ·intro rn
  change H^2*R=_ at eq
  have d:=congrArg natDegree eq
  rw[natDegree_mul (pow_ne_zero _ hn) rn,natDegree_pow] at d
  have a:=natDegree_add_le (t^2*zz) (H*B*t*N).derivative
  have b:=natDegree_mul_le (p:=t^2) (q:=zz)
  rw[natDegree_pow] at b
  have c:=natDegree_derivative_le (H*B*t*N)
  have v:=natDegree_mul_le (p:=H*B*t) (q:=N)
  have w:=natDegree_mul_le (p:=H*B) (q:=t)
  have x:=natDegree_mul_le (p:=H) (q:=B)
  omega
namespace adR
variable {s} (g:s.adR) (r:f.abH)
def Mz (z:K):=L g.κ (r.l*s.wz z)
theorem md (z:K) (mn:g.Mz r z≠0):(g.Mz r z).natDegree+775156<=2*g.t.natDegree+r.l.natDegree:=by
 refine lti g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
  g.kd g.mh ?_ ?_ mn
 swap
 ·rw[coZ r]
  have jlK:=eqO (2097152-f.H.natDegree)
  have v:=bO1 (n:=5516300-3*(2097152-f.H.natDegree)) (A:=s.V)
   (fun i=>by have:=g.mass.vd i;omega) (z^q) 4
  have:=f.hd
  omega
 rw[<-r.hl]
 linear_combination r.l^4*g.dD0 z
theorem iFl (z:K) (hz:z∈S) :
  g.t^2∣f.a z*g.Mz r z+r.l*f.b z*g.t.derivative^2*(g.hz z)^2:=by
 obtain⟨k,e⟩:=s.aXf z hz
 rw[g.dn,g.boy] at e
 have eq:r.l*s.wz z=jF*(g.hz z)^4+g.t^2*(r.l*s.vz z):=by
  rw[g.fPo,<-r.hl]
  ring
 refine⟨f.a z*L g.κ (r.l*s.vz z)+g.t.derivative^2*r.l*k,?_⟩
 rw[Mz,eq,iFy _ _ _ _ _ _ g.mh]
 linear_combination g.t.derivative^2*r.l*e
theorem hHm (z:K) (hz:z∈S) :
  ∃R:K[X],R.derivative=0/\f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative /\
    f.a z*f.b z*g.Mz r z=r.l*R^2:=by
 obtain⟨R,rf,main,⟨j,je⟩,rd⟩:=iGR g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
  (r.M1 z) (r.m1 z hz) rfl g.iab (f.bd z hz) f.hd f.hu (g.nd z) (r.tight54 z hz).2.1 (r.flat1 z hz)
 refine⟨R,rf,main,?_⟩
 have dvd:g.t^2∣f.a z*f.b z*g.Mz r z+r.l*R^2:=by
  obtain⟨k,ke⟩:=g.iFl r z hz
  refine⟨f.b z*k+r.l*j^2,?_⟩
  have js:=congrArg (fun x:K[X]=>x^2) je
  rw[add_pow_char _ _ 2] at js
  linear_combination f.b z*ke+r.l*js-r.l*(g.t.derivative*f.b z*g.hz z)^2*CharTwo.two_eq_zero (R:=K[X])
 by_cases pos:0< g.t.natDegree
 ·have low:(f.a z*f.b z*g.Mz r z+r.l*R^2).natDegree<(g.t^2).natDegree:=by
   rw[natDegree_pow]
   apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
   ·by_cases mn:g.Mz r z=0
    ·rw[mn,mul_zero,natDegree_zero];omega
    have m:=g.md r z mn
    have sup:=f.support z hz
    have eu:=coZ r
    have a:=natDegree_mul_le.trans (Nat.add_le_add (f.ad z hz) (f.bd z hz))
    have bh:=f.bd z hz
    have ab:=natDegree_mul_le (p:=f.a z) (q:=f.b z)
    have b:=natDegree_mul_le (p:=f.a z*f.b z) (q:=g.Mz r z)
    omega
   ·by_cases rn:R=0
    ·rw[rn,zero_pow (by decide:2≠0),mul_zero,natDegree_zero];omega
    have a:=rd rn
    have b:=natDegree_mul_le (p:=r.l) (q:=R^2)
    rw[natDegree_pow] at b
    have:=coZ r
    omega
  have e:f.a z*f.b z*g.Mz r z+r.l*R^2=0 :=
   Classical.byContradiction fun n=>(not_lt.mpr (natDegree_le_of_dvd dvd n)) low
  exact(eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
 ·have mn:g.Mz r z=0:=by by_contra n;have:=g.md r z n;have:=r.ld;omega
  have rn:R=0:=by by_contra n;have:=rd n;omega
  rw[mn,rn,zero_pow (by decide:2≠0),mul_zero,mul_zero]
end adR
end
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthSquareR47
