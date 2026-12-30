import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import Mathlib.Data.Nat.Find
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem u41 (x:L) (γ:K) (γn:γ≠0) (d source BSN:K[X])
  (sep:source.Separable) (Gn:BSN≠0)
  (loc:LY*d^4=(C γ)^4*source+BSN^4) (node:ord x (ext (KT LY))=1):
  ord x (ext (KT source))=(if 0<ord x (ext (KT BSN)) then 1 else 0):=by
 let μ:=jK γ
 let yy:=(source.map jK).eval x
 let gg:=(BSN.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have Mp:(LY.map jK).rootMultiplicity x=1:=by
  rw[ucj] at node
  exact_mod_cast node
 have CXL:(LY.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,CXL,zero_mul] at h
 change 0=μ^4*yy+gg^4 at h
 have Yhi:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have YN:=(sep.map (f:=jK)).ne_zero
 have GgX:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
 rw[ucj,ucj]
 by_cases z:gg=0
 .have yp:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have M9f:=(rootMultiplicity_pos YN).mpr yp
  have Gpk:=(rootMultiplicity_pos GgX).mpr z
  rw[if_pos (by exact_mod_cast Gpk)]
  omega
 .have yp:yy≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
theorem Mr4 {D:Mt} (s:Ra D) (y:K):
  let v:=iV s+KT (C y)
  (D.f1.map KT).eval (iV s)=KT (D.gj 2)*v^4+
   KT (D.gj 1)*v^2+KT (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
theorem IEa {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (data:A.AFC B r)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (y:K) (e m:ℤ),
   let a:=ord x (ext (KT (D.gj 2)))
   let h:=ord x (ext (KT (D.gj 1)))-e
   let o:=ord x (ext A.Ow.next)
   let g:=ord x (ext (KT A.G))
   let KI:=ord x (ext (KT (A.WT B)))
   let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
   let AQK:=ord x (ext (KT A.Y))
   let i:=oM D x
   let θ:=ord x (ext (KT q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (udG p q r))
   let XC:= -ord x (ext (ud5 s q r))
   let GWx:=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
   let V:=ext (iV s+KT (C y))
   let cY:=ext (KT (D.f1.eval (C y)))
   ((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1))/\
   ord x (ext (KT LY))=e/\
   0<=a/\ -i<=h/\ -i<=o/\a+h=2*o+AQK/\θ=o+2*g/\
   0<=m/\m+4*udQ D x<=2*θ/\2*((m+1)/2)-2*i+4*udQ D x<=k/\
   XC<=max 0 (2*m-θ)+2*i/\
   (V=0\/e-i-m<=ord x V)/\(0<m->V≠0/\ord x V=e-i-m)/\
   (cY=0\/3*(e-i)<=ord x cY)/\
   (z=0\/z=1)/\(AQK=0\/AQK=1)/\o=2*ord x (ext B.next)+z/\
   ((m+1)/2>θ-m->θ-m-i-a=2*ρ)/\
   min ((m+1)/2) (θ-m)-i<=a+2*ρ/\
   g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)/\
   (-GWx<=ord x (ext R^4+ext (KT LY)*ext T^4))/\
   (-(GWx+1)<=4*ord x (ext T))/\
   (e=1->AQK=(if 0<g then 1 else 0)/\z=(if 0<KI then 1 else 0)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let AL8:=ext (KT q)
 let M:=ext (KT LY)
 let H:=ext ((D.f1.map KT).eval (iV s))
 let g:=ext (KT A.G)
 let BbK:=ext (KT (A.WT B))
 let yf:=ext (KT A.Y)
 let ARw:=ext (KT (ACN (C A.eta) B.num B.den))
 let f₁:=ext A.Ow.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=oM D x
 let c:=udQ D x
 let γ:=ext (KT (C A.gamma))
 let AIv:=ext R
 let tP:=ext T
 let W:=AIv^4+M*tP^4
 let zd:=ext (KT B.den)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have CXD:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have DQO:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have Rne:AIv≠0:=(_root_.map_ne_zero ext).mpr Rn
 have Tne:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have zdN:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.ASI)
 have Etq:=(A.uln B bn width).1
 have EIV:BbK≠0:=(_root_.map_ne_zero ext).mpr (nz _ Etq)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.FWo bn width).1
 have yp:A.Y.Separable:=uic A.Ow.coprime
 have y1p:(ACN (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have y1n:ARw≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have qR:AL8=f₁*g^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [AL8,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>CXD (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have CE7:=congrArg (ord x) qR
 rw[Tp x fN (pow_ne_zero _ gn),Vj x gn] at CE7
 change ord x AL8=ord x f₁+2*ord x g at CE7
 have GeU:ext A.Q=f₂*BbK^2:=by
  have h:A.Q=B.next*(KT (A.WT B))^2:=B.tX
  simpa only [f₂,BbK,map_mul,map_pow] using congrArg ext h
 have D1W:=congrArg (ord x) GeU
 rw[Tp x DQO (pow_ne_zero _ EIV),Vj x EIV] at D1W
 change ord x (ext A.Q)=ord x f₂+2*ord x BbK at D1W
 have FJ5:f₁=f₂^2*ARw:=by
  have h:=B.factor
  simpa only [f₁,f₂,ARw,map_mul,map_pow] using congrArg ext h
 have Cxk:=congrArg (ord x) FJ5
 rw[Tp x (pow_ne_zero _ DQO) y1n,Vj x DQO] at Cxk
 change ord x f₁=2*ord x f₂+ord x ARw at Cxk
 have ab:a*b=M*(f₁^2*yf):=by
  have aa:KT (D.gj 2)*KT (D.gj 1)=KT LY*udN D:=by
   unfold udN
   rw[mul_comm (KT LY),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.Ow.factor] at aa
  have h:KT (D.gj 2)*KT (D.gj 1)=KT LY*(A.Ow.next^2*KT A.Y):=aa
  simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
 have abO:=congrArg (ord x) ab
 rw[Tp x aN bN,Tp x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  Tp x (pow_ne_zero _ fN) yn,Vj x fN] at abO
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
 have md:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:Ou M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have Md0:ord x (Ou M)=0:=by rw[md,uiZ]
 have CqP:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have z0 (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have FyA:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (KT P))=0\/ord x (ext (KT P))=1:=by
  rw[ucj]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  Mr3 s p0 bn p q r qn p2 q2 r2 Kw ADn x
 let V:=ext (iV s+KT (C y))
 let P:=ext (KT (p+q*C y))
 let cY:=ext (KT (D.f1.eval (C y)))
 let h:=ord x b-e
 let A2Q:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have A3S:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (Mr4 s y)
 obtain ⟨Wn,Wl,To⟩:=IAG (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=AIv) (T:=tP) x aN bN MN Tne Md Md0 CqP A3S e i m me vO cO
 obtain ⟨l₀,AVr,_⟩:=A.shifted_odd_plane_equations qn y
 have line:AL8*V+P=M*a*(γ*AIv)^2:=by
  simpa only [AL8,V,P,M,a,γ,AIv,map_add,map_mul,map_pow] using congrArg ext l₀
 have pO':P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=Jiv (a:=a) (p:=P) (q:=AL8) (v:=V) (M:=M) (gamma:=γ) (R:=AIv)
  x aN CXD MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have bd:ABB (b*V)=ABB (b*P/AL8)+γ*M*AIv/g*ext A.P:=by
  have e:=congrArg ext AVr
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P AL8]
  simpa only [b,V,P,AL8,γ,M,AIv,g,map_add,map_mul,map_div₀] using e
 have payB (Pn:A.P≠0):=
  IAF x bN CXD MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have Pn:A.P≠0:=by
  intro z
  have exp:=A.B07 B
  rw[z] at exp
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.Cpz)) exp.symm
 have low:=(A.u15 bn x).1
 refine ⟨y,e,m,site,me,FyA,bh,low,factor,CE7,m0,mθ,kC,uC,vO,positive,cO,
  bo _ y1p,bo _ yp,Cxk,polar.2,polar.1,payB Pn,Wl,To,?_⟩
 intro en
 have order:ord x M=1:=me.trans en
 have GYs:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
 have GYt:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
 exact ⟨u41 x A.gamma A.AoP A.Ow.den A.Y A.G yp
  (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) GYs order,
  u41 x A.gamma A.AoP B.den _ _ y1p Etq GYt order⟩
end
section
open Polynomial ubl ubY ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
theorem HC7 {F:Type*} [Field F] [CharP F 2]
  (a b:F[X]) (an:a≠0) (bn:b≠0) (dn:(a*b).derivative≠0) (S:Finset F):
  (∑ x∈S,((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2))<=(a*b).derivative.natDegree:=by
 have jJ (x:F) (_:x∈S):
   ((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2)<=
    ((a*b).derivative.rootMultiplicity x:ℤ):=by
  have d:=(IES x (a*b) (mul_ne_zero an bn) dn).1
  rw[rootMultiplicity_mul (mul_ne_zero an bn)] at d
  push_cast at d
  omega
 have d:=uj9 (a*b).derivative S
 have e:(∑ x∈S,((a*b).derivative.rootMultiplicity x:ℤ))<=(a*b).derivative.natDegree:=by exact_mod_cast d
 exact (Finset.sum_le_sum jJ).trans e
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] LY
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
end Ym
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem u8l (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
  IsCoprime (A.WT B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold WT Brl
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
theorem M4y (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (bn:D.gj 1≠0) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  ∃ j:ℕ,∃ a e:K[X],j<=19/\a≠0/\e≠0/\IsCoprime a e/\
   A.WT B=a^(2^j)/\B.den=e^(2^j)/\(a*e).derivative≠0:=by
 obtain ⟨gn,gd⟩:=A.uln B bn width
 let Level (j:ℕ):Prop:=∃ a e:K[X],A.WT B=a^(2^j)/\B.den=e^(2^j)
 have base:Level 0:=⟨A.WT B,B.den,by simp⟩
 have bound (j:ℕ) (h:Level j):j<=19:=by
  obtain ⟨a,e,ACX,AM1⟩:=h
  have deg:=gd
  rw[ACX,AM1,natDegree_pow a (2^j),natDegree_pow e (2^j)] at deg
  have dvd:=Nat.dvd_sub (dvd_mul_right (2^j) a.natDegree) (dvd_mul_right (2^j) e.natDegree)
  rw[show (2:ℕ)^j*a.natDegree-(2:ℕ)^j*e.natDegree=524288 by omega] at dvd
  have le:(2:ℕ)^j<=2^19:=Nat.le_of_dvd (by decide:0<524288) dvd
  by_contra! BN9
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) BN9)) le
 let j:=Nat.findGreatest Level 19
 have jh:j<=19:=Nat.findGreatest_le _
 obtain ⟨a,e,ACX,AM1⟩:Level j:=Nat.findGreatest_spec (by decide:0<=19) base
 have hp:0<(2:ℕ)^j:=by positivity
 have an:a≠0:=fun z=>gn (by rw[ACX,z,zero_pow (Nat.ne_of_gt hp)])
 have en:e≠0:=fun z=>B.ASI (by rw[AM1,z,zero_pow (Nat.ne_of_gt hp)])
 have ad:a∣A.WT B:=by rw[ACX];simpa only [pow_one] using pow_dvd_pow a hp
 have ed:e∣B.den:=by rw[AM1];simpa only [pow_one] using pow_dvd_pow e hp
 have WU:=((A.u8l B).of_isCoprime_of_dvd_left ad).of_isCoprime_of_dvd_right ed
 refine ⟨j,a,e,jh,an,en,WU,ACX,AM1,?_⟩
 intro z
 obtain ⟨az,ez⟩:=(Mwq WU).mp z
 obtain ⟨a',aR⟩:=(uiP _).mp az
 obtain ⟨e',eR⟩:=(uiP _).mp ez
 have next:Level (j+1):=by
  refine ⟨a',e',?_,?_⟩
  .rw[ACX,aR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  .rw[AM1,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
 have h:=Nat.le_findGreatest (bound _ next) next
 change j+1<=j at h
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Ym
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 580000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable def uf0 (j:ℕ) (a:K[X]) (x:L):ℤ:=
 ((2^j:ℕ):ℤ)*(((a.map jK).rootMultiplicity x:ℤ)-((a.map jK).rootMultiplicity x:ℤ)%2)
private theorem K2 (a:K[X]) (an:a≠0) (j:ℕ) (x:L):
  ord x (ext (KT (a^(2^j))))=((2^j:ℕ):ℤ)*(ord x (ext (KT a))):=by
 have non:ext (KT a)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff KT (IsFractionRing.injective K[X] E)).mpr an)
 rw[map_pow,map_pow,Vj x non]
theorem uk9 (j:ℕ) (a:K[X]) (an:a≠0) (x:L):
  let H:=((2^j:ℕ):ℤ)
  let g:=ord x (ext (KT (a^(2^j))))
  let charge:=uf0 j a x
  0<=g/\g%H=0/\charge=H*(g/H-(g/H)%2)/\
   0<=charge/\g-H<=charge/\(g<=0\/H<=g)/\(g<=H\/2*H<=g):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let n:ℤ:=(a.map jK).rootMultiplicity x
 have hn:0<=n:=by positivity
 have hp:0<H:=by positivity
 have g:ord x (ext (KT (a^(2^j))))=H*n:=by
  rw[K2 a an,ucj]
 change 0<=ord x (ext (KT (a^(2^j))))/\
  ord x (ext (KT (a^(2^j))))%H=0/\
  uf0 j a x=H*(ord x (ext (KT (a^(2^j))))/H-
   (ord x (ext (KT (a^(2^j))))/H)%2)/\_
 rw[g]
 have div:H*n/H=n:=Int.mul_ediv_cancel_left _ (ne_of_gt hp)
 have mod:(H*n)%H=0:=by rw[Int.mul_emod_right]
 have e0:0<=n-n%2:=by omega
 have e1:n-1<=n-n%2:=by omega
 refine ⟨mul_nonneg hp.le hn,mod,?_,mul_nonneg hp.le e0,?_,?_,?_⟩
 .rw[div]
  rfl
 .have b:=mul_le_mul_of_nonneg_left e1 hp.le
  change H*n-H<=H*(n-n%2)
  linarith only[b]
 .rcases eq_or_lt_of_le hn with e|e
  .left
   rw[<-e,mul_zero]
  .right
   have h:1<=n:=by omega
   simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
 .by_cases h:n<=1
  .left
   simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
  .right
   have e:2<=n:=by omega
   simpa only [mul_comm H (2:ℤ)] using mul_le_mul_of_nonneg_left e hp.le
theorem S2R (j:ℕ) (level:4<=j) (az z:ℤ)
  (p:az=((2^(j-4):ℕ):ℤ)*z):
  16*az<=5*((2^j:ℕ):ℤ)\/6*((2^j:ℕ):ℤ)<=16*az:=by
 have e:(2:ℕ)^j=16*2^(j-4):=by
  rw[<-show (2:ℕ)^4=16 by decide,<-pow_add,Nat.add_sub_of_le level]
 have w:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast e
 have pos:0<=16*((2^(j-4):ℕ):ℤ):=by positivity
 by_cases h:z<=5
 .left
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*z:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*5:=mul_le_mul_of_nonneg_left h pos
   _=_:=by ring
 .right
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*6:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*z:=mul_le_mul_of_nonneg_left (by omega) pos
   _=_:=by ring
