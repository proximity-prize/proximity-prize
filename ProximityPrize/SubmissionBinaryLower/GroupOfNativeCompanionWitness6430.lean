import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP uACv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 180000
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
private theorem u8r {D:Mt} (s:Ra D) (y:K):
  let v:=iV s+KT (C y)
  (D.f1.map KT).eval (iV s)=KT (D.gj 2)*v^4+
   KT (D.gj 1)*v^2+KT (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
private theorem K7 (a e i p:ℤ) (a0:0<=a)
  (site:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1))
  (bound:(a+3*(e-i))/2<=p):a/2+2*(e-i)<=2*p:=by
 rcases site with s|s|s<;>omega
private theorem K8 (m i c k:ℤ) (c0:0<=c)
  (bound:2*((m+1)/2)-2*i+4*c<=k):m<=k+2*i:=by omega
theorem Ym.AFC.ordinary_S_order {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  {r:K[X]} (data:A.AFC B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  -3*oM D x<=ord x (ext data.S):=by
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
 let U:=ext data.direction
 let det:=ext (udG p q r)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have CXD:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have Tne:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.BDp
 have dn:det≠0:=(_root_.map_ne_zero ext).mpr data.CHH
 have y1p:(ACN (C A.eta) B.num B.den).Separable:=uic B.coprime
 have y1n:ARw≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have z1:ord x ARw<=1:=by
  change ord x (ext (KT (ACN _ _ _)))<=1
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (y1p.map (f:=jK)) x
 have md:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:Ou M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have Md0:ord x (Ou M)=0:=by rw[md,uiZ]
 have CqP:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have slope:H=γ^4*a*M^3*ARw*U^4:=by
  simpa only [H,γ,a,M,ARw,U,map_mul,map_pow] using congrArg ext data.GVP
 have weq:W=γ^4*ARw*U^4:=by
  apply mul_left_cancel₀ (mul_ne_zero aN (pow_ne_zero 3 MN))
  have hv:=(div_eq_iff aN).mp CqP
  unfold W
  linear_combination -hv+slope
 have IFU:ord x W=ord x ARw+4*ord x U:=by
  rw[weq,Tp x (mul_ne_zero (pow_ne_zero 4 γN) y1n) (pow_ne_zero 4 Un),
   Tp x (pow_ne_zero 4 γN) y1n,Vj x γN,Vj x Un,γ0]
  ring
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  Jpf s p0 bn p q r qn p2 q2 r2 Kw ADn x
 let V:=ext (iV s+KT (C y))
 let P:=ext (KT (p+q*C y))
 let J:=ext (KT (r+q*(C y)^2))
 let cY:=ext (KT (D.f1.eval (C y)))
 let h:=ord x b-e
 have A3S:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨_,Wl,_⟩:=IAG (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=AIv) (T:=tP) x aN bN MN Tne Md Md0 CqP A3S e i m me vO cO
 change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
 have e0:0<=e:=by rcases site with s|s|s<;>rw[s.1]<;>decide
 have i0:i=0\/i=1:=by
  rcases site with s|s|s
  .exact Or.inl s.2
  .exact Or.inl s.2
  .exact Or.inr s.2
 have ie:i<=e:=by rcases site with s|s|s<;>rw[s.1,s.2]<;>decide
 have c0:0<=c:=by unfold c udQ;split<;>decide
 have α0:0<=α:=by unfold α a;rw[ucj];positivity
 have ⟨pd,qd,rd⟩:=M5E p q r (C y) p2 q2 r2
 change Ou (a*cY)=P^2 at pd
 change Ou (a*b)=AL8^2 at qd
 change Ou (b*cY)=J^2 at rd
 have pC:P=0\/(α+3*(e-i))/2<=ord x P:=by
  apply u85 x pd
  by_cases z:cY=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x aN z]
  have cz:=cO.resolve_left z
  exact Or.inr (by change _<=α+_;linarith only[cz])
 have qC:(α+e-i)/2<=ord x AL8:=
  (u85 x qd (α+e-i)
   (Or.inr (by rw[Tp x aN bN];change _<=α+_;linarith only[bh]))).resolve_left CXD
 have rC:J=0\/2*(e-i)<=ord x J:=by
  have aux:=u85 x rd (4*(e-i)) (by
   by_cases z:cY=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[Tp x bN z]
   have cz:=cO.resolve_left z
   exact Or.inr (by linarith only[cz,bh]))
  simpa only [show (4*(e-i))/2=2*(e-i) by omega] using aux
 have dEq:M^2*det=P^2+AL8*J:=G3Q p q r (C y)
 have kL:=HCi x CXD MN dn dEq (α/2+2*(e-i))
  (pC.imp_right (K7 α e i _ α0 site))
  (rC.imp_right (fun rO=>by
   have le:α<=α+e-i:=by linarith only[ie]
   have qb:α/2<=ord x AL8:=(Int.ediv_le_ediv (by decide:(0:ℤ)<2) le).trans qC
   linarith only[qb,rO]))
 rw[me] at kL
 change 2*((m+1)/2)-2*i+4*c<=ord x det at kC
 rw[IFU] at Wl
 have lower:=S2L α h m (ord x det) (ord x U) (ord x ARw) e i
  i0 e0 m0 bh (K8 m i c (ord x det) c0 kC) (by linarith only[kL]) z1 Wl
 change -3*i<=ord x (ext ((udG p q r)*data.direction))
 rw[map_mul,Tp x dn Un]
 exact lower
end
section
open Polynomial
set_option maxHeartbeats 2900000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem K3 (offset value:ℤ):
  offset-(max 0 (-value)+1)/2<=(2*offset+value)/2:=by
 obtain h|h:=le_total 0 (-value)
 .rw[max_eq_right h]
  omega
 .rw[max_eq_left h]
  omega
private theorem ICx (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0\/v<=ord x p):
  ABB (a*p/q)=0\/(ord x a+v-ord x q)/2<=ord x (ABB (a*p/q)):=by
 apply Ms0
 by_cases pz:p=0
 .exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[AOi x (mul_ne_zero an pz) qn,Tp x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz;omega)
private theorem ICv (x:F) (u:E) (h:ℤ)
  (reg:Ou u=0\/2*h<=ord x (Ou u)):
  ABB u=0\/h<=ord x (ABB u):=by
 by_cases z:ABB u=0
 .exact Or.inl z
 have dn:Ou u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h<=ord x ((ABB u)^2) at e
 rw[Vj x z] at e
 change 2*h<=2*ord x (ABB u) at e
 exact Or.inr (by omega)
theorem IAF (x:F) {b p q v M g R gamma P:E}
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:ABB (b*v)=ABB (b*p/q)+gamma*M*R/g*P)
  (e i m:ℤ) (me:ord x M=e)
  (K2:p=0\/(m+1)/2+(e-i)<=ord x p)
  (bD:Ou (b*v)=0\/2*(e-i)<=ord x (Ou (b*v))):
  ord x g-i-ord x R-(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<=ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 let d:=(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2
 have d0:0<=d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-(ord x b-e)-i);omega
 have left:=ICv x (b*v) (e-i) bD
 have right:=ICx x bn qn K2
 have row:(e-i)-d<=(ord x b+((m+1)/2+(e-i))-ord x q)/2:=by
  have h:=K3 (e-i) (ord x b-e+i+(m+1)/2-ord x q)
  rw[show -(ord x b-e+i+(m+1)/2-ord x q)=ord x q-(m+1)/2-(ord x b-e)-i by ring,
   show 2*(e-i)+(ord x b-e+i+(m+1)/2-ord x q)=ord x b+((m+1)/2+(e-i))-ord x q by ring] at h
  exact h
 have AZK:ABB (b*v)=0\/(e-i)-d<=ord x (ABB (b*v)):=
  left.imp_right (by omega)
 have Ahd:=right.imp_right (row.trans ·)
 have sum:term=ABB (b*v)+ABB (b*p/q):=by
  have bb:ABB (b*v)=ABB (b*p/q)+term:=bEq
  rw[bb,add_comm (ABB (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (sum ▸ termN) AZK Ahd
 rw[min_self,<-sum] at L
 unfold term at L
 rw[Tp x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  AOi x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  Tp x (mul_ne_zero γn Mn) Rn,Tp x γn Mn,γ0,zero_add,me] at L
 change ord x g-i-ord x R-d<=ord x P
 omega
theorem G1V (x:F) {a p q v g R gamma f Q:E}
  (an:a≠0) (qn:q≠0) (gn:g≠0) (γn:gamma≠0) (fn:f≠0)
  (Rn:R≠0) (Qn:Q≠0) (γ0:ord x gamma=0)
  (aEq:ABB (a*v)=ABB (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ) (shift:i<=e)
  (K2:p=0\/(m+1)/2+(e-i)<=ord x p)
  (aD:Ou (a*v)=0\/0<=ord x (Ou (a*v))):
  ord x f+ord x g-ord x a-ord x R-(max 0 (ord x q-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
 let term:=gamma*a*R/(f*g)*Q
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn
 let d:=(max 0 (ord x q-(m+1)/2-ord x a)+1)/2
 have d0:0<=d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-ord x a);omega
 have left:ABB (a*v)=0 \/ -d<=ord x (ABB (a*v)):=by
  have reg:Ou (a*v)=0\/2*(0:ℤ)<=ord x (Ou (a*v)):=by simpa using aD
  exact (ICv x (a*v) 0 reg).imp_right (by omega)
 have pi:p=0\/(m+1)/2<=ord x p:=K2.imp_right (by omega)
 have right:=ICx x an qn pi
 have row: -d<=(ord x a+(m+1)/2-ord x q)/2:=by
  have h:=K3 0 (ord x a+(m+1)/2-ord x q)
  rw[show -(ord x a+(m+1)/2-ord x q)=ord x q-(m+1)/2-ord x a by ring,
   mul_zero,zero_add,zero_sub] at h
  exact h
 have sum:term=ABB (a*v)+ABB (a*p/q):=by
  have aa:ABB (a*v)=ABB (a*p/q)+term:=aEq
  rw[aa,add_comm (ABB (a*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (sum ▸ termN) left (right.imp_right (row.trans ·))
 rw[min_self,<-sum] at L
 unfold term at L
 rw[Tp x (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn,
  AOi x (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn),
  Tp x (mul_ne_zero γn an) Rn,Tp x γn an,Tp x fn gn,γ0,zero_add] at L
 change ord x f+ord x g-ord x a-ord x R-d<=ord x Q
 omega
theorem RiH (x:F) {a b p q v M g R gamma f P Q:E}
  (an:a≠0) (bn:b≠0) (qn:q≠0) (vn:v≠0)
  (mn:M≠0) (gn:g≠0) (γn:gamma≠0) (fn:f≠0) (pn:P≠0) (Qn:Q≠0)
  (γ0:ord x gamma=0)
  (line:q*v+p=M*a*(gamma*R)^2)
  (bEq:ABB (b*v)=ABB (b*p/q)+gamma*M*R/g*P)
  (aEq:ABB (a*v)=ABB (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ) (me:ord x M=e) (shift:i<=e) (m0:0<=m)
  (IFT:ord x v=e-i-m) (deep:ord x q<m)
  (K2:p=0\/(m+1)/2+(e-i)<=ord x p)
  (bD:Ou (b*v)=0\/2*(e-i)<=ord x (Ou (b*v)))
  (aD:Ou (a*v)=0\/0<=ord x (Ou (a*v))):
  2*ord x R=ord x q-m-i-ord x a/\
   ord x g-i-ord x R-
    (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<=ord x P/\
   ord x f+ord x g-ord x a-ord x R-
    (max 0 (ord x q-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
 have Dzl:p=0\/ord x q+ord x v<ord x p:=K2.imp_right (by rw[IFT];omega)
 obtain ⟨Rn,rO⟩:=F9p x qn vn mn an γn γ0 line Dzl
 rw[me,IFT] at rO
 refine ⟨by omega,?_,?_⟩
 .exact IAF x bn qn mn gn γn Rn pn γ0 bEq e i m me K2 bD
 .exact G1V x an qn gn γn fn Rn Qn γ0 aEq e i m shift K2 aD
end
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem uo9 (D:Mt) (Kw:∀ i,D.k i<=3)
  (s:Finset L) (h:uil D⊆s):
  (∑ x∈s,udQ D x)=(D.n3:ℤ):=by
 unfold udQ
 rw[<-Finset.sum_filter]
 have eq:s.filter (·∈uil D)=uil D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one,RiA D Kw]
end
section
open scoped Classical
open Polynomial ubl ubY ucB ucP uACv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
noncomputable def ui8 (D:Mt):Finset L:=
 (Finset.univ.filter fun i:I=>D.k i=1).map
  (⟨fun i=>jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
noncomputable def uem (D:Mt) (x:L):ℤ:=
 if x∈ui8 D then 1 else 0
theorem urE (D:Mt) (s:Finset L) (h:ui8 D⊆s):
  (∑ x∈s,uem D x)=(D.n1:ℤ):=by
 unfold uem
 rw[<-Finset.sum_filter]
 have eq:s.filter (·∈ui8 D)=ui8 D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold ui8 Mt.n1
 rw[Finset.card_map]
private theorem K6 (D:Mt) (j:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain j)):
  uem D x=(if D.k j=1 then 1 else 0):=by
 unfold uem ui8
 have iff:x∈Finset.map (⟨fun i:I=>jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
   (Finset.univ.filter fun i:I=>D.k i=1)↔D.k j=1:=by
  rw[Finset.mem_map]
  constructor
  .rintro ⟨a,ha,hx⟩
   change jK (BinaryIRSProfile.domain a)=x at hx
   rw[ix] at hx
   have eq:=BinaryIRSProfile.domain.injective ((jK).injective hx)
   subst a
   exact (Finset.mem_filter.mp ha).2
  .intro k
   exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,ix.symm⟩
 simp only[iff]
theorem Ym.AFC.S_order_lower {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  {r:K[X]} (data:A.AFC B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  4*udQ D x-3*oM D x+uem D x<=ord x (ext data.S):=by
 have lower:=data.ordinary_S_order A B p0 bn qn p2 q2 r2 Tn norm Kw ADn x
 by_cases node:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 .obtain ⟨j,ix⟩:=node
  rw[upg D j x ix,K6 D j x ix]
  by_cases three:D.k j=3
  .have lower:=data.order_three_S_order A B p2 q2 r2 j three (ADn j) x ix
   have nonneg:0<=oM D x:=by unfold oM;split<;>omega
   simp only[three,show (3:ℕ)≠1 by decide,ite_true,ite_false]
   omega
  by_cases one:D.k j=1
  .have lower:=data.order_one_S_order A B bn qn p2 q2 r2 j one x ix
   have al:oM D x=1:=by
    unfold oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   simp only[one,show (1:ℕ)≠3 by decide,ite_true,ite_false,al]
   omega
  simp only[three,one,ite_false]
  omega
 .rw[u6F D x node]
  have zero:uem D x=0:=by
   unfold uem ui8
   apply if_neg
   intro h
   obtain ⟨j,_,h⟩:=Finset.mem_map.mp h
   exact node ⟨j,h.symm⟩
  rw[zero]
  omega
theorem Ym.AFC.S_degree_lower {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  {r:K[X]} (data:A.AFC B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  4*(D.n3:ℤ)-2*(D.n1:ℤ)-3*(D.n0:ℤ)<=Mb data.S:=by
 classical
 let u:=ext data.S
 let support:=(ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
 let s:=support∪(uil D∪ui8 D)
 have sub:support⊆s:=Finset.subset_union_left
 have K9:ui8 D⊆s:=Finset.subset_union_right.trans Finset.subset_union_right
 have tri:uil D⊆s:=Finset.subset_union_left.trans Finset.subset_union_right
 have ord:=ujp u s (Finset.subset_union_left.trans sub) (Finset.subset_union_right.trans sub)
 change (∑ x∈s,ubQ.ord x (ext data.S))=Mb (ext data.S) at ord
 rw[uec jK data.S data.S_ne] at ord
 have bb:=Finset.sum_le_sum (s:=s) (fun x _=>data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm Kw ADn x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.mul_sum,
  ord,uo9 D Kw s tri,urE D s K9] at bb
 have A1e:=umP D s
 push_cast at A1e
 omega
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem uyd (p:K[X]) (pn:p≠0):ext (KT p)≠0:=
 (_root_.map_ne_zero ext).mpr (fun z=>
  pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z)))
theorem u0v (D:Mt) (x:L):
  0<=uem D x/\uem D x<=oM D x:=by
 unfold uem oM
 split
 .rename_i hx
  obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
  have one:=(Finset.mem_filter.mp hj).2
  have mem:x∈uxJ D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
  rw[if_pos mem];decide
 .split<;>decide
private theorem K5 (v:E) (x:L) (y z:K) (m:ℤ) (pos:0<m)
  (vn:ext (v+KT (C y))≠0) (vo:ord x (ext (v+KT (C y)))= -m):
  ext (v+KT (C z))≠0/\ord x (ext (v+KT (C z)))= -m:=by
 have eq:ext (v+KT (C z))=ext (v+KT (C y))+ext (KT (C (z-y))):=by
  rw[map_sub,map_sub,map_sub,map_add,map_add];ring
 rw[eq]
 by_cases h:ext (KT (C (z-y)))=0
 .rw[h,add_zero];exact ⟨vn,vo⟩
 obtain ⟨n,o⟩:=uiJ x vn h (by rw[vo,uiZ];omega)
 exact ⟨n,o.trans vo⟩
private theorem K4 (x:L) (u:K) (ix:x=jK u) (a c w:K[X])
  (hc:(X-C u)^2∣c) (hw:w^2=(a*c).derivative):
  ext (KT w)=0\/1<=ord x (ext (KT w)):=by
 obtain ⟨d,hd⟩:=hc
 have Adi:w.eval u=0:=by
  have he:=congrArg (Polynomial.eval u) hw
  rw[hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
   derivative_mul,derivative_pow] at he
  simpa using he
 by_cases wz:w=0
 .left;rw[wz,map_zero,map_zero]
 right
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 have hv:0<w.rootMultiplicity u:=(rootMultiplicity_pos wz).mpr Adi
 omega
private theorem IAa (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0\/s<=2*ord x p) (rB:r=0\/s<=ord x q+ord x r):
  s-2*ord x M<=ord x k:=by
 have pb:p^2=0\/s<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[Vj x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0\/s<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn] at m
 omega
theorem IEe {D:Mt} (s:Ra D)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (x:L) (y:K) (e m:ℤ)
  (me:ord x (ext (KT LY))=e) (m0:0<=m)
  (mq:m<=2*ord x (ext (KT q)))
  (positive:0<m->ext (iV s+KT (C y))≠0/\
   ord x (ext (iV s+KT (C y)))=e-oM D x-m)
  (b:uem D x=1) (cond:ord x (ext (KT (D.gj 2)))=0\/0<m):
  m+1<=ord x (ext (udG p q r))-4*udQ D x+
   2*oM D x:=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have ic:oM D x=1:=if_pos
  (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩)
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (KT LY))=1:=ulo x ⟨j,ix⟩
 have mn:ext (KT LY)≠0:=uyd _ (fun h=>by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (KT (p+q*z))
 let J:=ext (KT (r+q*z^2))
 have both:(P=0\/m+1<=2*ord x P)/\
   (J=0\/m+1<=ord x (ext (KT q))+ord x J):=by
  by_cases hm:0<m
  .obtain ⟨vn,vo⟩:=positive hm
   have ee:e=1:=me.symm.trans loc
   rw[ee,ic,sub_self,zero_sub] at vo
   obtain ⟨vn',vo'⟩:=K5 (iV s) x y (D.y j) m hm vn vo
   obtain ⟨hp,hr⟩:=ICq s j one p q r p2 q2 r2 x ix vn'
   rw[vo'] at hp hr
   dsimp only[P,J,z]
   exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
  .have a:=cond.resolve_right hm
   have reg:(D.gj 2).eval (BinaryIRSProfile.domain j)≠0:=by
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a
    intro h
    have hj':0<(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j):=
     (rootMultiplicity_pos D.ucc).mpr h
    omega
   have dbl:=uAYP.SUg s j one reg R T norm
   obtain ⟨pp,rr⟩:=urZ p q r z p2 q2 r2
   have hp:=K4 x _ ix _ _ _ dbl pp
   have hr:=K4 x _ ix _ _ _ dbl rr
   dsimp only[P,J]
   exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
 have bound:=IAa x (uyd _ qn) mn kn
  (G3Q p q r z) (m+1) both.1 both.2
 rw[cc,ic]
 omega
theorem ICz {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
  (A:Ym s p q R T) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:uem D x=1)
  (a:ord x (ext (KT (D.gj 2)))=1)
  (k:ord x (ext (udG p q r))-4*udQ D x= -2):
  0<=ord x (ext R):=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (KT LY))=1:=ulo x ⟨j,ix⟩
 have mn:ext (KT LY)≠0:=uyd _ (fun h=>by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (KT (p+q*z))
 let V:=ext (iV s+KT z)
 let Q:=ext (KT q)
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have qn':=uyd _ qn
 have SP:Q*V=0\/1<=ord x (Q*V):=by
  by_cases zero:V=0
  .left;rw[zero,mul_zero]
  right
  rw[Tp x qn' zero]
  change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=ICq s j one p q r p2 q2 r2 x ix zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (KT (r+q*z^2)))+ord x V at hr
  have h:=IAa x qn' mn kn (G3Q p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<=ord x Q+ord x (ext (KT (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0\/1<=ord x P:=by
  by_cases zero:p+q*z=0
  .left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have Adi:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr Adi
  unfold P
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (KT (C A.gamma))
 have gn:γ≠0:=uyd _ (C_ne_zero.mpr A.AoP)
 have go:ord x γ=0:=uiZ x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (KT LY)*ext (KT (D.gj 2))*(γ*ext R)^2:=by
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.shifted_odd_plane_equations qn (D.y j)).1
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) SP ph
 rw[eq,Tp x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),Tp x mn an,
  Vj x (mul_ne_zero gn rn),Tp x gn rn] at w
 clear * - w a go loc
 omega
