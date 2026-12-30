import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTLongCaps68
section UnitTSourceMin67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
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
open ucw
local notation "emb" => (algebraMap BF64 K)
theorem u26 (data:A.AFC B r) (input:AaX A r) (x:L):
 ord x (ext (KT (A.WT B)))=0 ->
 (oM D x=1 \/udQ D x=1) ->
 ord x (ext (A.AHp B))=0:=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 rw[AGx.site_values.2.1,AGx.site_values.2.2]
 intro g0 h
 have hk:kind.isNode=1:=by
  clear * - h
  cases kind<;>norm_num [ZR.lowAllowance,ZR.threeCredit,ZR.isNode] at*
 have hh:=pr.BO2 hk
 change (data.pointNumbers x m).Np=0 at g0
 rw[g0,if_neg (by decide)] at hh
 exact hh
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67
section UnitTLongCaps68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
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
open ucw
local notation "emb" => (algebraMap BF64 K)
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end ProofsTLongCaps68
section ProofsTSharp68
section UnitTPolar67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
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
theorem EOk {kind:ZR} {n:lI}
 (p:AIk kind n) (g:n.Np=0):
 n.Np-n.W4<=0 \/1<=kind.lowAllowance \/2<=n.leading:=by
 by_cases hi:1<=kind.lowAllowance
 .exact .inr (.inl hi)
 have h0:kind.lowAllowance=0:=by clear * - hi; cases kind <;>norm_num [ZR.lowAllowance] at *
 have wi:n.Np-n.W4<=
    2*n.Xq+n.RE+kind.lowAllowance:=(ul6 p g).2.2.2.1
 have pos:=p.uiX
 have gf:=p.BmB
 have cf:=p.A1b
 have r:=p.Zd
 have dt:=p.AmH
 have p₀:=p.Cwn
 have AlY:=p.CCq
 have A9Z:=p.BJv
 have DAT:=p.Cfw
 have m:=p.Bxn
 have d:=p.CcU
 unfold lI.ATJ at d
 have k:=p.det_eq
 clear p
 omega
theorem EOl (data:A.AFC B r) (input:AaX A r) (x:L):
 ord x (ext (KT (A.WT B)))=0 ->
 ord x (ext (KT (A.WT B)))-ord x (ext R)<=0 \/
  1<=oM D x \/2<=ord x (ext (KT (D.gj 2))):=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 rw [AGx.site_values.2.1]
 exact EOk pr
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTPolar67
section UnitTSharp68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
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
private theorem K2 (A:Ym s p q R T):
  IsCoprime A.G A.Ow.den:=by
 obtain ⟨u,v,h⟩:=A.Ow.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold Ym.G Brl
 calc
  _=u*(inv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
  _=_:=by rw[unit,mul_one,h]
local notation "jK" => (algebraMap K L)
private theorem K3 (A:Ym s p q R T) (x:L):
  ord x (ext (KT LY))=0 ->
  0<ord x (ext (KT A.G)) ->
  ord x (ext (KT A.Y))=0:=by
 let a:=A.G.map jK
 let b:=A.Ow.den.map jK
 let source:=A.Y.map jK
 let γ:=(jK) A.gamma
 let M:=LY.map jK
 intro ho pos
 simp only[ucj] at ho pos ⊢
 change 0<(a.rootMultiplicity x:ℤ) at pos
 change (M.rootMultiplicity x:ℤ)=0 at ho
 change (source.rootMultiplicity x:ℤ)=0
 have an:a≠0:=by intro h;simp [h] at pos
 have Mn:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have cp:IsCoprime a b:=(K2 A).map (Polynomial.mapRingHom jK)
 have no_common (e:a.eval x=0):b.eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp
  have KG:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,en,mul_zero,add_zero] at KG
  exact zero_ne_one KG
 have eq:M.eval x*(b.eval x)^4=γ^4*source.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=>(p.map jK).eval x) A.Ow.A1h
  simpa only [M,a,b,source,γ,Ym.G,Ym.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 have me:M.eval x≠0:=by
  intro Mr
  have u:=(rootMultiplicity_pos Mn).mpr Mr
  omega
 have ge:a.eval x=0:=(rootMultiplicity_pos an).mp (by exact_mod_cast pos)
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro se
 rw[ge,se,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
 exact mul_ne_zero me (pow_ne_zero 4 (no_common ge)) eq
private theorem K4 (s:Ra D) (x:L) (y:K)
  (bn:D.gj 1≠0) (vn:ext (iV s+KT (C y))≠0)
  (vo:ord x (ext (iV s+KT (C y)))= -1):
  1<=ord x (ext (KT (D.gj 1))):=by
 have b:ext (KT (D.gj 1))≠0:=AWI (AXR bn)
 have b0:0<=ord x (ext (KT (D.gj 1))):=by rw[ucj];positivity
 apply HCw x b vn b0 (by decide:(0:ℤ)<1) (by decide) vo
 right
 rw[<-map_mul,uh8,mul_add,<-map_mul,ufR,
  us8,ufU,<-map_add,ucj]
 positivity
private theorem K5 {kind:ZR} {n:lI}
 (p:AIk kind n) (ho:kind.isNode=0)
 (AOM:0<n.Ajb ->n.AUI=0)
 (kg:1<n.tE) (r:2*n.Xq+n.RE=1)
 (g:n.Np=0) (w:n.Np-n.W4=1):
 n.leading=2/\ n.middle=0/\ n.AI5=1:=by
 have hi:kind.lowAllowance=0:=by
  clear * - ho
  cases kind<;>norm_num[ZR.lowAllowance,ZR.isNode] at*
 have al:=EOk p g
 have b:=p.Avg
 have c:=p.uiX
 have d:=p.AmH
 have f:=p.A0I
 have y:=p.A1c
 have o:=p.Zd
 have e:=p.A7M
 have z:=p.A1b
 have g0:=p.BmB
 have u:=p.CCq
 have v:=p.Cfw
 have t:=p.BJv
 have x:=p.Cwn
 have x':=p.DO5
 have q:=p.tX
 have m:=p.Bxn
 have mn:=p.CQ7
 have pe:=p.EGZ
 unfold lI.ATJ at pe
 have low:=p.HR9
 have ADK:=p.HR8
 clear p
 obtain ⟨ha,hG⟩:n.leading=2/\n.Ajb=0:=by
  clear low ADK pe m mn
  omega
 have hm:0<n.AGU:=by omega
 have he:=ADK hm
 omega
theorem Dti (data:A.AFC B r) (input:AaX A r) (x:L):
 let g:=ord x (ext (KT (A.WT B)))
 let w:=g-ord x (ext R)
 let u:=2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))
 g=0 ->u=1 ->w=1 ->ord x (ext A.AY2)<=1:=by
 intro g w u hg hu hw
 by_contra! hk
 obtain ⟨kind,site⟩:=ujT D input.Kw x
 obtain ⟨m,t⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 let n:=data.pointNumbers x m
 change n.Np=0 at hg
 change 2*n.Xq+n.RE=1 at hu
 change n.Np-n.W4=1 at hw
 change 1<n.tE at hk
 have ho:kind.isNode=0:=by
  have he:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases he with h|h
  .exact h
  have hz:=t.BO2 h
  change n.RE=(if 0<n.Np then 1 else 0) at hz
  rw[if_neg (by clear * - hg;omega)] at hz
  clear * - hu hz
  omega
 have om:=site.site_values.1.trans ho
 obtain ⟨a,b,q1⟩:=K5 t ho (K3 A x om) hk hu hg hw
 change ord x (ext (KT (D.gj 2)))=2 at a
 change ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY))=0 at b
 change ord x (ext (KT q))=1 at q1
 have rr:ord x (ext R)= -1:=by
  change n.Np-ord x (ext R)=1 at hw
  clear * - hw hg
  omega
 have ye:ord x (ext (KT (ACN (C A.eta) B.num B.den)))=1:=by
  have e:=t.A7M
  change n.RE=0\/n.RE=1 at e
  change n.RE=1
  clear * - hu e
  omega
 obtain ⟨y,d,M,st,me,_,_,_,_,_,mp,mq,_,_,_,pos,_,_,_,_,polar,_,_,wl,_,_⟩:=
  IEa A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
   data.A3X input.Tn data input.norm input.width input.Kw input.ADn x
 have iz:oM D x=0:=by clear * - st me om;omega
 let XY:=ext (KT (D.gj 2))
 let H:=ext ((D.f1.map KT).eval (iV s))
 let N:=ext (KT LY)
 let AIv:=ext R
 let tP:=ext T
 let W:=AIv^4+N*tP^4
 have an:XY≠0:=AWI (AXR D.ucc)
 have mn:N≠0:=AWI (AXR (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega))
 have me':ord x N=kind.isNode:=site.site_values.1
 obtain ⟨Hn,hSlope⟩:=data.F9v x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x N+n.RE+4*(n.W4-n.Np) at hSlope
 have HXA:ord x H=n.leading+3*kind.isNode+n.RE+
   4*(n.W4-n.Np):=by rwa [me'] at hSlope
 have Gbf:H=(XY*N^3)*W:=by
  have eq:H/XY=N^3*AIv^4+N^4*tP^4:=by
   simpa only [H,XY,N,AIv,tP,map_mul,map_pow,map_add,map_div₀] using congrArg ext input.norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=>Hn (by rw[Gbf,h,mul_zero])
 have D4E:ord x W=n.RE+4*(n.W4-n.Np):=by
  have wh:=congrArg (ord x) Gbf
  rw[Tp x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,Tp x an (pow_ne_zero 3 mn),
   Vj x mn,me'] at wh
  change ord x H=n.leading+3*kind.isNode+ord x W at wh
  linarith only[HXA,wh]
 have v3:ord x W= -3:=by
  have ye':n.RE=1:=ye
  rw[D4E,ye']
  clear * - hw
  omega
 change -(max (ord x XY+3*oM D x)
   (max (4*M+4*oM D x-d)
    (2*M+ord x XY+2*oM D x-(ord x (ext (KT (D.gj 1)))-d))))<=ord x W at wl
 change ord x XY=2 at a
 rw[v3,iz,a] at wl
 have hh:M=1:=by
  change (M+1)/2>ord x (ext (KT q))-M ->
    ord x (ext (KT q))-M-oM D x-ord x XY=2*ord x (ext R) at polar
  clear * - wl b me om iz q1 mq mp polar a rr
  omega
 obtain ⟨vn,vo⟩:=pos (by rw[hh];decide)
 have bp:=K4 s x y input.bn vn (by rw[vo,iz,hh,<-me,om];decide)
 clear * - bp om b
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSharp68
end ProofsTSharp68
