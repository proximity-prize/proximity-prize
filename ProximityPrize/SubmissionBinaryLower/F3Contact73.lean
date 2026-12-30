import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "∂" => Ou
private theorem K3 {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
 (fac:g*l=w^2*y) (e:E):
 (e^(2^3)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^4*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have al:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 wn)]
  linear_combination -g*fac
 rw[show e^(2^3)*(a^2*g)*z^2*(k^2*u)*y=e^8*a^2*z^2*k^2*u*(g*y) by norm_num;ring,al]
 field_simp
 <;>ring
theorem Rqr (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^3)):
 ∃ XP:EL,ext (A6U data)*ext (A.AHp B)*ext (KT A.Y)=
   XP^2*(ext (KT (D.gj 1)/KT LY)*ext data.direction):=by
 have fac:KT (D.gj 2)*(KT (D.gj 1)/KT LY)=A.Ow.next^2*KT A.Y:=by
  rw[<-mul_div_assoc,<-map_mul]
  exact A.Ow.factor
 have y:KT A.Y≠0:=AXR (uic A.Ow.coprime).ne_zero
 have a:=K3 (k:=A.AY2) (u:=data.direction) (a:=KT (C A.gamma))
   (z:=A.DED B) A.Ow.next_ne y data.terminalV_ne fac (KT e)
 have h:A6U data*A.AHp B*KT A.Y=
   (KT e^4*KT (C A.gamma)*KT (D.gj 2)*A.DED B*A.AY2/(A.BAv B*A.Ow.next))^2*
   (KT (D.gj 1)/KT LY*data.direction):=by
  rw[<-a,A6U,Ym.AFC.S,data.det,Zm,map_pow,mul_one,
     <-div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (KT e^4*KT (C A.gamma)*KT (D.gj 2)*A.DED B*A.AY2/(A.BAv B*A.Ow.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h
private theorem K6 {b c:EL} (n:c^2*b≠0):
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ cn]
theorem M7U (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^3)):
 ∂ (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))/
   (ext (A6U data)*ext (A.AHp B)*ext (KT A.Y))=
 ∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)/
   (ext (KT (D.gj 1)/KT LY)*ext data.direction):=by
 obtain ⟨c,h⟩:=Rqr data e Zm
 rw[h]
 apply K6
 rw[<-h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (AWI (A.ulL B)))
   (At2 (uic A.Ow.coprime).ne_zero)
theorem Jsy (data:A.AFC B r) (e:K[X]) (Zm:B.den=e^(2^3)):
 ∂ (ext (A6U data))/ext (A6U data)+(ext (A.BGx B))^4/
   ((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))=
 ∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)/
   (ext (KT (D.gj 1)/KT LY)*ext data.direction):=
 (MwA data).symm.trans (M7U data e Zm)
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "∂" => Ou
private theorem K2 (x:L) {a b f d:EL} (an:a≠0) (bn:b≠0) (fn:f≠0)
 (eq:f+1=a+b) (dn:d≠0) (sn:∂ a/a+d≠0) (fp:0<ord x f) (bp:0<ord x b):
 min (min (ord x f-1) (ord x b-1)) (ord x d)<=ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 .rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[<-add_zero (f+b),<-Z5.add_zero 1,<-add_assoc,add_right_comm f b 1,eq,add_assoc a,Z5.add_zero,add_zero]
 have dh:∂ (a+1)=∂ a:=by
  rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have pn:a+1≠0:=Z5.nz (by rw[dh];exact z)
 have lo:=ulG x fn bn (show f+b≠0 by rw[e];exact pn)
 rw[e] at lo
 have hi:0<ord x (a+1):=lt_of_lt_of_le (lt_min fp bp) lo
 have hu:=(uiJ x (one_ne_zero:(1:EL)≠0) pn (by simpa only [ord_one] using hi)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at hu
 have hd:=ugV x pn (by rw[dh];exact z)
 rw[dh] at hd
 have hl:=ulG x (div_ne_zero z an) dn sn
 rw[AOi x z an,hu] at hl
 clear * - hl hd lo;omega
theorem DAa (data:A.AFC B r) (x:L) (m:ℤ):
 ord x (ext data.direction)=(data.pointNumbers x m).W4-(data.pointNumbers x m).Np:=by
 change _=ord x (ext R)-ord x (ext (KT (A.WT B)))
 have z:=congrArg (ord x) (congrArg ext data.EKO)
 rw[map_mul,Tp x (At2 data.Ba0) (AWI data.BDp)] at z
 exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))
theorem u38 (data:A.AFC B r) (input:AaX A r) (x:L) (m:ℤ):
 ord x (ext (KT (D.gj 1)/KT LY))=(data.pointNumbers x m).middle:=by
 have mn:LY≠0:=by intro hz;have a:=ucP.udu;rw[hz,natDegree_zero] at a;omega
 rw[map_div₀,AOi x (At2 input.bn) (At2 mn)]
 rfl
theorem Mv9 (data:A.AFC B r) (input:AaX A r) (x:L) (e:K[X])
 (Zm:B.den=e^(2^3)) {f:EL} (hf:rho data=f^((2:ℕ)^0))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (dn:∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)≠0):
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.Np
 let r:=2*n.Xq+n.RE
 let w:=g-n.W4
 let l:=ext (KT (D.gj 1)/KT LY)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b<=n.middle ->
   b-(b-w)%2<=h/\
   (0<ord x f ->r+i<2*g ->
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.RE-n.leading)<=h):=by
 intro n i g t w l h b low
 have lm:ord x l=n.middle:=u38 data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[DAa data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz dn
 constructor
 .have lo:=ugV x nz dn
  have h1:ord x (l*ext data.direction)=n.middle-w:=by
    rw[Tp x (left_ne_zero_of_mul nz) (AWI data.BDp),lm,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2<=_ at lo
  dsimp only[h]
  rw[AOi x dn nz,lm,h1]
  rw[h1] at lo
  clear * - lo low;omega
 intro fp O1
 let a:=ext (A6U data)
 let c:=ext (B04 A B)
 let d:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have bn:c≠0:=AWI (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.Avg
 have ff:=pr.A0I
 have ss:=pr.Zd
 have er:=pr.AmH
 have ii:=pr.A1c
 have fr:=pr.AmB
 have co:ord x c=g+n.AOs-n.ABa:=(u2r data x).2
 have bl:g-(t+i)/2<=ord x c:=by
   rw[co]
   dsimp only[t,n,i]
   have nn:=pr.BL8
   have ni:0<=kind.lowAllowance:=by cases kind<;>decide
   clear * - hm ff ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear * - bl O1;omega
 have dc:ord x d=4*n.ABa-n.RE-n.AUI:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[d]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
     Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change (↑(4:ℕ):ℤ)*n.ABa-((↑(4:ℕ):ℤ)*0+n.RE+n.AUI)=_
  norm_num;ring
 have line:ord x d+n.middle=2*t-n.RE-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear * - ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=Jsy data e Zm
 have e1:f+1=a+c:=by
  have hh:rho data=f:=by simpa using hf
  rw[<-hh];exact uwA data
 have fn:f≠0:=by
  have hh:rho data=f:=by simpa using hf
  rw[<-hh];exact CW2 data
 have cost:=K2 x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero dn nz) fp bp
 rw[he] at cost
 dsimp only[h];rw[lm]
 clear * - cost line low bl;omega
theorem ONI (data:A.AFC B r) (input:AaX A r) (x:L) (e:K[X])
 (Zm:B.den=e^(2^3)) {f:EL} (hf:rho data=f^((2:ℕ)^2))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (gd:8∣(data.pointNumbers x m).Np) (zd:8∣(data.pointNumbers x m).kU):
 let n:=data.pointNumbers x m
 let g:=n.Np
 let t:=2*n.Xq+n.RE
 let w:=g-n.W4
 let l:=ext (KT (D.gj 1)/KT LY)
 let v:=l*ext data.direction
 let Cx:=(t-n.AVK)/2
 let F:=n.middle+w+n.AVK-n.leading-g+(Cx-Cx%2)
 let h:=ord x (∂ v/v)+ord x l
 (∂ v=0 ->F<=2*t-n.RE-n.leading/\ (n.middle-w)%2=0)/\
 (∂ v≠0 ->min F (2*t-n.RE-n.leading)<=h/\ n.middle-(n.middle-w)%2<=h):=by
 intro n g t w l v Cx F h
 have lm:ord x l=n.middle:=u38 data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[DAa data x m];dsimp only[w,g,n];omega
 have mn:LY≠0:=by intro hz;have hh:=ucP.udu;rw[hz,natDegree_zero] at hh;omega
 have ln:l≠0:=AWI (div_ne_zero (AXR input.bn) (AXR mn))
 have vn:v≠0:=mul_ne_zero ln (AWI data.BDp)
 have vo:ord x v=n.middle-w:=by rw[show v=l*ext data.direction from rfl,Tp x ln (AWI data.BDp),lm,ud];omega
 let a:=ext (A6U data)
 let c:=ext (B04 A B)
 let d:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have bn:c≠0:=AWI (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.Avg
 have ff:=pr.A0I
 have ss:=pr.Zd
 have er:=pr.AmH
 have ii:=pr.A1c
 have fr:=pr.AmB
 have co:ord x c=g+n.AOs-n.ABa:=(u2r data x).2
 have dc:ord x d=4*n.ABa-n.RE-n.AUI:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[d]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
     Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change (↑(4:ℕ):ℤ)*n.ABa-((↑(4:ℕ):ℤ)*0+n.RE+n.AUI)=_
  norm_num;ring
 have line:ord x d+n.middle=2*t-n.RE-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear * - ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=Jsy data e Zm
 have K7:t-n.AVK=2*n.ABa:=by
  dsimp only[t,n];clear * - ss er;omega
 have an:a≠0:=u39 data
 have lo (da:∂ a≠0):F<=ord x (∂ a/a)+n.middle:=by
  have de:∂ c=∂ a:=by
   have e1:f^((2:ℕ)^2)+1=a+c:=hf ▸ uwA data
   have one:∂ (1:EL)=0:=by rw[<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
   have hd:=congrArg Ou e1
   rw[ufR,ufR,one,add_zero,show (2:ℕ)^2=2*2 by decide,pow_mul,Z5.uzS] at hd
   exact (eq_neg_of_add_eq_zero_right hd.symm).trans (CharTwo.neg_eq _)
  have bc:g+n.kU-n.ABa-n.ABa%2<=ord x (∂ a):=by
   by_cases gz:g=0
   .have dc1:∂ (c+1)=∂ a:=by
     rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero,de]
    have pn:c+1≠0:=Z5.nz (by rw[dc1];exact da)
    have pc:c+1=ext (KT A.G)*ext (KT B.den)/ext (A.BGx B):=by
     dsimp only[c,B04]
     rw[map_div₀,map_mul,div_add_one nc,<-map_mul,<-map_add]
     congr 2
     rw[data.B07,add_comm (KT A.G*KT B.den),<-add_assoc,Z5.add_zero,zero_add,map_mul]
    have pd:ord x (c+1)=n.Ajb+n.kU-n.ABa:=by
     have pp:=pn
     rw[pc] at pp ⊢
     have nn:=left_ne_zero_of_mul (div_ne_zero_iff.mp pp).1
     rw[AOi x (div_ne_zero_iff.mp pp).1 nc,Tp x nn (At2 B.ASI)]
     rfl
    have h0:=ugV x pn (by rw[dc1];exact da)
    rw[dc1,pd] at h0
    have first:0<=n.Ajb:=pr.BmB
    change 8∣n.kU at zd
    clear * - gz h0 first zd;omega
   have lower:=ugV x bn (by rw[de];exact da)
   rw[de,co] at lower
   have zero:g=0\/n.kU=0:=pr.A3N
   change 8∣g at gd
   change 0<=n.AOs at fr
   clear * - lower zero gz gd fr;omega
  have oa:ord x a=n.kU+n.leading+2*(g-3*n.Xq)+n.Akp-2*n.BmC-n.RE:=(u2r data x).1
  have vv:n.BmC=n.tE-2*n.Xq:=pr.CNO
  have K8:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
  have det:n.oA=2*n.tE:=pr.det_eq
  rw[AOi x da an]
  dsimp only[F,Cx,w,t,g] at*
  clear * - bc oa vv K8 det K7;omega
 change ∂ a/a+d=∂ v/v at he
 constructor
 .intro dz
  have eq:∂ a/a=d:=by rw[dz,zero_div] at he;exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
  have da:∂ a≠0:=by intro z;rw[z,zero_div] at eq;exact nd eq.symm
  have low:=lo da
  rw[eq,line] at low
  refine ⟨low,?_⟩
  obtain ⟨y,hy⟩:=(uh9 v).mp dz
  have yn:y≠0:=by intro e;apply vn;rw[hy,e];simp
  rw[hy,Vj x yn,Nat.cast_ofNat] at vo
  clear * - vo;omega
 intro dv
 constructor
 .unfold h
  rw[lm,<-he]
  by_cases da:∂ a=0
  .rw[da,zero_div,zero_add,line];exact min_le_right _ _
  have low:=lo da
  have mm:=ulG x (div_ne_zero da an) nd (by rw[he];exact div_ne_zero dv vn)
  clear * - low mm line;omega
 have lower:=ugV x vn dv
 rw[vo] at lower
 unfold h
 rw[AOi x dv vn,lm,vo]
 clear * - lower;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "∂" => Ou
noncomputable def ux6 (A:Ym s p q R T)
 (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):EL:=
 ext (KT A.Ow.den/A.BGx B)
private theorem K4 (data:A.AFC B r) (x:L)
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.ABa ->n.ABa<n.Np ->n.AOs=0:=by
  intro n xp xl
  have ha:0<n.Ajb:=by
   have hu:=pr.DO0
   have hz:=pr.A3N
   have hd:=pr.AmB
   dsimp only[n] at*
   clear * - hu hz hd xp xl
   omega
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.Ow.den:=by
   obtain ⟨u,v,h⟩:=A.Ow.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold Ym.G Brl
   calc
    _=u*(iv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  change 0<ord x (ext (KT A.G)) at ha
  change ord x (ext (KT A.Ow.den))=0
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.Ow.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.Ow.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]
private theorem K5 (x:L) {b a h:EL} (bn:b≠0) (an:a≠0) (hn:h≠0) (hs:h=a+b):
  ((ord x h=ord x a/\ ord x h<=ord x b) \/(ord x b=ord x h/\ ord x h<=ord x a) \/
    (ord x b=ord x a/\ ord x a<=ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|eq|r
 . left;rw[(uiJ x an bn l).2];exact ⟨rfl,l.le⟩
 . right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x an bn hn⟩
 . right;left;rw[add_comm,(uiJ x bn an r).2];exact ⟨rfl,r.le⟩
def u55 (i r e w g a z u D χ xx y₀:ℤ):Prop:=
 0<=xx/\ 2*xx<=r+i/\ 0<=y₀/\ y₀<=1/\
  χ%2=0/\ -xx-1<=χ/\ (0<xx ->xx<g ->xx%2=1 ->χ= -xx-1)/\
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds/\ D+u<=χ+g) \/(χ+g=D+u/\ D+u<=ds) \/(χ+g=ds/\ ds<=D+u))
theorem Dtk (data:A.AFC B r) (x:L) (J e:K[X])
 (lB:A.WT B=J^(2^3)) (Zm:B.den=e^(2^3))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (dz:∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)=0):
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.Np
 let z:=n.kU
 let a:=n.leading
 let t:=2*n.Xq+n.RE
 let w:=g-n.W4
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (ux6 A B)=0 ->z+a+2*g-w-t-n.RE-1<=l+u)/\
 (∂ (ux6 A B)≠0 ->u55 i t n.RE w g a z u l (ord x (∂ (ux6 A B))) n.ABa n.AUI):=by
 intro n i g z a t w u l
 let h:=ext (A6U data)
 let b:=ux6 A B
 let G:=ext (KT (A.WT B))
 let d:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have dc:ord x d=4*n.ABa-n.RE-n.AUI:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[d]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
     Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change (↑(4:ℕ):ℤ)*n.ABa-((↑(4:ℕ):ℤ)*0+n.RE+n.AUI)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have log:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from Jsy data e Zm,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at log;exact nd log.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.ABa-n.RE-n.AUI:=by
   have oa:ord x h=z+a+2*(g-3*n.Xq)+n.Akp-2*n.BmC-n.RE:=
     (u2r data x).1
   have oh:=congrArg (ord x) log
   rw[AOi x dh hn,dc,oa] at oh
   have vv:n.BmC=n.tE-2*n.Xq:=pr.CNO
   have ss:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
   have det:n.oA=2*n.tE:=pr.det_eq
   dsimp only[w,t,g] at*
   clear * - oh vv ss det
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[lB,show (2:ℕ)^3=4*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ident:f+1=h+G*b:=by
   rw[<-hh,uwA]
   change _=ext (A6U data)+ext (KT (A.WT B))*ext (KT A.Ow.den/A.BGx B)
   rw[<-map_mul,<-mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg Ou ident
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[AOi x df (Z5.nz df),sub_add_cancel]
 have xn:0<=n.ABa:=pr.A1b
 have ys:n.AUI=0\/n.AUI=1:=pr.A1c
 constructor
 . intro bz
   change ∂ b=0 at bz
   rw[bz,mul_zero,add_zero] at sum
   rw[lu,sum,ds]
   clear * - xn ys
   omega
 intro db
 change ∂ b≠0 at db
 have bn:b≠0:=Z5.nz db
 have bo:ord x b=n.AOs-n.ABa:=by
   dsimp only[b,ux6]
   rw[map_div₀,AOi x (At2 A.Ow.ASI) nc];rfl
 have xx:2*n.ABa<=t+i:=by
   have lo: -i<=n.AVK:=pr.uiX
   have de:n.Xq=n.Aiw+n.ABa:=pr.AmH
   have se:n.AVK=2*n.Aiw+n.RE:=pr.Zd
   dsimp only[t];clear * - lo de se;omega
 refine ⟨xn,xx,by clear * - ys;omega,by clear * - ys;omega,?_,?_,?_,?_⟩
 . change ord x (∂ b)%2=0
   have rn:ABB b≠0:=by intro h;apply db;rw[Ou,h,zero_pow (by decide)]
   rw[Ou,Vj x rn,Nat.cast_ofNat]
   omega
 . have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.AOs:=pr.AmB
   change _<=ord x (∂ b)
   clear * - lo nn;omega
 . intro xp xl odd
   have den:n.AOs=0:=K4 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 . have gn:G≠0:=At2 data.Ba0
   have tri:=K5 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[Tp x gn db,go,add_comm g,ds,<-lu] at tri
   exact tri
end
end ProximityPrize.SubmissionBinaryLower.T60
