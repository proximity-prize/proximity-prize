import ProximityPrize.SubmissionBinaryLower.ContactLog72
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
private def K2 (x:L) (u:EL) (j:ℤ):Prop:=u=0 \/j<=ord x u
private theorem K3 {x:L} {u v:EL} {j:ℤ} (a:K2 x u j) (b:K2 x v j):K2 x (u+v) j:=by
 rcases a with rfl|ha
 .rwa[zero_add]
 rcases b with rfl|hb
 .rw[add_zero];exact .inr ha
 by_cases hu:u=0
 .rw[hu,zero_add];exact .inr hb
 by_cases hv:v=0
 .rw[hv,add_zero];exact .inr ha
 by_cases nn:u+v=0
 .exact .inl nn
 exact .inr ((le_min ha hb).trans (ulG x hu hv nn))
private theorem K5 (x:L) {a b c p q r k:EL}
 (an:a≠0) (bn:b≠0) (qn:q≠0) (kn:k≠0) (c0:K2 x c 0)
 (ao:ord x a=0) (bm:0<=ord x b)
 (triangle:a*r^2+b*p^2+c*q^2=0) (Hrl:p^2+q*r=k^2)
 (lo:ord x k<ord x q) (odd:(ord x q-ord x k)%2=1):2<=ord x b:=by
 by_contra! small
 have d2:a*r^2+b*q*r+c*q^2=b*k^2:=by
  linear_combination triangle+b*Hrl -(b*p^2)*CharTwo.two_eq_zero (R:=EL)
 have bk:ord x (b*k^2)=ord x b+2*ord x k:=by rw[Tp x bn (pow_ne_zero 2 kn),Vj x kn];simp
 have K6:=mul_ne_zero bn (pow_ne_zero 2 kn)
 have cq (j:ℤ) (j0:j<=2*ord x q):K2 x (c*q^2) j:=by
  by_cases cn:c=0
  .left;rw[cn,zero_mul]
  right
  rw[Tp x cn (pow_ne_zero 2 qn),Vj x qn,Nat.cast_ofNat]
  have:=c0.resolve_left cn
  omega
 have above (hr:r=0 \/ord x k<ord x r):False:=by
  have goal:K2 x (a*r^2+b*q*r) (2*ord x k+2):=by
   by_cases rn:r=0
   .left;simp[rn]
   have:=hr.resolve_left rn
   apply K3
   .right;rw[Tp x an (pow_ne_zero 2 rn),Vj x rn,Nat.cast_ofNat];omega
   right;rw[Tp x (mul_ne_zero bn qn) rn,Tp x bn qn];omega
  have u:=K3 goal (cq _ (by omega))
  rw[d2] at u
  have:=u.resolve_left K6
  omega
 have rn:r≠0:=fun e=>above (.inl e)
 have diff:q*r=(p+k)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination Hrl -(p^2)*CharTwo.two_eq_zero (R:=EL)
 have nn:p+k≠0:=by intro e;apply mul_ne_zero qn rn;rw[diff,e];simp
 have eq:=congrArg (ord x) diff
 rw[Tp x qn rn,Vj x nn,Nat.cast_ofNat] at eq
 have lt:ord x r<ord x k:=by
  have:=not_or.mp (show ¬(r=0\/ord x k<ord x r) from above)
  omega
 have mid:K2 x (b*q*r) (2*ord x r+1):=by
  right;rw[Tp x (mul_ne_zero bn qn) rn,Tp x bn qn];omega
 have hk:K2 x (b*k^2) (2*ord x r+1):=.inr (by omega)
 have u:=K3 (K3 mid (cq _ (by omega))) hk
 have K4:b*q*r+c*q^2+b*k^2=a*r^2:=by
  linear_combination -d2+(b*q*r+c*q^2)*CharTwo.two_eq_zero (R:=EL)
 rw[K4] at u
 have impossible:=u.resolve_left (mul_ne_zero an (pow_ne_zero 2 rn))
 rw[Tp x an (pow_ne_zero 2 rn),Vj x rn,Nat.cast_ofNat] at impossible
 omega
theorem M1w (data:A.AFC B r) (input:AaX A r) (x:L)
  (AOM:ord x (ext (KT LY))=0) (ADK:ord x (ext (KT (D.gj 2)))=0)
  (lo:ord x (ext A.AY2)<ord x (ext (KT q)))
  (odd:(ord x (ext (KT q))-ord x (ext A.AY2))%2=1):
  2<=ord x (ext (KT (D.gj 1))):=by
 have dz:D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[input.r2,input.p2,input.q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have tri:=congrArg (fun a=>ext (KT a)) dz
 simp only[map_add,map_mul,map_pow,map_zero] at tri
 have nz:LY≠0:=by intro y;have h:=ucP.udu;rw[y,natDegree_zero] at h;omega
 have det:=data.det
 unfold udG at det
 have eq:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (AXR nz))).mp det)
 rw[<-mul_pow] at eq
 simp only[map_add,map_mul,map_pow] at eq
 have kn:=mul_ne_zero (AWI data.C6Z) (At2 nz)
 have ko:ord x (ext A.AY2*ext (KT LY))=ord x (ext A.AY2):=by
  rw[Tp x (AWI data.C6Z) (At2 nz),AOM,add_zero]
 refine K5 x (At2 D.ucc) (At2 input.bn) (At2 input.qn) kn ?_ ADK ?_ tri eq
    (by rwa[ko]) (by rwa[ko])
 .right;rw[ucj];exact Int.natCast_nonneg _
 rw[ucj];exact Int.natCast_nonneg _
theorem Jld (data:A.AFC B r) (input:AaX A r) (x:L)
 {kind:ZR} {m:ℤ} (atx:BYj D x kind)
 (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 n.Np=8 ->2*n.Xq+n.RE=6 ->
 n.Np-n.W4=10 ->n.tE=5 ->kind.lowAllowance=0 ->
 n.leading=0 ->n.RE=0 ->3<=n.middle:=by
 intro n hg hr _ hw hi ha he
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind<;>first | rfl | exact False.elim (h rfl)
  have no:n.RE=if 0<n.Np then 1 else 0:=pr.BO2 h1
  rw[hg,if_pos (by decide)] at no
  omega
 have t:n.AVK=2*n.Aiw+n.RE:=pr.Zd
 have d:n.Xq=n.Aiw+n.ABa:=pr.AmH
 have non: -kind.lowAllowance<=n.AVK:=pr.uiX
 have cl:min (n.Ajb+n.kU) (n.Np+n.AOs)<=n.ABa:=pr.DZf
 have cu:min n.ABa (n.Np+n.AOs)<=n.Ajb+n.kU:=pr.DO0
 have fd:0<=n.AOs:=pr.AmB
 have cc:n.Np=0\/n.kU=0:=pr.A3N
 have wr:n.AI5=n.AVK+2*n.Ajb:=pr.tX
 have dq:n.AI5=6:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=M1w data input x om ha
 have m2:2<=n.middle:=by
  change ord x (ext (KT q))=6 at dq
  change ord x (ext A.AY2)=5 at hw
  specialize mm (by omega) (by omega)
  change 2<=ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY))
  omega
 have e:n.leading+n.middle=2*n.AVK+n.AUI:=pr.A0I
 have y:n.AUI=0 \/n.AUI=1:=pr.A1c
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
