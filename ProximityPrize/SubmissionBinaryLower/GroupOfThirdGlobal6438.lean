import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 900000
attribute [local irreducible] LY
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => extend (algebraMap K L)
noncomputable def urW (D:Mt):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=2/\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0 \/
   (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)
noncomputable def uo7 (D:Mt):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=2/\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0 \/(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)/\
  (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0
noncomputable def u2S (D:Mt):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=1/\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0/\
  (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4/\
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0
def uhd (i v r w g:ℤ):ℤ:=
 if g=0 then 0 else max 0 (2*r-w+2*i-4*v)
noncomputable def upo {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
  (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q) (x:L):ℤ:=
 uhd (oM D x) (udQ D x)
    (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B)))
    (ord x (ext (KT (A.WT B)))-ord x (ext R))
    (ord x (ext (KT (A.WT B))))
noncomputable def uqW {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
  (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):ℤ:=
 ∑ x∈AAa (ext (KT (A.WT B))),upo A B x
theorem GAl {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
  (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (S:Finset L) (sg:AAa (ext (KT (A.WT B)))⊆S):
  (∑ x∈S,upo A B x)=uqW A B:=by
 symm
 apply Finset.sum_subset sg
 intro x _ hx
 let g:=ext (KT (A.WT B))
 have e:=yA g (insert x (AAa g)) (Finset.subset_insert _ _)
 rw[Finset.sum_insert hx,yA g _ (Finset.Subset.refl _)] at e
 have e0:ord x g=0:=by omega
 unfold upo uhd
 exact if_pos e0
noncomputable def SV {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
  (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (r:K[X]):ℕ->ℚ
 | 0=>1
 | 1=>((D.Mg:ℤ)-5242874:ℤ)
 | 2=>D.Mg
 | 3=>((D.n0+D.n1:ℕ):ℤ)
 | 4=>D.n0
 | 5=>D.n1
 | 6=>D.n3
 | 7=>(Finset.univ.filter fun i:BinaryIRSProfile.Index=>D.k i=2/\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
 | 8=>((D.gj 2).natDegree:ℤ)
 | 9=>(((D.gj 1).natDegree:ℤ)-2097152:ℤ)
 | 10=>Mb (udG p q r)
 | 11=>Mb (KT q*ud5 s q r)
 | 12=>((max 0 (Mb (iV s)-wY):ℤ):ℚ)
 | 13=>Mb (ABB (udN D))
 | 14=>Mb R
 | 15=>Mb A.Ow.next
 | 16=>(A.Ow.den.natDegree:ℤ)
 | 17=>Mb A.P
 | 18=>Mb (ABB A.Ow.next)
 | 19=>Mb B.next
 | 20=>(urW D).card
 | 22=>(u2S D).card
 | 23=>(uqW A B:ℤ)
 | 24=>(uo7 D).card
 | 25=>(uiU.Bmr D).card
 | _=>0
noncomputable def Iay {D:Mt} (s:Ra D) (p q r:K[X]):E:=
 (ud5 s q r*udG p q r)⁻¹
structure OJA (x:ℕ->ℚ) (g d k cost v s y:ℤ):Prop where
 Omz:(g:ℚ)=524288+(x 18-x 19)/2
 Omy:(d:ℚ)=(x 17+x 19)/2
 TGI:(k:ℚ)=x 10/2
 TFn:(cost:ℚ)=1048576+x 13-x 11-x 10
 TGJ:(v:ℚ)=x 10/2-(x 17+x 19)
 LJ2:(s:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2)
 Om0:(y:ℚ)=x 15-2*x 19
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem MsC (data:A.AFC B r)
  (bn:D.gj 1≠0) (qn:q≠0) (p0:s.P0≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  OJA (SV A B r)
   (Mb (KT (A.WT B))) (Mb (A.AZE B))
   (Mb A.AY2) (Mb (Iay s p q r))
   (Mb (A.BAv B)) (Mb data.S)
   (Mb (KT (ACN (C A.eta) B.num B.den))):=by
 let x:=SV A B r
 have dq:=(A.uln B bn width).2
 have odd:=congrArg Mb B.odd_eq
 have ed:=AXR B.ASI
 rw[uc8 B.next_ne (pow_ne_zero 2 ed),udA ed,
  AAJ] at odd
 have g:(Mb (KT (A.WT B)):ℚ)=524288+(x 18-x 19)/2:=by
  rw[AAJ,dq]
  change ((524288+B.den.natDegree:ℕ):ℚ)=524288+
   ((Mb (ABB A.Ow.next):ℚ)-(Mb B.next:ℚ))/2
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) odd
  push_cast at e
  push_cast
  linarith only[e]
 obtain ⟨_,dd,kk⟩:=data.signed_degree_rows bn qn q2 width
 have d:(Mb (A.AZE B):ℚ)=(x 17+x 19)/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) dd
  push_cast at e
  change (Mb (A.AZE B):ℚ)=
   ((Mb A.P:ℚ)+(Mb B.next:ℚ))/2
  linarith only[e]
 have k:(Mb A.AY2:ℚ)=x 10/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) kk
  push_cast at e
  change (Mb A.AY2:ℚ)=(Mb (udG p q r):ℚ)/2
  linarith only[e]
 have on:ABB (udN D)≠0:=by
  rw[A.Ow.odd_eq]
  exact mul_ne_zero A.Ow.next_ne (pow_ne_zero 2 (AXR A.Ow.ASI))
 have un:=ukT s p0 q r q2 r2
 have cost:(Mb (Iay s p q r):ℚ)=1048576+x 13-x 11-x 10:=by
  have u:=uc8 (AXR qn) un
  rw[AAJ,utm bn q qn q2 width on] at u
  unfold Iay
  rw[inv_eq_one_div,ufz one_ne_zero (mul_ne_zero un data.CHH),uc8 un data.CHH]
  have one:Mb (1:E)=0:=by simp[Mb]
  rw[one]
  have z:=congrArg (fun a:ℤ=>(a:ℚ)) u
  push_cast at z ⊢
  change (0:ℚ)-((Mb (ud5 s q r):ℚ)+
   (Mb (udG p q r):ℚ))=
   1048576+(Mb (ABB (udN D)):ℚ)-
    (Mb (KT q*ud5 s q r):ℚ)-
    (Mb (udG p q r):ℚ)
  linarith only[z]
 have v:(Mb (A.BAv B):ℚ)=x 10/2-(x 17+x 19):=by
  unfold Ym.BAv
  rw[ufz data.C6Z (pow_ne_zero 2 data.ASI),udA data.ASI]
  push_cast
  linarith only[k,d]
 have sd:(Mb data.S:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2):=by
  have ee:=(data.direction_degrees bn width).2
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) ee
  push_cast at e
  change (Mb data.S:ℚ)=(Mb (udG p q r):ℚ)+
   (Mb R:ℚ)-(524288+
   ((Mb (ABB A.Ow.next):ℚ)-(Mb B.next:ℚ))/2)
  linarith only[e]
 have yd:(Mb (KT (ACN (C A.eta) B.num B.den)):ℚ)=x 15-2*x 19:=by
  rw[AAJ]
  change ((ACN (C A.eta) B.num B.den).natDegree:ℚ)=
   (Mb A.Ow.next:ℚ)-2*(Mb B.next:ℚ)
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) (A.Jrb B)
  push_cast at e
  linarith only[e]
 exact ⟨g,d,k,cost,v,sd,yd⟩
end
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
structure AaX (A:Ym s p q R T) (r:K[X]):Prop where
 p0:s.P0≠0
 bn:D.gj 1≠0
 qn:q≠0
 p2:p^2=(D.gj 2*D.gj 0).derivative
 q2:q^2=(D.gj 2*D.gj 1).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 Tn:T≠0
 norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
  (KT LY)^3*R^4+(KT LY)^4*T^4
 width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403
 Kw:∀ i,D.k i<=3
 ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
theorem IEf (x:L):
  uem D x<=oM D x:=by
 unfold uem oM
 by_cases h:x∈ui8 D
 .obtain ⟨i,hi,hx⟩:=Finset.mem_map.mp h
  have hki:D.k i=1:=(Finset.mem_filter.mp hi).2
  rw[ite_eq_left h,ite_eq_left]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩
 .rw[ite_eq_right h]
  split<;>decide
theorem u6G (data:A.AFC B r) (input:AaX A r)
  {x:L} {kind:ZR} (AGx:BYj D x kind)
  {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  ugh.YC kind.lowAllowance (uem D x) kind.threeCredit n.tE
   (2*n.Xq+n.RE) n.RE (n.Np-n.W4):=by
 dsimp only
 obtain ⟨_,hi,hv⟩:=AGx.site_values
 have one:=IEf (D:=D) x
 rw[hi] at one
 have BtH:0<=uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.Kw input.ADn x
 rw[hi,hv] at hs
 let n:=data.pointNumbers x m
 change AIk kind n at pr
 change ugh.YC kind.lowAllowance (uem D x) kind.threeCredit n.tE
  (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
 change 4*kind.threeCredit-3*kind.lowAllowance+uem D x<=n.Akp at hs
 obtain ⟨hr,_,hk,_,_,_,hi01,CTn,_,_⟩:=uod pr
 have hie:kind.lowAllowance+kind.threeCredit<=1:=by
  cases kind<;>decide
 have e01:=pr.A7M
 have rn:0<=2*n.Xq+n.RE:=by
  by_cases g0:n.Np=0
  .exact (ul6 pr g0).2.1
  have gp:0<n.Np:=lt_of_le_of_ne pr.Awx (Ne.symm g0)
  by_cases hc:n.ABa<n.Np
  .exact (ukb pr gp hc).2.2.1
  .have hh:=(unb pr gp (le_of_not_gt hc)).2.1
   have i1:kind.lowAllowance<=1:=by omega
   have gp1:1<=n.Np:=by omega
   linarith only[hh,i1,gp1]
 refine ⟨by omega,one,BtH,by omega,hie,by omega,by omega,by omega,rn,hk,?_⟩
 have hS:=pr.BTx
 have hK:=pr.det_eq
 omega
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem uqq:
  (B.den.natDegree:ℚ)=(SV A B r 18-SV A B r 19)/2:=by
 have h:=congrArg Mb B.odd_eq
 have dn:=AXR B.ASI
 rw[uc8 B.next_ne (pow_ne_zero 2 dn),udA dn,AAJ] at h
 have hr:=congrArg (fun i:ℤ=>(i:ℚ)) h
 push_cast at hr
 change (B.den.natDegree:ℚ)=
  ((Mb (ABB A.Ow.next):ℚ)-(Mb B.next:ℚ))/2
 linarith only[hr]
theorem umx:
  ((ACN (C A.eta) B.num B.den).natDegree:ℚ)=LV (SV A B r):=by
 have e:=congrArg (fun i:ℤ=>(i:ℚ)) (A.Jrb B)
 push_cast at e
 change ((ACN (C A.eta) B.num B.den).natDegree:ℚ)=
  (Mb A.Ow.next:ℚ)-2*(Mb B.next:ℚ)
 linarith only[e]
theorem u5t:
  (Mb A.P:ℚ)+(Mb B.next:ℚ)+LV (SV A B r)=
   QY (SV A B r):=by
 let x:=SV A B r
 change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19
 ring
end
section
open ube BetaKernel.Table ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem u7r (data:A.AFC B r) (input:AaX A r):
  DD2 (SV A B r):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩:=input
 have On:ABB (udN D)≠0:=by
  rw[A.Ow.odd_eq]
  exact mul_ne_zero A.Ow.next_ne (pow_ne_zero _ (AXR A.Ow.ASI))
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=Mb Kd
 let AS6:=KT q*ud5 s q r
 let e:=Mb AS6
 let ε:=max 0 (Mb (iV s)-wY)
 let φ:=Mb (ABB (udN D))
 let ρ:=Mb R
 let AHl:=Mb A.Ow.next
 let dy:ℤ:=A.Ow.den.natDegree
 let dp:=Mb A.P
 let AHT:=Mb B.next
 let fo:=Mb (ABB A.Ow.next)
 let x:=SV A B r
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<=D.Mg:=by
  have h:=D.ARc
  change 5242875<=D.Mg+1 at h
  omega
 have CE8:=utm bn q qn q2 width On
 have kN:Kd≠0:=data.CHH
 have Ba9:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at CE8
  unfold t
  omega
 have US:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at h
  unfold t
  omega
 have AY6:φ=AHl+2*dy:=by
  have eq:=congrArg Mb A.Ow.odd_eq
  have dn:=AXR A.Ow.ASI
  rw[uc8 A.Ow.next_ne (pow_ne_zero _ dn),udA dn,AAJ] at eq
  exact eq
 have BT4:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.Mg+1-5242875 at e
  unfold a t
  omega
 have DeM:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.Mg+1-3145725 at e
  unfold h t
  omega
 have FJx:terminalSmall.uhg x:=by change (0:ℚ)<=D.n0;positivity
 have L9:terminalSmall.uhV x:=by change (0:ℚ)<=D.n1;positivity
 have Gbh:terminalSmall.uhZ x:=by change (0:ℚ)<=D.n3;positivity
 have LI:terminalSmall.uhl x:=by change (a:ℚ)<=(t:ℚ);exact_mod_cast BT4
 have K6:terminalSmall.uhW x:=by change (h:ℚ)+2<=(t:ℚ);exact_mod_cast DeM
 have LC:terminalSmall.uhN x:=by
  change (0:ℚ)<=(ε:ℚ)
  exact_mod_cast (le_max_left (0:ℤ) (Mb (iV s)-wY))
 have K7:terminalSmall.uhP x:=by
  change (k:ℚ)+(ε:ℚ)+5<=2*(t:ℚ)
  exact_mod_cast US
 have K8:terminalSmall.uhX x:=by
  change 2*(φ:ℚ)+(ε:ℚ)+3<=2*(t:ℚ)
  exact_mod_cast Ba9
 have K9:terminalSmall.uhh x:=by
  change (φ:ℚ)=(AHl:ℚ)+2*(dy:ℚ)
  exact_mod_cast AY6
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.B07 B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (AXR data.Cpz)) eq.symm
 have Rn:R≠0:=data.A3X
 have degree:=MsC data bn qn p0 q2 r2 width
 have F8t:=degree.LJ2
 change (Mb data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(AHT:ℚ))/2) at F8t
 have Kj:terminalSmall.uhY x:=by
  change (AHT:ℚ)<=(fo:ℚ)
  have eq:=congrArg Mb B.odd_eq
  have dn:=AXR B.ASI
  rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,
   AAJ] at eq
  have lower:AHT<=fo:=by
   change fo=AHT+2*(B.den.natDegree:ℤ) at eq
   omega
  exact_mod_cast lower
 have L5:terminalSmall.uhi x:=by
  change 2*(dp:ℚ)+(AHl:ℚ)+1<=(a:ℚ)+(h:ℚ)
  have b:=A.JnD bn Pn
  have LL:2*dp+AHl+1<=a+h:=by unfold a h dp AHl;linarith only[b]
  exact_mod_cast LL
 have Iko:terminalSmall.uhj x:=by
  change (e:ℚ)=2*(AHl:ℚ)+2*(dy:ℚ)+(dp:ℚ)+(-(fo:ℚ))+2*(ρ:ℚ)
  have b:=(data.signed_degree_rows bn qn q2 width).1
  have z:=congrArg (fun n:ℤ=>(n:ℚ)) b
  push_cast at z
  change (e:ℚ)=1048576+(φ:ℚ)+(AHl:ℚ)+(dp:ℚ)-(AHT:ℚ)+
   2*(Mb data.S:ℚ)-2*(k:ℚ) at z
  have LP:(φ:ℚ)=(AHl:ℚ)+2*(dy:ℚ):=by exact_mod_cast AY6
  linarith only[z,F8t,LP]
 have L6:terminalSmall.uhk x:=by
  change (a:ℚ)+((AHl:ℚ)-2*(AHT:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(AHT:ℚ))/2))+
   2097176<=9*(t:ℚ)
  have b:=Int.cast_le (R:=ℚ).mpr (data.resultant_degree_cap p2 q2 r2)
  push_cast at b
  have tQ:(t:ℚ)=(D.Mg:ℚ)-5242874:=by unfold t;push_cast;rfl
  rw[tQ]
  have b':((D.gj 2).natDegree:ℚ)+(AHl:ℚ)-2*(AHT:ℚ)+4*(Mb data.S:ℚ)+2097176<=9*((D.Mg:ℚ)-5242874):=b
  have aQ:(a:ℚ)=((D.gj 2).natDegree:ℚ):=Int.cast_natCast _
  rw[aQ]
  linarith only[b',F8t]
 have Sk:terminalSmall.IZk x:=by
  have lim:=A.JnE bn qn Pn Rn p2 q2 width On
  rcases lim with lim|lim
  .left
   change (dp:ℚ)+(ρ:ℚ)<=(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ))
   have h:2*(dp+ρ)<=2*dy+t-4:=lim
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  .right
   change (dp:ℚ)+(ρ:ℚ)<=(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
   have z:4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=lim
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 have AHX:terminalSmall.LFZ x:=by
  have CJh:=H9Y s r r2
  have FGz:=ukT s p0 q r q2 r2
  have h:=G3P s q r qn FGz CE8 CJh
  rcases h with first|second
  .left
   change (e:ℚ)<=(φ:ℚ)+(t:ℚ)-4
   have h:e<=φ+t-4:=first
   exact_mod_cast h
  .right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast second
 have polar:terminalSmall.LG3 x:=by
  have FGz:=ukT s p0 q r q2 r2
  have EN:AS6≠0:=mul_ne_zero (AXR qn) FGz
  let b:=KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4
  have cn':=AXR (C_ne_zero.mpr ue4.2.1)
  have an:=AXR D.ucc
  have rel:AS6=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have Ec8:Mb b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    AAJ,AAJ,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (rel ▸ EN)
  rw[<-rel,Ec8] at hd
  have h:=le_max_iff.mp hd
  rcases h with h|h
  .left
   change (e:ℚ)<=(k:ℚ)
   exact_mod_cast h
  .right
   change (e:ℚ)<=2*(a:ℚ)+4*(ρ:ℚ)
   exact_mod_cast h
 have odd:2*x 18+1<=x 15:=by
  change 2*(Mb (ABB A.Ow.next):ℚ)+1<=(Mb A.Ow.next:ℚ)
  exact_mod_cast u5M _ A.FD2
 have sr:Azt x:=by
  have z:=Ym.AFC.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm Kw ADn
  have hz:=Int.cast_le (R:=ℚ).mpr z
  push_cast at hz
  unfold Azt Nc
  change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ)<=
   x 10+x 14-(524288+(x 18-x 19)/2)
  linarith only[hz,degree.LJ2]
 exact ⟨FJx,L9,Gbh,LC,LI,K6,K7,K8,K9,
  Kj,L5,Iko,L6,odd,Sk,AHX,polar,sr⟩
private theorem Lg {F:Type*} [Field F] (a:F[X]) (an:a≠0):
  (uby.Px a).natDegree<=a.natDegree:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have gn:g≠0:=by
  intro z
  exact an (by rwa [z,zero_dvd_iff] at ga)
 have eq:g*uby.Px a=a:=
  EuclideanDomain.mul_div_cancel' gn ga
 exact natDegree_le_of_dvd ⟨g,eq.symm.trans (mul_comm _ _)⟩ an
theorem G3z:
  ((uby.Px (D.gj 2)).natDegree:ℚ)<=SV A B r 8:=by
 change ((uby.Px (D.gj 2)).natDegree:ℚ)<=
  (((D.gj 2).natDegree:ℤ):ℚ)
 rw[Int.cast_natCast]
 exact Nat.cast_le.mpr (Lg _ D.ucc)
end
section
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
theorem SOx {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b c a1:ℤ)
  (b0:0<=a1) (bi:a1<=kind.lowAllowance)
  (slo:4*kind.threeCredit-3*kind.lowAllowance+a1<=2*n.tE-
   (n.Np-n.W4)):
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G ->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  b % 2=0 ->
  44*v-50*δ+4*a1<=20*K+15*r-20*w-5*e+5*c:=by
 intro H r w δ v G K e AQT Ab2 hc BYz hb_ev
 change 4*v-3*δ+a1<=2*K-w at slo
 change a1<=δ at bi
 obtain ⟨hH16,hH16d,hH3,_⟩:=BhO j hj
 obtain ⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 pr.Awx AQT hc
 obtain ⟨DQW,HsC,Etr,BQq,Ep8,he1,B1X,CTn,hv1,FlR⟩:=uod pr
 have DSy:e=0\/e=1:=pr.A7M
 have GYT:0<=e:=by rcases DSy with h' | h'<;>linarith only[b0,bi,h']
 have CRc:e<=1:=by rcases DSy with h' | h'<;>linarith only[b0,bi,h']
 have ha0:0<=n.leading:=pr.BL8
 have Iie:0<=δ:=by rcases B1X with h' | h'<;>linarith only[b0,bi,h']
 rcases hG_cases with hG0 | hG_pos_cases
 ·
  obtain ⟨ho0,hr0,FnN,Cyb,_,Gch⟩:=ul6 pr hG0
  rcases CTn with hv0 | hv1'
  .rcases B1X with Ap5 | Bds
   .rcases DSy with he0 | Bp3
    .linarith only[b0,bi,hc0,BQq,Cyb,hr0,hv0,Ap5,he0]
    .have hr1:=he1 Ap5 Bp3
     have FR0:1<=n.AI5:=by
      have:=pr.tX;have:=pr.BmB
      have:=pr.Zd;omega
     by_cases h2w:2*w>r
     .have hsg:=Ep8 (by linarith only[b0,bi,h2w,Ap5])
      linarith only[b0,bi,hc0,hsg,Cyb,hr1,FR0,hv0,Ap5,Bp3]
     .linarith only[b0,bi,hc0,BQq,h2w,hr1,hv0,Ap5,Bp3]
   .have he0:=FnN Bds
    linarith only[b0,bi,hc0,BQq,Cyb,hr0,hv0,Bds,he0]
  .obtain ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
   obtain ⟨hr2,hwle0,_⟩:=Gch hv1'
   linarith only[b0,bi,hc0,h2Kw,hr2,hwle0,hv1',Ap5,CRc]
 ·
  have CyY:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,h',hH16]
  have hz0:n.kU=0:=by rcases pr.A3N with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases CTn with hv0 | hv1'
   .rcases B1X with Ap5 | Bds
    .rcases DSy with he0 | Bp3
     .linarith only[b0,bi,hc0,BQq,hwr,hv0,Ap5,he0]
     .have hr1:=he1 Ap5 Bp3
      have FR0:1<=n.AI5:=by
       have:=pr.tX;have:=pr.BmB
       have:=pr.uiX;have:=pr.Zd;omega
      by_cases h2w:2*w>r
      .have hsg:=Ep8 (by linarith only[b0,bi,h2w,Ap5])
       linarith only[b0,bi,hc0,hsg,hwr,hr1,FR0,hv0,Ap5,Bp3]
      .linarith only[b0,bi,hc0,BQq,h2w,hr1,hv0,Ap5,Bp3]
    .linarith only[b0,bi,hc0,BQq,hwr,hv0,Bds,CRc]
   .obtain ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2<=r:=by
     by_cases hC:n.ABa<G
     .exact (ukb pr CyY hC).2.2.2.2 hv1'
     .push Not at hC
      have F1v:=(unb pr CyY hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,F1v,h',hH16,Ap5]
    linarith only[b0,bi,hc0,h2Kw,hwr,hr2,hv1',Ap5,CRc]
  ·
   push Not at hwr
   have Pjj:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,h',hH16]
   obtain ⟨hC,huC,EeK,hr0,hmain_or_corner⟩:=uwK pr (by omega) hwr
   rcases hmain_or_corner with ⟨Bmj,CRx,EI5,h2K,h5w,FnD⟩ |
     ⟨Bds,hv0,FKZ,FJ9,FHx,_,_⟩
   .rcases hG_pos_cases with hGH | hG2H
    ·
     have Iex:b<=4\/6<=b:=by omega
     rcases Iex with hb4 | hb6
     .have Frz:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[b0,bi,BYz,hz0,Bmj,hGH]
      have F1k:H*b<=4*H:=by nlinarith only[hb4,hH16]
      have Fry:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[b0,bi,Frz,h2K,Bmj,hGH,F1k]
      rcases CTn with hv0 | hv1'
      .rcases B1X with Ap5 | Bds
       .by_cases HZ8:1<=n.leading
        .linarith only[b0,bi,hGH,hH16,hc0,Bmj,h2K,Fry,HZ8,hv0,Ap5,CRc]
        .have EMt:n.leading=0:=by omega
         rcases DSy with he0 | Bp3
         .linarith only[b0,bi,hGH,hH16,hc0,Bmj,h2K,Fry,EMt,hv0,Ap5,he0]
         .have L8:w % 2=1:=by
           have Lo:r % 2=1:=by dsimp only[r];omega
           have MDt:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:w=2*H-r:=by linarith only[b0,bi,Bmj,hGH,EMt]
           omega
          have K5:=FnD Ap5 L8
          have K4:8*H+2<=10*r:=by
           linarith only[b0,bi,Frz,K5,Bmj,hGH,EMt,F1k]
          linarith only[b0,bi,hGH,hH16,hc0,Bmj,K5,K4,EMt,hv0,Ap5,Bp3]
       .linarith only[b0,bi,hGH,hH16,hc0,Bmj,h2K,Fry,ha0,hv0,Bds,CRc,slo,Frz,F1k]
      .have ⟨Ap5,ha1,h2Kw,_,_⟩:=hv1 hv1'
       have K4:8*H+14<=10*r:=by
        linarith only[Frz,h2Kw,Bmj,hGH,ha1,F1k]
       linarith only[b0,bi,hGH,hH16,hc0,Bmj,h2Kw,K4,ha1,hv1',Ap5,CRc]
     .have I7y:6*H+4*r-4*w<=4*K:=by
       have I70:6*H<=H*b:=by nlinarith only[hb6,hH16]
       linarith only[b0,bi,I70,BYz,hz0]
      let t:=3*r-2*H
      have Et4:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[b0,bi,EI5,Bmj,hGH]
      have h5a:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[b0,bi,h5w,Bmj,hGH]
      have O1v:t % 3≠0:=M51 r H hH3
      have K2:25*t-40*n.leading-5*e<=20*K+15*r-20*w-5*e:=by
       dsimp only[t];linarith only[b0,bi,I7y,Bmj,hGH]
      rcases CTn with hv0 | hv1'
      .rcases B1X with Ap5 | Bds
       .by_cases ht16:16<=t
        .linarith only[b0,bi,hc0,K2,h5a,ht16,hv0,Ap5,GYT,CRc]
        .rcases DSy with he0 | Bp3
         .have Lq:t % 2=0:=by
           have Hr8:r % 2=0:=by dsimp only[r];omega
           have MDt:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           exact this
          have K3:t=2\/t=4\/t=8\/t=10\/t=14:=by omega
          rcases K3 with h' | h' | h' | h' | h'
          .have CqH:n.leading<=1:=by omega
           linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,he0]
          .have CqH:n.leading<=2:=by omega
           linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,he0]
          .have CqH:n.leading<=5:=by omega
           linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,he0]
          .have CqH:n.leading<=6:=by omega
           linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,he0]
          .have CqH:n.leading<=8:=by omega
           linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,he0]
         .by_cases ht5:5<=t
          .linarith only[b0,bi,hc0,K2,h5a,ht5,hv0,Ap5,Bp3]
          .have K3:t=1\/t=2\/t=4:=by omega
           rcases K3 with h' | h' | h'
           .have CqH:n.leading<=0:=by omega
            linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,Bp3]
           .have CqH:n.leading<=1:=by omega
            linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,Bp3]
           .have CqH:n.leading<=2:=by omega
            linarith only[b0,bi,hc0,K2,h',CqH,hv0,Ap5,Bp3]
       .have Bp3:=FlR CyY Bds
        linarith only[b0,bi,hc0,K2,Et4,h5a,ha0,hv0,Bds,Bp3]
      .have ⟨Ap5,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[b0,bi,hc0,K2,Et4,h5a,ha1,hv1',Ap5,CRc]
    .have ⟨hc23,_⟩:=hG_2H hG2H
     let t:=3*r-2*G
     have Et4:n.leading-δ+4*v<=t:=by
      dsimp[t];linarith only[b0,bi,EI5,Bmj]
     have h5a:5*n.leading<=3*t-2*e+5*δ+2:=by
      dsimp[t];linarith only[b0,bi,h5w,Bmj]
     have par:(t-e)%2=0:=by
      dsimp[t,r,e]
      omega
     rcases CTn with hv0 | hv1'
     .have MG: -12*δ<=5*t-6*n.leading-3*e:=by
       clear * - Et4 h5a par DSy B1X ha0 hv0
       clear_value t
       have cases:t<=1\/2<=t:=by omega
       rcases cases with ht|ht<;>rcases B1X with h|h<;>rcases DSy with x|x<;>omega
      dsimp[t] at MG
      linarith only[b0,bi,MG,hc23,Bmj,h2K,hv0,slo]
     .have ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
      dsimp[t] at Et4 h5a
      linarith only[b0,bi,hc23,Bmj,ha0,h2Kw,Et4,h5a,hv1',Ap5,CRc]
   .linarith only[b0,bi,hc0,Bds,hv0,FKZ,FJ9,FHx,CRc,slo]
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def u9x (AEy lU AE7 AEq mY AHD ADw AJi:ℚ):Prop:=
 10*524288-10*AEy+(15/2:ℚ)*lU<=
  5*AE7+(15/2:ℚ)*AEq-(15/8:ℚ)*mY+25*AHD-25*ADw-5*AJi
private theorem Ln (i b v K d e w c:ℤ)
  (bi:b<=i) (iv:i+v<=1) (ev:2∣c)
  (row:44*v-50*i+4*b<=20*K+15*(2*d+e)-20*w-5*e+5*c):
  50*v-50*i+10*b<=20*K+15*(2*d+e)-20*w-5*e+5*c:=by
 obtain ⟨k,rfl⟩:=ev
 omega
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma LR (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem MsD
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (Gpw:Ou root=0):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  u9x AEy lU AE7 AEq mY AHD ADw ((D.n1:ℤ):ℚ):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.ASI
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (KT e)) ^ (2 ^ (j-2))≠0:=pow_ne_zero _ (lift _ (LR _ en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<-BFC,z,zero_pow (by decide)])
 have FIC:upA A B j e AeR≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=>FIC (by rw[BG0,hz,zero_pow (by positivity)])
 have IbB:∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 Gpw
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let ON:Finset L:=
  ((AAa gV ∪ AAa rV) ∪ (AAa kV ∪ AAa dV)) ∪
  (AAa yV ∪ (uil D ∪ ui8 D))
 have BYw:AAa gV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfc:AAa rV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfb:AAa kV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfa:AAa dV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfd:AAa yV ⊆ ON:=by intro x hx;simp[ON,hx]
 have DaY:uil D ⊆ ON:=by intro x hx;simp[ON,hx]
 have L7:ui8 D ⊆ ON:=by intro x hx;simp[ON,hx]
 have BXJ:∀ x∈ON,
   50*udQ D x-50*oM D x+10*uem D x<=
    20*ord x kV+15*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-5*ord x yV+
    5*uf0 j J x:=by
  intro x _
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  obtain ⟨_,hδ_eq,hv_eq⟩:=AGx.site_values
  rw[hδ_eq,hv_eq]
  have BbE:=uk9 j J Jn x
  have Brx:=uk9 j e en x
  dsimp only at BbE Brx
  rw[<-lB] at BbE
  rw[<-Zm] at Brx
  have AQT:H∣(data.pointNumbers x m).Np:=
   Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
  have Ab2:H∣(data.pointNumbers x m).kU:=
   Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
  have BLB:uf0 j J x=
    (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have Da4:((2 ^ j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have st:=ucl.u6G data
   ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩ AGx pr
  have hc2:2∣uf0 j J x:=by
   have hh:2∣H:=dvd_trans (by decide:(2:ℤ)∣16) (BhO j level).2.1
   rw[BLB]
   exact dvd_sub (dvd_trans hh AQT) (dvd_mul_of_dvd_left hh _)
  apply Ln _ _ _ _ _ _ _ _ st.bi st.iv hc2
  exact SOx pr j level (ord x root) (uf0 j J x)
   (uem D x) st.bn st.bi st.so AQT Ab2 BLB BYz (IbB x)
 have ACa:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  yA gV ON BYw,yA rV ON Bfc,
  yA kV ON Bfb,yA dV ON Bfa,
  yA yV ON Bfd] at ACa
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have FRe:
   80*524288-80*Mb R+60*(B.den.natDegree:ℤ)<=
    40*Mb (udG p q r)+
    60*(Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+
    200*((D.n0+D.n1:ℕ):ℤ)-200*(D.n3:ℤ)-40*(D.n1:ℤ):=by
  rw[urE D ON L7,BmS,hdG,hdY,hdR] at ACa
  linarith only[ACa,CiY,Cxz,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr FRe
 push_cast at hQ
 unfold u9x
 push_cast
 linarith only[hQ]
