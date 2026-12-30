import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
set_option Elab.async false
set_option linter.all false
section UnitPDCPole48
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 350000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
private theorem nz (p:F[X]) (pn:p≠0):ι p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr pn
theorem u84 (A:E) (j:ℕ):
  (∃ B:E,A=B^(2^j)) \/
   ∃ i<j,∃ B:E,Ou B≠0/\A=B^(2^i):=by
 induction j generalizing A with
 | zero=>exact Or.inl ⟨A,by simp⟩
 | succ j ih=>
  by_cases h:Ou A=0
  .obtain ⟨B,e⟩:=(uh9 A).mp h
   rcases ih B with ⟨C,hC⟩|⟨i,hi,C,hC,eC⟩
   .left
    exact ⟨C,by rw[e,hC,<-pow_mul,Nat.pow_succ]⟩
   .right
    exact ⟨i+1,by omega,C,hC,by rw[e,eC,<-pow_mul,Nat.pow_succ]⟩
  .right
   exact ⟨0,Nat.zero_lt_succ _,A,h,by simp⟩
theorem utG {B:E} (Bn:B≠0) (dB:Ou B≠0):
  Mb (Ou B/B)<= -1:=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] B
 have qne:=nonZeroDivisors.ne_zero qn
 have pne:p≠0:=fun z=>Bn (by rw[<-repr,z,map_zero,zero_div])
 have pd:(p*q).derivative≠0:=fun z=>dB
  (by rw[<-repr,uv8 _ _ (nz _ qne),z,map_zero,zero_div])
 have eq:Ou B/B=ι ((p*q).derivative)/ι (p*q):=by
  rw[<-repr,uv8 _ _ (nz _ qne),map_mul ι p q]
  field_simp[nz _ pne,nz _ qne]<;>ring
 have hl:=natDegree_derivative_lt (fun z=>pd (derivative_of_natDegree_zero z))
 rw[eq,ufz (nz _ pd) (nz _ (mul_ne_zero pne qne)),AAJ,
  AAJ]
 omega
theorem HCj (x:F) {B:E} (Bn:B≠0) (dB:Ou B≠0):
  -(ord x B%2)<=ord x (Ou B/B):=by
 rw[AOi x dB Bn]
 have h:=ugV x Bn dB
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
noncomputable def AAa (v:E):Finset F:=
 (ratModel v).num.roots.toFinset ∪ (ratModel v).denom.roots.toFinset
omit [CharP F 2] [PerfectRing F 2] in
theorem yA [IsAlgClosed F] (v:E) (S:Finset F)
  (cover:AAa v⊆S):
  (∑ x∈S,ord x v)=Mb v:=
 ujp v S (Finset.subset_union_left.trans cover) (Finset.subset_union_right.trans cover)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 550000
variable {F:Type*} [Field F] [IsAlgClosed F]
local notation "E" => FractionRing F[X]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem AWI {u:E} (hn:u≠0):ext u≠0:=
 (_root_.map_ne_zero ext).mpr hn
theorem AXR {f:K[X]} (hn:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr hn
noncomputable def A6U (data:A.AFC B r):E:=
 KT B.den*((KT (C A.gamma))^2*KT (D.gj 2))*
  (A.DED B)^2*data.S/((A.BAv B)^2*A.AHp B)
noncomputable def B04 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 KT (A.WT B)*KT A.Ow.den/(A.BGx B)
noncomputable def rho (data:A.AFC B r):EL:=
 ext (KT B.den)*(ext (A.AZE B)*ext (A.BAv B))^4/
  (ext (A.BAv B)*ext data.S*ext (A.AHp B))
theorem CW2 (data:A.AFC B r):rho data≠0:=
 div_ne_zero
  (mul_ne_zero (AWI (AXR B.ASI))
   (pow_ne_zero _ (mul_ne_zero (AWI data.ASI) (AWI data.terminalV_ne))))
  (mul_ne_zero (mul_ne_zero (AWI data.terminalV_ne) (AWI data.S_ne))
   (AWI (A.ulL B)))
theorem uwA (data:A.AFC B r):
  rho data+1=ext (A6U data)+ext (B04 A B):=by
 let v:=ext (A.BAv B)
 let f:=ext data.S
 let y:=ext (A.AHp B)
 have vn:v≠0:=AWI data.terminalV_ne
 have sn:f≠0:=AWI data.S_ne
 have yn:y≠0:=AWI (A.ulL B)
 have nn:=mul_ne_zero (mul_ne_zero vn sn) yn
 have a:A6U data=data.fourthErrA/(A.BAv B*data.S*A.AHp B):=by
  unfold A6U Ym.AFC.fourthErrA
  field_simp[data.terminalV_ne,data.S_ne,A.ulL B]
 have b:B04 A B=data.fourthErrB/(A.BAv B*data.S*A.AHp B):=by
  unfold B04 Ym.AFC.fourthErrB Ym.AZE
  field_simp[B.next_ne,data.terminalCross_ne,data.terminalV_ne,data.S_ne,A.ulL B]
 have core:=congrArg ext data.fourth_error_identity
 simp only[map_add,map_mul,map_pow] at core
 calc
  rho data+1=
    (v*f*y+ext (KT B.den)*(ext (A.AZE B)*v)^4)/(v*f*y):=by
   unfold rho
   change _/(v*f*y)+1=_
   rw[add_div,div_self nn,add_comm]
  _=(ext data.fourthErrA+ext data.fourthErrB)/(v*f*y):=by
   rw[show v*f*y+ext (KT B.den)*(ext (A.AZE B)*v)^4=_ from core]
  _=_:=by simp only[a,b,map_div₀,map_mul,add_div,v,f,y]
theorem u2r (data:A.AFC B r) (z:L):
  let d:=ord z (ext (A.AZE B))
  let g:=ord z (ext (KT (A.WT B)))
  let v:=ord z (ext (A.BAv B))
  let sc:=ord z (ext data.S)
  let a:=ord z (ext (KT (D.gj 2)))
  let zd:=ord z (ext (KT B.den))
  let yd:=ord z (ext (KT A.Ow.den))
  let y:=ord z (ext (A.AHp B))
  let wp:=ord z (ext (A.BGx B))
  ord z (ext (A6U data))=zd+a+2*(g-3*d)+sc-2*v-y/\
   ord z (ext (B04 A B))=g+yd-wp:=by
 have vn:=data.terminalV_ne
 have sn:=data.S_ne
 have yn:=A.ulL B
 have lift (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have eq:A6U data=data.fourthErrA/(A.BAv B*data.S*A.AHp B):=by
  unfold A6U Ym.AFC.fourthErrA
  field_simp
 constructor
 .have row:=(data.fourth_error_orders z).1
  rw[eq,map_div₀,map_mul,map_mul,
   AOi z (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn)),
   Tp z (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn),Tp z (lift _ vn) (lift _ sn)]
  linarith only[row]
 .unfold B04
  rw[map_div₀,map_mul,AOi z
   (mul_ne_zero (lift _ (AXR data.Ba0)) (lift _ (AXR A.Ow.ASI)))
   (lift _ data.terminalCross_ne),Tp z (lift _ (AXR data.Ba0)) (lift _ (AXR A.Ow.ASI))]
theorem EqF (data:A.AFC B r) (x:L) (m:ℤ)
  {kind:ZR} (pr:AIk kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  ord x (rho data)=n.kU+n.tE -
   (2*n.Xq+n.RE)+(n.Np-n.W4):=by
 let n:=data.pointNumbers x m
 change ord x (rho data)=n.kU+n.tE -
  (2*n.Xq+n.RE)+(n.Np-n.W4)
 have dn:=AWI data.ASI
 have vn:=AWI data.terminalV_ne
 have sn:=AWI data.S_ne
 have yn:=AWI (A.ulL B)
 have bn:=AWI (AXR B.ASI)
 rw[rho,AOi x (mul_ne_zero bn (pow_ne_zero 4 (mul_ne_zero dn vn))) (mul_ne_zero (mul_ne_zero vn sn) yn),
  Tp x bn (pow_ne_zero 4 (mul_ne_zero dn vn)),Vj x (mul_ne_zero dn vn),
  Tp x dn vn,Tp x (mul_ne_zero vn sn) yn,Tp x vn sn]
 change n.kU+(4:ℤ)*(n.Xq+n.BmC) -
  (n.BmC+n.Akp+n.RE)=_
 linarith only[pr.CNO,pr.BTx,pr.det_eq]
theorem Sjq (data:A.AFC B r) (j:ℕ) (j3:3<=j):
  (j=3/\∃ f:EL,rho data=f^4) \/
  (4<=j/\∃ f:EL,rho data=f^(2^(j-2))) \/
  ∃ l:ℕ,(l+3<=j\/(j=3/\l=1))/\
   ∃ f:EL,Ou f≠0/\rho data=f^(2^l):=by
 by_cases h:j=3
 .subst j
  rcases u84 (rho data) 2 with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  .exact Or.inl ⟨rfl,f,he⟩
  .exact Or.inr (Or.inr ⟨l,by omega,f,df,he⟩)
 .rcases u84 (rho data) (j-2) with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  .exact Or.inr (Or.inl ⟨by omega,f,he⟩)
  .exact Or.inr (Or.inr ⟨l,Or.inl (by omega),f,df,he⟩)
theorem M4U (data:A.AFC B r) (j:ℕ) (j4:4<=j)
  (e:K[X]) (Zm:B.den=e^(2^j)) (f:EL) (he:rho data=f^(2^(j-2))):
  ∃ AeR:EL,AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B)/\
   (ext (KT e))^(2^(j-2))*(ext (A.AZE B)*ext (A.BAv B))/AeR=f^(2^(j-4)):=by
 let t:=(ext (KT e))^(2^(j-2))*(ext (A.AZE B)*ext (A.BAv B))
 let root:=f^(2^(j-4))
 let den:=ext (A.BAv B)*ext data.S*ext (A.AHp B)
 have fn:f≠0:=by
  intro hf
  exact CW2 data (by rw[he,hf,zero_pow (by positivity)])
 have rn:root≠0:=pow_ne_zero _ fn
 have dn:den≠0:=mul_ne_zero (mul_ne_zero (AWI data.terminalV_ne) (AWI data.S_ne))
  (AWI (A.ulL B))
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<-show (2:ℕ)^2=4 by decide,<-pow_add,Nat.sub_add_cancel (by omega)]
 have MT:(2:ℕ)^(j-4)*4=2^(j-2):=by
  rw[<-show (2:ℕ)^2=4 by decide,<-pow_add]
  congr 1
  omega
 have t4:t^4=rho data*den:=by
  rw[rho]
  change t^4=(_/den)*den
  rw[div_mul_cancel₀ _ dn]
  unfold t
  rw[mul_pow,<-pow_mul,pw,Zm,map_pow,map_pow]
 have r4:root^4=rho data:=by
  unfold root
  rw[<-pow_mul,MT,<-he]
 have tn:t≠0:=by
  intro z
  exact mul_ne_zero (CW2 data) dn (by rw[<-t4,z,zero_pow (by decide)])
 refine ⟨t/root,?_,?_⟩
 .rw[div_pow,t4,r4]
  change rho data*den/rho data=den
  field_simp[CW2 data]
 .change t/(t/root)=root
  field_simp
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem uy8 (data:A.AFC B r) (x:L) (m:ℤ)
  {kind:ZR} (pr:AIk kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  let G:=n.Np
  let w:=G-n.W4
  let Kx:=n.tE
  let u:=2*n.Xq+n.RE
  0<G->Kx-u+w<0→n.leading+2*G<=Kx+2*w\/G+n.AOs-n.ABa<=Kx-u+w:=by
 intro n G w Kx u gp h
 have hz:n.kU=0:=by
  rcases pr.A3N with z|z
  .exact False.elim ((ne_of_gt gp) z)
  exact z
 have hor:ord x (rho data)=Kx-u+w:=by
  have:=EqF data x m pr
  change ord x (rho data)=n.kU+Kx-u+w at this
  simpa [hz] using this
 have sp:=uiJ x (CW2 data) (one_ne_zero:(1:EL)≠0) (by rw[hor,ord_one];exact h)
 have ea:ext (A6U data)≠0:=AWI
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (AXR B.ASI)
   (mul_ne_zero (pow_ne_zero _ (AXR (C_ne_zero.mpr A.AoP))) (AXR D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (B04 A B)≠0:=AWI
  (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have es:ext (A6U data)+ext (B04 A B)≠0:=by
  rw[<-uwA data]
  exact sp.1
 have hm:=ulG x ea eb es
 rw[<-uwA data,sp.2,hor] at hm
 obtain ⟨oa,ob⟩:=u2r data x
 change ord x (ext (A6U data))=n.kU+n.leading+
  2*(n.Np-3*n.Xq)+n.Akp-2*n.BmC-n.RE at oa
 change ord x (ext (B04 A B))=G+n.AOs-n.ABa at ob
 have oa':ord x (ext (A6U data))=n.leading+2*G-w-u:=by
  unfold w G u
  linarith only[oa,hz,pr.CNO,pr.BTx,pr.det_eq]
 rw[oa',ob] at hm
 rcases min_le_iff.mp hm with q|q
 .left;omega
 exact Or.inr q
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitPDCPole48
section UnitBetaKOne42
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
structure DOz (a H ρ τ ApF θ γ m:ℤ):Prop where
 CcT:0<=a
 FCu:0<=H
 HRX:0<=τ
 CWO:0<=ApF/\ApF<=1
 Dyt:0<τ ->ApF=0
 DY5:γ=a+2*ρ
 Bow:2*θ=a+H-ApF+8*τ
 OKT:0<=m
 OJB:0<=γ
 DPJ:m<=2*γ
 CWK:5*m<=2*θ
 EGA:2*τ-ρ<=m\/8*τ+H-a-ApF-4*ρ<=2*m\/8*τ<=a+ApF+4*ρ
 FDA:a<m ->(a-m)%2=0
 LFR:H<m ->(H-m)%2=0
def DY2 (a H ρ ApF:ℤ):Prop:=
 3*(-ρ)<=a\/(ApF=0/\20*(-ρ)<=7*a-3*H)\/(ApF=1/\11*(-ρ)<=4*a)
def GRM (a H ρ ApF:ℤ):Prop:=
 3*(-ρ)<=a\/20*(-ρ)+3*H-3*ApF<=7*a
theorem GRM.to_class {a H ρ ApF:ℤ}
  (h:GRM a H ρ ApF) (hn:0<=H) (Qw:ρ<0) (K4:0<=ApF/\ApF<=1):
  DY2 a H ρ ApF:=by
 rcases h with h|h
 .exact Or.inl h
 by_cases z:ApF=0
 .exact Or.inr (Or.inl ⟨z,by omega⟩)
 .exact Or.inr (Or.inr ⟨by omega,RjO _ _ (by omega) (by omega)⟩)
theorem SCv (x:F) (A B C P Q R:F[X])
  (V W AUp AYb:E) (ρ τ ApF:ℤ)
  (an:A≠0) (bn:B≠0) (cn:C≠0) (pn:P≠0) (qn:Q≠0) (rn:R≠0)
  (vn:V≠0) (wn:W≠0) (kn:AUp≠0) (tn:AYb≠0)
  (m0:ord x V<=0) (LP:ord x W=0)
  (τn:0<=τ) (K4:0<=ApF/\ApF<=1) (yu:0<τ ->ApF=0)
  (K9:ord x AUp=(A.rootMultiplicity x:ℤ)+2*ρ)
  (Kj:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-ApF+8*τ)
  (qV:ι Q*V+ι P=W*AUp) (rV:ι R=ι Q*V^2)
  (EZd:ι C=ι A*V^4+ι B*V^2+AYb)
  (K7:ord x AYb=(A.rootMultiplicity x:ℤ)+ApF+4*ρ-8*τ)
  (EXE:0<=ord x ((ι P)^2*V)) (Dm8:0<=ord x ((ι R)^2*V))
  (Lo:Ou (ι A*V)=0\/0<=ord x (Ou (ι A*V)))
  (Lq:Ou (ι B*V)=0\/0<=ord x (Ou (ι B*V))):
  DOz (A.rootMultiplicity x) (B.rootMultiplicity x) ρ τ ApF
   (Q.rootMultiplicity x) (ord x AUp) (-ord x V):=by
 let a:=(A.rootMultiplicity x:ℤ)
 let H:=(B.rootMultiplicity x:ℤ)
 let θ:=(Q.rootMultiplicity x:ℤ)
 let γ:=ord x AUp
 let m:= -ord x V
 have nz (p:F[X]) (n:p≠0):ι p≠0:=fun z=>n
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have hm:0<=m:=by dsimp only[m];omega
 have Mc:=congrArg (ord x) rV
 rw[AKm,Tp _ (nz _ qn) (pow_ne_zero 2 vn),Vj _ vn,AKm] at Mc
 rw[Tp _ (pow_ne_zero 2 (nz _ pn)) vn,Vj _ (nz _ pn),AKm] at EXE
 rw[Tp _ (pow_ne_zero 2 (nz _ rn)) vn,Vj _ (nz _ rn),AKm] at Dm8
 have f3:5*m<=2*θ:=by dsimp only[m,θ];omega
 have tri:=(u44 x (mul_ne_zero (nz _ qn) vn) (nz _ pn) (mul_ne_zero wn kn) qV).1
 rw[Tp _ (nz _ qn) vn,Tp _ wn kn,LP,AKm,AKm,zero_add] at tri
 have f2:m<=2*γ:=by dsimp only[m,γ,θ] at f3 ⊢;omega
 have IlH:0<=γ:=by omega
 let At8:=ι A*V^4
 let K3:=ι B*V^2
 have LG:At8≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 vn)
 have AyX:K3≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 vn)
 have MN:ord x At8=a-4*m:=by
  unfold At8
  rw[Tp _ (nz _ an) (pow_ne_zero 4 vn),Vj _ vn,AKm]
  dsimp only[a,m]
  ring
 have MP:ord x K3=H-2*m:=by
  unfold K3
  rw[Tp _ (nz _ bn) (pow_ne_zero 2 vn),Vj _ vn,AKm]
  dsimp only[H,m]
  ring
 have L5:ord x AYb=a+ApF+4*ρ-8*τ:=K7
 have f4:2*τ-ρ<=m\/8*τ+H-a-ApF-4*ρ<=2*m\/8*τ<=a+ApF+4*ρ:=by
  by_contra! fail
  have t1:ord x AYb<ord x At8:=by rw[MN,L5];omega
  have t2:ord x AYb<ord x K3:=by rw[MP,L5];omega
  have d:ord x (ι C)=ord x AYb:=by
   change ι C=At8+K3+AYb at EZd
   rw[EZd,show At8+K3+AYb=AYb+At8+K3 by ring,u2Z x tn LG AyX t1 t2]
  rw[AKm,L5] at d
  omega
 have AE6 (p:F[X]) (pn:p≠0)
   (reg:Ou (ι p*V)=0\/0<=ord x (Ou (ι p*V))):
   (p.rootMultiplicity x:ℤ)<m ->((p.rootMultiplicity x:ℤ)-m)%2=0:=by
  intro low
  by_contra! KG
  have odd:((p.rootMultiplicity x:ℤ)-m)%2=1:=by omega
  have po:=Tp x (nz _ pn) vn
  rw[AKm] at po
  have eq:ord x (ι p*V)=(p.rootMultiplicity x:ℤ)-m:=by rw[po];unfold m;ring
  have v:=uq2 x (mul_ne_zero (nz _ pn) vn) (by rw[eq];exact odd)
  rcases reg with h|h
  .exact v.1 h
  .rw[v.2,eq] at h
   omega
 exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,τn,K4,yu,K9,Kj,hm,IlH,f2,f3,f4,
  AE6 A an Lo,AE6 B bn Lq⟩
omit [PerfectRing F 2] in
theorem SCN (x:F) (a b c p q r v:E) (an:a≠0) (qn:q≠0):
  ∃ AKn:F[X],AKn.derivative=0/\v+ι AKn≠0/\ord x (v+ι AKn)<=0/\
   a*(ι AKn)^4+b*(ι AKn)^2+c≠0/\p+q*ι AKn≠0/\r+q*(ι AKn)^2≠0:=by
 have L8:∃ y:F,v+ι (C y)≠0/\ord x (v+ι (C y))<=0:=by
  by_cases vn:v=0
  .refine ⟨1,?_⟩
   simp[vn]
  by_cases pos:0<ord x v
  .have ord:ord x (1:E)<ord x v:=by simpa using pos
   have h:=uiJ x (one_ne_zero:(1:E)≠0) vn ord
   refine ⟨1,?_,?_⟩
   .simpa only [map_one,C_1,add_comm] using h.1
   .rw[C_1,map_one,add_comm,h.2,ord_one]
  .refine ⟨0,?_⟩
   exact ⟨by simpa using vn,by simpa using le_of_not_gt pos⟩
 obtain ⟨y,vn,vo⟩:=L8
 obtain ⟨AKn,dy,Bkz,vs,co,pp,rr⟩:=IBU x y a b c p q r v an qn
 refine ⟨AKn,dy,vs,?_,co,pp,rr⟩
 have eq:v+ι AKn=(v+ι (C y))+ι (AKn-C y):=by rw[map_sub];ring
 by_cases dn:AKn-C y=0
 .simpa [eq,dn] using vo
 have dn':ι (AKn-C y)≠0:=fun z=>dn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have mul:=(le_rootMultiplicity_iff dn).mpr Bkz
 have lt:ord x (v+ι (C y))<ord x (ι (AKn-C y)):=by
  rw[AKm]
  omega
 rw[eq,(uiJ x vn dn' lt).2]
 exact vo
section Native
open ubY ubY.Mt ucP udk
open ucB ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
theorem IEb {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:A0x S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (AOM:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x):
  ∃ AKn:L[X],AKn.derivative=0/\
   DOz (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.AUp)) (-ord x (extend jK (iV S)+J AKn))/\
   (((data.d.map jK).rootMultiplicity x)=0 ->ord x (extend jK data.R)<0 ->
    GRM (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x))/\
   20*(-ord x (extend jK data.R))<=7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)
     +16*((data.d.map jK).rootMultiplicity x:ℤ)+20/\
   (12*(-ord x (extend jK data.R))<=4*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+9 \/
    20*(-ord x (extend jK data.R))+3*(((D.gj 1).map jK).rootMultiplicity x:ℤ)<=
     7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+16*((data.d.map jK).rootMultiplicity x:ℤ)+10):=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let C0:=(D.gj 0).map jK
 let P:=p.map jK
 let Q:=q.map jK
 let R:=r.map jK
 let M:=LY.map jK
 let d:=data.d.map jK
 let e:=data.e.map jK
 let src:=data.source.map jK
 let δ0:=S.p.comp (X^2)
 let δ:=δ0.map jK
 let v:=extend jK (iV S)
 let rho:=extend jK data.R
 let K2:=extend jK data.AUp
 have jn (u:L[X]) (hn:u≠0):J u≠0:=
  fun z=>hn ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have mne (u:K[X]) (hn:u≠0):u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:A≠0:=mne _ D.ucc
 have bn':B≠0:=mne _ bn
 have qn':Q≠0:=mne _ qn
 have dn:d≠0:=mne _ data.By2
 have en:e≠0:=mne _ data.Csv
 have δn:δ≠0:=mne _ (fun z=>S.hp ((uhb _).mp z))
 have EsT:δ.derivative=0:=by
  unfold δ δ0
  rw[derivative_map,uif,Polynomial.map_zero]
 have mu:M.eval x≠0:=u0m x AOM
 have mn:M≠0:=fun z=>mu (by simp[z])
 have K6:ord x (J M)=0:=by rw[AKm,rootMultiplicity_eq_zero mu,Nat.cast_zero]
 have rn:rho≠0:=(_root_.map_ne_zero (extend jK)).mpr data.A3X
 have kn:K2≠0:=(_root_.map_ne_zero (extend jK)).mpr data.B40
 obtain ⟨AKn,flat,vn,vo,cn,pn,rn'⟩:=SCN x (J A) (J B) (J C0) (J P)
  (J Q) (J R) v (jn _ an) (jn _ qn')
 let V:=v+J AKn
 change V≠0 at vn
 let U:=S.R.map jK+δ*AKn
 let h:=A*AKn^4+B*AKn^2+C0
 let p':=P+Q*AKn
 let r':=R+Q*AKn^2
 have hn:h≠0:=fun z=>cn (by simpa only [h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have pN:p'≠0:=fun z=>pn (by simpa only [p',map_add,map_mul,map_zero] using congrArg J z)
 have rN:r'≠0:=fun z=>rn' (by simpa only [r',map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have Vq:V=J U/J δ:=by
  have:=jn _ δn
  unfold V v iV U
  simp only[map_div₀,BJl,map_add,map_mul]
  change J (S.R.map jK)/J δ+J AKn=(J (S.R.map jK)+J δ*J AKn)/J δ
  field_simp
 have un:U≠0:=fun z=>vn (by rw[Vq,z,map_zero,zero_div])
 have pd:P^2=(A*C0).derivative:=by
  simpa only [P,A,C0,Polynomial.map_pow,Polynomial.map_mul,<-derivative_map] using congrArg (Polynomial.map jK) p2
 have qd:Q^2=(A*B).derivative:=by
  simpa only [Q,A,B,Polynomial.map_pow,Polynomial.map_mul,<-derivative_map] using congrArg (Polynomial.map jK) q2
 have rd:R^2=(B*C0).derivative:=by
  simpa only [R,B,C0,Polynomial.map_pow,Polynomial.map_mul,<-derivative_map] using congrArg (Polynomial.map jK) r2
 obtain ⟨pS,rS⟩:=SlU A B C0 P Q R AKn pd qd rd
 let gj (j:Fin 3):=(D.gj j).map jK
 have row (j:Fin 3):δ∣(gj j*U).derivative:=by
  have native:=congrArg (Polynomial.map jK) (uk2 S j)
  simp only[Polynomial.map_mul,<-derivative_map] at native
  change (gj j*S.R.map jK).derivative=δ*_ at native
  unfold U
  rw[mul_add,derivative_add,native,derivative_mul,derivative_mul,EsT,flat]
  simp only[zero_mul,mul_zero,add_zero]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have B6i:δ∣(h*U).derivative:=by
  have expr:h*U=(A*U)*AKn^4+(B*U)*AKn^2+C0*U:=by unfold h;ring
  rw[expr,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
   ufG,uc9,mul_zero,mul_zero,add_zero,add_zero]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (row 2) _) (dvd_mul_of_dvd_left (row 1) _)) (row 0)
 have FyA:Ou (J A*V)=0\/0<=ord x (Ou (J A*V)):=by
  rw[Vq,<-mul_div_assoc,<-map_mul]
  exact u8Q x (A*U) δ δn EsT 0 (by simpa using row 2)
 have Ls:Ou (J B*V)=0\/0<=ord x (Ou (J B*V)):=by
  rw[Vq,<-mul_div_assoc,<-map_mul]
  exact u8Q x (B*U) δ δn EsT 0 (by simpa using row 1)
 have pc:=uw6 x A h U δ p' 0 0 un δn pN pS
  (by simpa using row 2) (by simpa using B6i)
 have rc:=uw6 x B h U δ r' 0 0 un δn rN rS
  (by simpa using row 1) (by simpa using B6i)
 rw[<-Vq] at pc rc
 have EXE:0<=ord x ((J p')^2*V):=by
  rw[Tp _ (pow_ne_zero 2 (jn _ pN)) vn,Vj _ (jn _ pN),AKm]
  omega
 have Dm8:0<=ord x ((J r')^2*V):=by
  rw[Tp _ (pow_ne_zero 2 (jn _ rN)) vn,Vj _ (jn _ rN),AKm]
  omega
 have BIi:J R=J Q*v^2:=by
  simpa only [R,Q,v,map_mul,map_pow,BJl] using congrArg (extend jK) data.BIi
 have rV:J r'=J Q*V^2:=by
  simp only[r',V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[BIi]
  ring
 have det:(J P)^2+J Q*J R=(J M)^2*K2^2:=by
  simpa only [P,Q,R,M,K2,map_add,map_mul,map_pow,BJl] using congrArg (extend jK) data.oA
 have CIw:(J p')^2+J Q*J r'=(J M)^2*K2^2:=by
  simp only[p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination det+CharTwo.two_eq_zero (R:=Lx)*(J Q)^2*(J AKn)^2
 have qV:J Q*V+J p'=J M*K2:=by
  have h:(J Q*V+J p')^2=(J M*K2)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[rV] at CIw
   linear_combination CIw
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have Eac:src=M*e^8+d^8:=by
  simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.DD1
 have FIG:src.derivative=C (jK (LY.coeff 1))*e^8:=by
  simpa only [src,e,<-derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using
   congrArg (Polynomial.map jK) data.EpV
 have D8o:jK (LY.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have L6:src.derivative≠0:=by rw[FIG];exact mul_ne_zero (C_ne_zero.mpr D8o) (pow_ne_zero 8 en)
 have K5:src≠0:=fun z=>L6 (by rw[z,derivative_zero])
 have WU:IsCoprime d e:=data.coprime.map (Polynomial.mapRingHom jK)
 have L7:=G1d M d e src (jK (LY.coeff 1)) D8o WU Eac FIG x
 have K4:src.rootMultiplicity x<=1:=by
  by_cases root:src.eval x=0
  .have unit:e.eval x≠0:=fun z=>(L7.2 z) root
   have deriv:src.derivative.eval x≠0:=by rw[FIG,eval_mul,eval_C,eval_pow];exact mul_ne_zero D8o (pow_ne_zero 8 unit)
   have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero src x L6
   rw[rootMultiplicity_eq_zero deriv] at lo
   omega
  .rw[rootMultiplicity_eq_zero root]
   omega
 have yu (pos:0<d.rootMultiplicity x):src.rootMultiplicity x=0:=by
  have h:=(L7.1 ((rootMultiplicity_pos dn).mp pos))
  apply rootMultiplicity_eq_zero
  change src.eval x≠0
  rw[h.2.1]
  exact mul_ne_zero mu (pow_ne_zero 8 h.1)
 obtain ⟨gamma,ge,kform⟩:=data.FEN
 have IlI:gamma≠0:=by intro z;rw[z,zero_pow (by decide)] at ge;exact ue4.2.1 ge.symm
 have K8:J (C (jK gamma))≠0:=jn _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr IlI))
 have D27:K2=J A*(J (C (jK gamma))*rho)^2:=by
  simpa only [K2,A,rho,map_mul,map_pow,BJl,Polynomial.map_C] using congrArg (extend jK) kform
 have K9:ord x K2=(A.rootMultiplicity x:ℤ)+2*ord x rho:=by
  rw[D27,Tp _ (jn _ an) (pow_ne_zero 2 (mul_ne_zero K8 rn)),Vj _ (mul_ne_zero K8 rn),
   Tp _ K8 rn,AKm,AKm,rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 let f₁:=extend jK (ABB (udN D)/(KT data.e)^4)
 have DQN:f₁≠0:=(_root_.map_ne_zero (extend jK)).mpr (div_ne_zero data.FpF
  (pow_ne_zero 4 (fun z=>data.Csv ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z)))))
 have qf:J Q=f₁*(J d)^4:=by
  simpa only [Q,f₁,d,map_mul,map_pow,BJl] using congrArg (extend jK) data.FkG
 have af:J (C (jK (LY.coeff 1)))*(J A*J B/J M)=f₁^2*J src:=by
  simpa only [udN,A,B,M,src,f₁,map_mul,map_div₀,map_pow,Polynomial.map_C,
   BJl,Polynomial.map_mul] using congrArg (extend jK) data.GRR
 have Lg:=congrArg (ord x) qf
 rw[AKm,Tp _ DQN (pow_ne_zero 4 (jn _ dn)),Vj _ (jn _ dn),AKm] at Lg
 have Ln:=congrArg (ord x) af
 rw[Tp _ (jn _ (C_ne_zero.mpr D8o)) (div_ne_zero (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn)),
  AOi _ (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn),Tp _ (jn _ an) (jn _ bn'),K6,
  Tp _ (pow_ne_zero 2 DQN) (jn _ K5),Vj _ DQN,AKm,rootMultiplicity_C,
  AKm,AKm,AKm] at Ln
 have Kj:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-
   src.rootMultiplicity x+8*d.rootMultiplicity x:=by omega
 let AYb:=J A*(J M)^3*J src*rho^4/(J d)^8
 have LL:AYb≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an)
  (pow_ne_zero 3 (jn _ mn))) (jn _ K5)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn))
 have LR:J C0=J A*v^4+J B*v^2+AYb:=by
  simpa only [C0,A,B,v,M,src,rho,d,AYb,map_add,map_mul,map_pow,map_div₀,BJl] using
   congrArg (extend jK) data.FkS
 have EZd:J h=J A*V^4+J B*V^2+AYb:=by
  simp only[h,map_add,map_mul,map_pow,LR]
  rw[show V^4=v^4+(J AKn)^4 from add_pow_char_pow v (J AKn) 2 2,
   show V^2=v^2+(J AKn)^2 from add_pow_char v (J AKn) 2]
  ring
 have K7:ord x AYb=(A.rootMultiplicity x:ℤ)+src.rootMultiplicity x+4*ord x rho-
   8*d.rootMultiplicity x:=by
  unfold AYb
  rw[AOi _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn)))
   (jn _ K5)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn)),
   Tp _ (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ K5)) (pow_ne_zero 4 rn),
   Tp _ (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ K5),Tp _ (jn _ an) (pow_ne_zero 3 (jn _ mn)),
   Vj _ (jn _ mn),Vj _ rn,Vj _ (jn _ dn),K6,AKm,AKm,AKm]
  ring
 have EYB:=SCv x A B h p' Q r' V (J M) K2 AYb (ord x rho)
  (d.rootMultiplicity x) (src.rootMultiplicity x) an bn' hn pN qn' rN vn (jn _ mn) kn LL vo K6
  (Int.natCast_nonneg _) ⟨Int.natCast_nonneg _,by exact_mod_cast K4⟩
  (fun pos=>by exact_mod_cast yu (by exact_mod_cast pos))
  K9 Kj qV rV EZd K7 EXE Dm8 FyA Ls
 have poles (Qw:ord x rho<0):
   3*(-ord x rho)<=(A.rootMultiplicity x:ℤ) \/
   20*(-ord x rho)+3*(B.rootMultiplicity x:ℤ)-3*(src.rootMultiplicity x:ℤ)<=
      7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ):=by
  let lam:=J (C (jK (LY.coeff 1)))
  have Gcn:lam≠0:=jn _ (C_ne_zero.mpr D8o)
  have LI:ord x lam=0:=by unfold lam;rw[AKm,rootMultiplicity_C,Nat.cast_zero]
  have Md:Ou (J M)=lam:=by
   unfold M lam
   rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
  have pwr:=EYB.CWK
  have MZ:5*(-ord x V)<=ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ)+8*(d.rootMultiplicity x:ℤ):=by
   rw[AKm,AKm]
   omega
  have AE6:(ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ))%2=0:=by
   rw[AKm,AKm]
   omega
  have EqP:J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*rho^4/(J d)^8:=by
   unfold AYb at EZd
   rw[Eac] at EZd
   simpa only [map_add,map_mul,map_pow] using EZd
  have BwZ:0<=ord x (J B):=by rw[AKm];exact Int.natCast_nonneg _
  have Lw:0<=ord x (J h):=by rw[AKm];exact Int.natCast_nonneg _
  have row:=RjK x (J A) (J B) (J h) V (J M) (J d) (J e) rho lam
   (src.rootMultiplicity x) (d.rootMultiplicity x) (jn _ an) (jn _ bn') vn (jn _ mn) (jn _ dn) rn Gcn K6 LI Md BwZ Lw
   Qw EqP MZ AE6 ⟨Int.natCast_nonneg _,by exact_mod_cast K4⟩
  simpa only [GRM,AKm] using row
 refine ⟨AKn,flat,EYB,?_,?_⟩
 . intro td h
   have b:=poles h
   change d.rootMultiplicity x=0 at td
   simpa only[td,Nat.cast_zero,mul_zero,add_zero,GRM] using b
 change 20*(-ord x rho)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+20/\
   (12*(-ord x rho)<=4*(A.rootMultiplicity x:ℤ)+9 \/
    20*(-ord x rho)+3*(B.rootMultiplicity x:ℤ)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+10)
 by_cases h:ord x rho<0
 . have g:=poles h
   have y:(src.rootMultiplicity x:ℤ)<=1:=by exact_mod_cast K4
   clear * - g y;omega
 clear * - h;omega
theorem Jhs {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:A0x S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (AOM:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x):
  ∃ AKn:L[X],AKn.derivative=0/\
   DOz (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.AUp)) (-ord x (extend jK (iV S)+J AKn))/\
   (((data.d.map jK).rootMultiplicity x)=0 ->ord x (extend jK data.R)<0 ->
    DY2 (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)):=by
 obtain ⟨AKn,flat,row,poles,_⟩:=IEb data bn qn p2 q2 r2 x AOM
 exact ⟨AKn,flat,row,fun t p=>(poles t p).to_class row.FCu p row.CWO⟩
end Native
end
section
open Polynomial ubY ubY.Mt
open ucP ucB ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] (FractionRing L[X]))
theorem M8K {D:Mt} {S:Ra D}
  {p q r:K[X]} (data:A0x S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=4) (x:L):
  let a:=(((D.gj 2).map jK).rootMultiplicity x:ℤ)
  let H:=ord x (J ((D.gj 1).map jK)/J (LY.map jK))
  let ρ:=ord x (extend jK data.R)
  let τ:=((data.d.map jK).rootMultiplicity x:ℤ)
  let ApF:=((data.source.map jK).rootMultiplicity x:ℤ)
  let θ:=((q.map jK).rootMultiplicity x:ℤ)
  let γ:=ord x (extend jK data.AUp)
  (∃ i:I,jK (BinaryIRSProfile.domain i)=x/\∃ m:ℤ,
   (D.k i=0 ->0<=m)/\CGy (D.k i) a H ρ τ ApF θ γ m/\
    (0<τ ->Fj6 a H ρ τ m (ufX (D.k i)))) \/
  ((∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\∃ m:ℤ,
   DOz a H ρ τ ApF θ γ m/\(τ=0 ->ρ<0 ->DY2 a H ρ ApF)):=by
 dsimp only
 by_cases image:∃ i:I,jK (BinaryIRSProfile.domain i)=x
 .obtain ⟨i,rfl⟩:=image
  refine Or.inl ⟨i,rfl,?_⟩
  let k:=BinaryIRSProfile.domain i
  have Mn:LY≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
  have pn (p:K[X]) (hn:p≠0):KT p≠0:=
   fun z=>hn ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z))
  have LC:KT (D.gj 1)/KT LY≠0:=div_ne_zero (pn _ bn) (pn _ Mn)
  have L9:J ((D.gj 1).map jK)/J (LY.map jK)=extend jK (KT (D.gj 1)/KT LY):=by
   rw[map_div₀,BJl,BJl]
  rw[L9,Ccf jK k _ LC,Ccf jK k _ data.A3X,Ccf jK k _ data.B40]
  simp only[<-eq_rootMultiplicity_map (jK).injective]
  obtain ⟨AKn,flat,Bkz,ne,row,shape⟩:=SSJ data i (small i) bn qn p2 q2 r2
  let m:= -ord k (iV S+KT AKn)
  by_cases zero:D.k i=0
  .have r:CGy 0 ((D.gj 2).rootMultiplicity k) (ord k (KT (D.gj 1)/KT LY))
     (ord k data.R) (data.d.rootMultiplicity k) (data.source.rootMultiplicity k) (q.rootMultiplicity k)
     (ord k data.AUp) m:=by simpa only [zero] using row
   refine ⟨max 0 m,fun _=>le_max_left _ _,?_,?_⟩
   .simpa only [zero] using r.zero_contact_truncate
   .intro ht
    have c0:ufX 0=0:=by decide
    rw[zero,c0]
    have s:=shape (by exact_mod_cast ht)
    exact r.zero_contact_root_shape_truncate ht (by simpa only [zero,c0] using s)
  .exact ⟨m,fun z=>(zero z).elim,row,fun ht=>shape (by exact_mod_cast ht)⟩
 have AOM (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun h=>image ⟨i,h⟩
 refine Or.inr ⟨AOM,?_⟩
 have unit:=u0m x AOM
 have Mn:LY.map jK≠0:=fun z=>unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 rw[uo4 _ bn' Mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
 obtain ⟨AKn,flat,row,poles⟩:=Jhs data bn qn p2 q2 r2 x AOM
 exact ⟨-ord x (extend jK (iV S)+J AKn),row,fun ht=>poles (by exact_mod_cast ht)⟩
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => Ou
attribute [local irreducible] LY
variable {D:Mt} {S:Ra D} {p q r:K[X]}
private theorem MM (a b c M s R d e V:E) (dn:d≠0)
  (form:s=M*e^8+d^8)
  (Uu:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
 have BNy:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
  rw[form]
  field_simp[dn]
 rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
  add_pow_char_pow V (M*R*e^2/d^2) 2 2,Uu,BNy]
 linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
local notation "I" => BinaryIRSProfile.Index
private theorem M8 (i:I):
  LY≠0/\LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:LY.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:LY≠0:=fun z=>dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero LY
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (ujw i)
 exact ⟨nn,by omega⟩
private theorem M9 (x:K) (a b c M R V W:E)
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (vn:V≠0)
  (DSH:a*W^4=c+b*V^2+a*M^3*R^4)
  (hb:ord x b=ord x a) (hc:0<=ord x c) (hm:ord x M=1)
  (odd:ord x V%2=1) (neg:ord x a+2*ord x V<0\/ord x a+3+4*ord x R<0):False:=by
 let U:=b*V^2
 let T:=a*M^3*R^4
 have un:U≠0:=mul_ne_zero bn (pow_ne_zero _ vn)
 have tn:T≠0:=mul_ne_zero (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn)
 have hu:ord x U=ord x a+2*ord x V:=by
  unfold U;rw[Tp _ bn (pow_ne_zero _ vn),Vj x vn,hb];ring
 have ht:ord x T=ord x a+3+4*ord x R:=by
  unfold T
  rw[Tp _ (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn),
     Tp _ an (pow_ne_zero _ Mn),Vj _ Mn,Vj _ Rn,hm];ring
 have low:U+T≠0/\ord x (U+T)=min (ord x U) (ord x T):=by
  by_cases hl:ord x U<ord x T
  .rw[min_eq_left hl.le]
   exact uiJ x un tn hl
  have hr:ord x T<ord x U:=by omega
  rw[add_comm,min_eq_right hr.le]
  exact uiJ x tn un hr
 have sum:U+T+c≠0/\ord x (U+T+c)=ord x (U+T):=by
  by_cases hz:c=0
  .rw[hz,add_zero]
   exact ⟨low.1,rfl⟩
  exact uiJ x low.1 hz (by omega)
 change a*W^4=c+U+T at DSH
 rw[add_assoc,add_comm c] at DSH
 rw[<-DSH] at sum
 have wn:W≠0:=by
  intro w
  exact sum.1 (by rw[w,zero_pow (by decide),mul_zero])
 rw[Tp _ an (pow_ne_zero _ wn),Vj _ wn] at sum
 omega
private theorem M5 {a H ρ τ y θ γ m:ℤ}
  (B:CGy 1 a H ρ τ y θ γ m)
  (D:8*a+20*ρ-8*τ= -8) (lo:H<=a):H+1=a/\m%2=1/\0<m/\(a<2*m\/a+3+4*ρ<0):=by
 have hp:=B.EpU
 have ha:=B.CcT
 have ht:=B.FC5
 have hw:=B.Bow
 have hd:=B.DY5
 have hl:=B.Avg
 have hc:=B.CWK
 have hm:=B.DPJ
 have AVb:ufX 1<=a+3+y+4*ρ-8*τ \/
   a-4*m<=a+3+y+4*ρ-8*τ\/1+H-2*m<=a+3+y+4*ρ-8*τ:=by
  by_contra! h
  have:=(B.EpP _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
  omega
 norm_num[uqe,ufX,uhx] at hp hm AVb hc
 by_cases z:τ=0
 .have:=hp z (by omega);omega
 have hy:y=1:=B.CWO.trans (ite_eq_left (by omega))
 clear B
 have eq:m=2*τ-ρ-1:=by rcases AVb with h|h|h<;>omega
 omega
theorem A0x.uCRh (B:A0x S p q r) (i:I)
  (AKn:K[X]) (bn:D.gj 1≠0)
  (row:CGy (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) (KT (D.gj 1)/KT LY))
    (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
    (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) B.AUp) (-ord (BinaryIRSProfile.domain i) (iV S+KT AKn))):
  let x:=BinaryIRSProfile.domain i
  D.k i=1->8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ)= -8 ->
   ((D.gj 2).rootMultiplicity x:ℤ)+1<=ord x (KT (D.gj 1)/KT LY):=by
 intro x one AJO
 rw[one] at row
 generalize hx:BinaryIRSProfile.domain i=x' at row
 rw[<-hx] at row
 dsimp only[x] at AJO ⊢
 by_contra! KG
 obtain ⟨hb,odd,positive,neg⟩:=M5 row AJO (by omega)
 obtain ⟨mn,ms⟩:=M8 i
 have nz (P:K[X]) (hn:P≠0):KT P≠0:=
  fun y=>hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have vm:ord x (KT LY)=1:=by rw[AKm,ms,Nat.cast_one]
 rw[AOi _ (nz _ bn) (nz _ mn),vm] at hb
 rw[show BinaryIRSProfile.domain i=x from rfl] at hb odd positive neg
 have vn:iV S≠0:=by
  intro h
  rw[h,zero_add,AKm] at positive
  omega
 have ve:ord x (iV S+KT AKn)=ord x (iV S):=by
  by_cases z:KT AKn=0
  .rw[z,add_zero]
  by_cases h:iV S+KT AKn=0
  .rw[h] at odd
   simp[ord] at odd
   rw[<-C_1,rootMultiplicity_C] at odd
   omega
  have y:0<=ord x (KT AKn):=by rw[AKm];positivity
  have h':=ulG x vn z h
  exact (uiJ x vn z (by omega)).2
 rw[ve] at odd neg
 have eq:=MM (KT (D.gj 2)) (KT (D.gj 1)) (KT (D.gj 0))
  (KT LY) (KT B.source) B.R (KT B.d) (KT B.e) (iV S)
  (nz _ B.By2) (by simpa only [map_add,map_mul,map_pow] using congrArg KT B.DD1)
  B.FkS
 apply M9 x _ _ _ _ _ _ _ (nz _ D.ucc) (nz _ bn) (nz _ mn) B.A3X vn eq
 .rw[AKm x (D.gj 2)];omega
 .rw[AKm];positivity
 .exact vm
 .omega
 .rw[AKm];omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaKOne42
