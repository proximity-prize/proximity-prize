import ProximityPrize.SubmissionBinaryLower.FlatRatio72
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
local notation "∂" => Ou
private theorem K7 (x:L) {a b f d:EL} (an:a≠0) (bn:b≠0) (fn:f≠0)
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
theorem M7T (data:A.AFC B r) (x:L) (m:ℤ):
 ord x (ext data.direction)=(data.pointNumbers x m).W4-(data.pointNumbers x m).Np:=by
 change _=ord x (ext R)-ord x (ext (KT (A.WT B)))
 have z:=congrArg (ord x) (congrArg ext data.EKO)
 rw[map_mul,Tp x (At2 data.Ba0) (AWI data.BDp)] at z
 exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))
theorem M7V (data:A.AFC B r) (input:AaX A r) (x:L) (m:ℤ):
 ord x (ext (KT (D.gj 1)/KT LY))=(data.pointNumbers x m).middle:=by
 have mn:LY≠0:=by intro hz;have a:=ucP.udu;rw[hz,natDegree_zero] at a;omega
 rw[map_div₀,AOi x (At2 input.bn) (At2 mn)]
 rfl
theorem Rqh (data:A.AFC B r) (input:AaX A r) (x:L) (e:K[X])
 (Zm:B.den=e^(2^5)) {f:EL} (hf:rho data=f^((2:ℕ)^0))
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
 have lm:ord x l=n.middle:=M7V data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[M7T data x m];dsimp only[w,g,n];omega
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
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=IEs data e Zm
 have e1:f+1=a+c:=by
  have hh:rho data=f:=by simpa using hf
  rw[<-hh];exact uwA data
 have fn:f≠0:=by
  have hh:rho data=f:=by simpa using hf
  rw[<-hh];exact CW2 data
 have cost:=K7 x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero dn nz) fp bp
 rw[he] at cost
 dsimp only[h];rw[lm]
 clear * - cost line low bl;omega
def C5v (a b c:ℤ):Prop:=
 (c=a/\ a<=b) \/(c=b/\ b<=a) \/(a=b/\ a<=c)
private theorem K2 (x:L) {a b c:EL} (an:a≠0) (bn:b≠0) (cn:c≠0)
 (eq:c=a+b):C5v (ord x a) (ord x b) (ord x c):=by
 subst c
 unfold C5v
 rcases lt_trichotomy (ord x a) (ord x b) with lo|tie|hi
 . left
   rw[(uiJ x an bn lo).2]
   exact ⟨rfl,lo.le⟩
 . right
   right
   exact ⟨tie,by simpa only [<-tie,min_self] using ulG x an bn cn⟩
 right
 left
 rw[add_comm,(uiJ x bn an hi).2]
 exact ⟨rfl,hi.le⟩
private theorem K3 (x:L) {a:EL} (h:∂ a≠0):ord x (∂ a)%2=0:=by
 have odd:ABB a≠0:=by
  intro hz
  apply h
  rw[Ou,hz,zero_pow (by decide)]
 rw[Ou,Vj x odd,Nat.cast_ofNat]
 omega
structure HSI (r e w g a z mid fd AFX u n D chi h:ℤ):Prop where
 unit:C5v u 0 n
 value:C5v (z+a+2*g-w-r) (g+fd-AFX) n
 AE6:(h-w)%2=0/\ (D+u)%2=0
 Ohy:fd-AFX-1<=chi/\ chi%2=0
 derivative:
  (h=2*r-e-a/\ D+u=g+chi) \/
  ∃ order:ℤ,C5v h (2*r-e-a) order/\
   (z+a+2*g-w-r+order-mid)%2=0/\ -1<=order-mid/\
   C5v (z+a+2*g-w-r+order-mid) (g+chi) (D+u)
structure HRi (r e w g a z mid fd AFX u n D h:ℤ):Prop where
 unit:C5v u 0 n
 value:C5v (z+a+2*g-w-r) (g+fd-AFX) n
 AE6:(h-w)%2=0/\ (D+u)%2=0
 derivative:
  C5v h (2*r-e-a) (D+u-(z+a+2*g-w-r)+mid)/\
   -1<=D+u-(z+a+2*g-w-r)
theorem OJQ (data:A.AFC B r) (input:AaX A r) (x:L)
 (J e:K[X]) (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (dl:∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)≠0):
 let s:=data.pointNumbers x m
 let t:=2*s.Xq+s.RE
 let w:=s.Np-s.W4
 let u:=ord x f
 let n:=ord x (f+1)
 let o:=ord x (∂ f/f)
 let l:=ext (KT (D.gj 1)/KT LY)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 (∂ (uuL A B)=0 ->
  HRi t s.RE w s.Np s.leading s.kU
   s.middle s.AOs s.ABa u n o h)/\
 (∂ (uuL A B)≠0 ->
  HSI t s.RE w s.Np s.leading s.kU
   s.middle s.AOs s.ABa u n o (ord x (∂ (uuL A B))) h):=by
 intro s t w u n o l h
 let H:=ext (A6U data)
 let G:=ext (KT (A.WT B))
 let U:=uuL A B
 let V:=l*ext data.direction
 let Lg:=∂ V/V
 let XP:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have hn:H≠0:=u39 data
 have gn:G≠0:=At2 data.Ba0
 have fd:KT A.Ow.den≠0:=AXR A.Ow.ASI
 have AFX:A.BGx B≠0:=right_ne_zero_of_mul data.ASI
 have un:U≠0:=AWI (div_ne_zero fd AFX)
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI AFX
 have cn:XP≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have vn:V≠0:=Z5.nz dl
 have Ln:Lg≠0:=div_ne_zero dl vn
 have fn:f≠0:=Z5.nz df
 have fw:f+1≠0:=by
  intro hz
  have eq:f=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  apply df
  rw[eq,Z5.derivative_one]
 have hfr:rho data=f:=by simpa using hf
 have D68:f+1=H+G*U:=by
  rw[<-hfr,uwA]
  change _=ext (A6U data)+ext (KT (A.WT B))*ext (KT A.Ow.den/A.BGx B)
  rw[<-map_mul,<-mul_div_assoc]
  rfl
 have lm:ord x l=s.middle:=M7V data input x m
 have gd:ord x G=s.Np:=rfl
 have vd:ord x V=s.middle-w:=by
  dsimp only[V]
  rw[Tp x (left_ne_zero_of_mul vn) (AWI data.BDp),lm,M7T data x m]
  change s.middle+(s.W4-s.Np)=_
  dsimp only[w]
  omega
 have K6:ord x Lg=h-s.middle:=by
  change ord x Lg=ord x Lg+ord x l-s.middle
  rw[lm]
  omega
 have init:C5v u 0 n:=by
  simpa only [ord_one] using K2 x fn one_ne_zero fw rfl
 have ho:ord x H=s.kU+s.leading+2*s.Np-w-t:=by
  have q:ord x H=s.kU+s.leading+
    2*(s.Np-3*s.Xq)+s.Akp-
      2*s.BmC-s.RE:=(u2r data x).1
  have ve:=pr.CNO
  have se:=pr.BTx
  have de:=pr.det_eq
  dsimp only[s,t,w] at*
  clear * - q ve se de
  omega
 have uo:ord x U=s.AOs-s.ABa:=by
  dsimp only[U,uuL]
  rw[map_div₀,AOi x (AWI fd) nc]
  rfl
 have co:ord x XP=2*t-s.RE-s.leading-s.middle:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[XP]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
    Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change ↑(4:ℕ)*s.ABa-(↑(4:ℕ)*0+s.RE+s.AUI)=_
  norm_num
  have ff:=pr.A0I
  have sf:=pr.Zd
  have te:=pr.AmH
  dsimp only[s,t] at*
  clear * - ff sf te
  omega
 have K4:C5v (s.kU+s.leading+2*s.Np-w-t)
     (s.Np+s.AOs-s.ABa) n:=by
  have b:=K2 x hn (mul_ne_zero gn un) fw D68
  rw[Tp x gn un,ho,gd,uo,<-add_sub_assoc] at b
  exact b
 have fo:ord x (∂ f)=o+u:=by
  dsimp only[o,u]
  rw[AOi x df fn,sub_add_cancel]
 have even:(h-w)%2=0/\ (o+u)%2=0:=by
  constructor
  .have he:=K3 x dl
   have ho:h=ord x Lg+ord x l:=rfl
   have hv:ord x Lg=ord x (∂ V)-(s.middle-w):=AOi x dl vn |>.trans (by rw[vd])
   have e:h-w=ord x (∂ V):=by clear * - ho hv lm;omega
   rwa[e]
  rw[<-fo]
  exact K3 x df
 have dg:∂ G=0:=by
  dsimp only[G]
  rw[lB,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have dev:∂ f=∂ H+G*∂ U:=by
  have p:=congrArg Ou D68
  rw[ufR,Z5.derivative_one,add_zero,ufR,ugO,dg,zero_mul,zero_add] at p
  exact p
 have lg:∂ H/H+XP=Lg:=IEs data e Zm
 have caseH (dh:∂ H≠0):
   C5v h (2*t-s.RE-s.leading) (ord x (∂ H)-ord x H+s.middle)/\
   -1<=ord x (∂ H)-ord x H:=by
  have ident:∂ H/H=Lg+XP:=by
   rw[<-lg,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have b:=K2 x Ln cn (div_ne_zero dh hn) ident
  rw[AOi x dh hn,K6,co] at b
  have lower:=ugV x hn dh
  change ord x H-ord x H%2<=_ at lower
  constructor
  .unfold C5v at b ⊢
   omega
  omega
 constructor
 .intro dz
  change ∂ U=0 at dz
  have de:∂ f=∂ H:=by rwa[dz,mul_zero,add_zero] at dev
  have dh:∂ H≠0:=by rw[<-de];exact df
  have eq:ord x (∂ H)=o+u:=de ▸ fo
  have b:=caseH dh
  rw[eq,ho] at b
  exact ⟨init,K4,even,b⟩
 intro dz
 change ∂ U≠0 at dz
 have Hrn:=Tp x gn dz
 have K5:s.AOs-s.ABa-1<=ord x (∂ U)/\ ord x (∂ U)%2=0:=by
  have b:=ugV x un dz
  change ord x U-ord x U%2<=_ at b
  rw[uo] at b
  exact ⟨by omega,K3 x dz⟩
 by_cases dh:∂ H=0
 .have a:ord x XP=ord x Lg:=by
   rw[dh,zero_div,zero_add] at lg
   rw[lg]
  have b:=congrArg (ord x) dev
  rw[dh,zero_add,fo,Hrn,gd] at b
  refine ⟨init,K4,even,K5,.inl ⟨?_,b⟩⟩
  clear * - a co K6
  omega
 have p:=caseH dh
 have K8:=K3 x dh
 have T:=K2 x dh (mul_ne_zero gn dz) df dev
 rw[fo,Hrn,gd] at T
 let j:=ord x (∂ H)-ord x H+s.middle
 have eq:s.kU+s.leading+2*s.Np-w-t+j-s.middle=ord x (∂ H):=by
  dsimp only[j]
  clear * - ho
  omega
 refine ⟨init,K4,even,K5,.inr ⟨j,p.1,?_,?_,?_⟩⟩
 .rwa[eq]
 .dsimp only[j]
  omega
 rwa[eq]
end
end ProximityPrize.SubmissionBinaryLower.T60
