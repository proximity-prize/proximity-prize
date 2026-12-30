import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTMiddle69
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
structure AZh (i v k r e w g a:ℤ):Prop where
  shift:a+2*g-2*w<=k \/r-2*w<=2*k
  three:g=0 ->v=1 ->k=1-2*w \/2+r-2*w<=2*k
  small:g=0 ->r=1 ->w=1 ->False
  ZU:w<=r+i \/2*w+e<=r+2*g+2*i \/10*w+4*e<=8*r+8*g+10*i+4
private theorem K5 {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (full:r<=q) (Hg6:r+2*i<2*w):
    2*w+e<=r+2*g+2*i \/10*w+4*e<=8*r+8*g+10*i+4:=by
  have h:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  by_cases hm:q<=(m+1)/2+b+i
  .left;omega
  right;omega
private theorem K6 {b:ℤ} {kind:ZR} {n:lI}
    (p:AIk kind n)
    (st:ugh.YC kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4))
    (X4:2*n.Xq+n.RE+kind.lowAllowance<n.Np-n.W4 ->
       n.Np-n.W4=2*n.Np+n.leading-(2*n.Xq+n.RE)):
    AZh kind.lowAllowance kind.threeCredit n.tE (2*n.Xq+n.RE)
      n.RE (n.Np-n.W4) n.Np n.leading:=by
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  have sr:r=n.AVK+2*n.ABa:=by
    have h:=p.Zd
    have z:=p.AmH
    unfold r
    omega
  have pair:2*n.BQf=r+n.AI5-2*w:=by
    have u:=p.Cfw
    have v:=p.BJv
    have q:=p.tX
    unfold w;omega
  have pm:n.BMB=n.leading+2*n.Np-2*w:=by
    have a:=p.CCq
    unfold w;omega
  have nq:0<=n.AI5:=by
    have u:=p.Bxn
    have v:=p.CQ7
    omega
  have shift:2*w-r<=max 0 (2*n.AGU-n.AI5)+2*kind.lowAllowance:=by
    have h:=p.CLx
    have l:=p.XC
    have v:=p.BJv
    unfold w
    omega
  have cost:=p.B84
  unfold lI.AXk lI.ATJ at cost
  rw [p.umD] at cost
  have MO:n.Ajb-kind.lowAllowance-(n.Np-w)-
      (max 0 (n.AI5-(n.AGU+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.Aiw+2*n.ABa:=by
    have eq:n.Np-w=n.W4:=by unfold w;omega
    rwa [eq]
  have K3:=K5 p.Zd p.tX sr p.Avg shift MO
  have tri:=p.Epa
  change AZh _ _ _ r _ w _ _
  constructor
  .omega
  .intro g v
   have kt:kind=.three:=by clear * - v;cases kind <;> simp_all [ZR.threeCredit]
   have tp:=p.Cwn
   have a:=p.CWL kt
   have Kw:=p.GRK kt
   have m:=p.Bxn
   omega
  .intro g er ew
   have en:n.RE=1:=by
    have v:=p.A7M
    unfold r at er
    omega
   have ho:kind.isNode=0:=by
    by_contra hn
    have ok:kind.isNode=1:=by clear * - hn;cases kind <;> simp_all [ZR.isNode]
    have he:=p.BO2 ok
    rw[if_neg (by omega)] at he
    omega
   have iz:kind.lowAllowance=0:=by
    clear * - ho;cases kind <;> simp_all [ZR.isNode,ZR.lowAllowance]
   have qr:r<=n.AI5:=by
    have u:=p.uiX
    have a:=p.BmB
    have b:=p.Zd
    have q:=p.tX
    omega
   have c:=K3 qr (by omega)
   omega
  .by_cases z:w<=r+kind.lowAllowance
   .exact Or.inl z
   right
   have u:=X4 (by exact lt_of_not_ge z)
   change w=2*n.Np+n.leading-r at u
   have ki:=st.k
   have ii:=st.ii
   have rn:=st.rn
   change 0<=r at rn
   have h:=p.DO5
   exact K3 (by omega) (by omega)
theorem uqy {AA0:Bool} (data:A.AFC B r) (input:AaX A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:Bc3 AA0 j l (oM D x) (uem D x) (udQ D x)
      (ord x (ext A.AY2)) (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B)))
      (ord x (ext (A.AHp B))) (ord x (ext (KT (A.WT B)))-ord x (ext R))
      (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (D.gj 2)))) z u a d):
    AZh (oM D x) (udQ D x) (ord x (ext A.AY2))
      (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))) (ord x (ext (A.AHp B)))
      (ord x (ext (KT (A.WT B)))-ord x (ext R))
      (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.Kw x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.Kw input.ADn x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply K6 p fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))+kind.lowAllowance<
    ord x (ext (KT (A.WT B)))-ord x (ext R) ->_
  intro z0
  change ord x (ext (KT (A.WT B)))-ord x (ext R)=
    2*ord x (ext (KT (A.WT B)))+ord x (ext (KT (D.gj 2)))-
     (2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  .omega
  .exact u.resolve_left (not_le.mpr z0)
  .omega
  .exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69
section ProofsTZ5Locator67
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => Ou
structure Split (Ws:E):Prop where
 nz:Ws ≠ 0
 dy:∂ Ws ≠ 0
 simple:∀ l:ℕ,l<4 ->∃ V:E,∂ V=0/\ ∂ Ws=V^(2^l)
 split:∀ l:ℕ,l<4 ->∃ P V:E,P ≠ 0/\ (∀ x,0<=ord x P)/\
   Mb P<2*(2:ℤ)^l/\ Ws/∂ Ws=P+(V^2)^(2^l)
lemma nz {A:E} (d:∂ A ≠ 0):A ≠ 0:=by
 intro h
 apply d
 rw[h,umm]
lemma uzS (A:E):∂ (A^2)=0:=by
 rw[pow_two,ugO,mul_comm A,CharTwo.add_self_eq_zero]
lemma add_zero (A:E):A+A=0:=CharTwo.add_self_eq_zero _
lemma DZU (a b:E) (d:ℕ):
 (a+b)^(2^d)=a^(2^d)+b^(2^d):=
 add_pow_char_pow _ _ 2 d
lemma Dz5 {A V:E} (dv:∂ V=0):∂ (A+V)=∂ A:=by
 rw[ufR,dv,_root_.add_zero]
lemma Sj2 {l:ℕ} (small:l<4) {p n a b:ℤ} (AEK:p=(2:ℤ)^l)
 (low:n-n%2<=p*a) (hi:a-a%2<=b):max (n-n%16) (n+2-(n+2)%16-4)<=p*b:=by
 rw[max_le_iff]
 subst p
 interval_cases l<;>norm_num at* <;>omega
lemma IEi {A:E} (an:A≠0) (da:∂ A≠0) (x:F):
 ord x (A/∂ A)<=ord x A%2:=by
 rw[AOi x an da]
 have:=ugV x an da
 omega
lemma JqT {A:E} (an:A≠0) (da:∂ A≠0):
 1<=Mb (A/∂ A):=by
 rw[ufz an da]
 have:=ujh A da
 omega
variable {Ws M U:FractionRing (Polynomial F)} {l:Nat}
lemma AHX (s:Split Ws) (A:E) (sm:l<4)
 (eq:A+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0):
 ∃ P W:E,P≠0/\ (∀x,0<=ord x P)/\ Mb P<2*(2:ℤ)^l/\
  W≠0/\ ∂ W=∂ U/\ A+P=W^(2^l):=by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[ufR,uzS,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[DZU,<-eq,de,<-add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]
lemma M3L (s:Split Ws) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0):
 Mb ((∂ U)^(2^l)/(M/∂ M)^2)<=0:=by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=AHX s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=JqT mn dm
 rw[ufz (pow_ne_zero _ du) (pow_ne_zero _ an),udA du,
   udA an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l<;>norm_num at* <;>omega
lemma JrC (s:Split Ws) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0) (x:F):
 -2*(ord x M%2)<=ord x ((∂ U)^(2^l)/(M/∂ M)^2):=by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=AHX s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,Vj x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=IEi mn dm x
 have r:=reg x
 rw[AOi x (pow_ne_zero _ du) (pow_ne_zero _ an),Vj x du,
   Vj x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l<;>norm_num at* <;>omega
variable {f:FractionRing (Polynomial F)}
lemma derivative_one:∂ (1:E)=0:=by
 rw[<-one_pow (2:ℕ),uzS]
lemma LHb (df:∂ f≠0) (x:F):
 ord x (f+1)-ord x (f+1)%2<=ord x (∂ f):=by
 have dz:∂ (f+1)=∂ f:=Dz5 derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=ugV x (nz dn) dn
 rwa[dz] at b
lemma OjO (s:Split Ws) (df:∂ f≠0) (x:F)
 (ey:0<=ord x Ws) (uy:ord x (∂ Ws)=0) (fu:ord x f=0)
 (nh:12<=ord x (f+1)):
 ord x (∂ (Ws*f))=0:=by
 have lo:=LHb df x
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[Tp x s.dy (nz df),Tp x s.nz df]
   omega)
 rw[ugO,h.2,Tp x s.dy (nz df),uy,fu,_root_.add_zero]
lemma HCx (s:Split Ws) (df:∂ f≠0) (dm:∂ (Ws*f)≠0) (x:F)
 (uy:ord x (∂ Ws)=0) (fu:ord x f=0) (pos:0<ord x Ws+ord x (∂ f/f)):
 ord x (∂ (Ws*f))=0/\
 ord x (Ws*f/∂ (Ws*f)+Ws/∂ Ws)=ord x (∂ f/f)+2*ord x Ws:=by
 rw[AOi x df (nz df),fu,sub_zero] at pos ⊢
 have h:=uiJ x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[Tp x s.dy (nz df),Tp x s.nz df,uy,fu]
   omega)
 have unit:ord x (∂ (Ws*f))=0:=by
  rw[ugO,h.2,Tp x s.dy (nz df),uy,fu,_root_.add_zero]
 refine ⟨unit,?_⟩
 have eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=Ws^2*∂ f/(∂ (Ws*f)*∂ Ws):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[ugO]
  linear_combination (Ws*f*∂ Ws)*CharTwo.two_eq_zero (R:=E)
 rw[eq,AOi x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   Tp x (pow_ne_zero 2 s.nz) df,Vj x s.nz,Tp x dm s.dy,unit,uy]
 norm_num
 omega
lemma Jtz (df:∂ f≠0) (x:F) (fu:ord x f=0) (K7:ord x (f+1)%2=1):
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have dz:∂ (f+1)=∂ f:=Dz5 derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 rw[AOi x df (nz df),fu,sub_zero,<-dz]
 exact (uq2 x (nz dn) K7).2
lemma DE8 (df:∂ f≠0) (x:F) (fu:ord x f=0):
 ord x (f+1)-ord x (f+1)%2<=ord x (∂ f/f):=by
 rw[AOi x df (nz df),fu,sub_zero]
 exact LHb df x
lemma SiM {g e D c b p:ℤ} (sm:l<4) (hp:p=(2:ℤ)^l) (gd:32∣g)
 (ord:p*c=D+2*e) (der:c-c%2<=b):
 D-8<=p*b-2*e/\ (g-2*e<=p*b-2*e \/2*D-g+2*e<=p*b-2*e):=by
 subst p
 interval_cases l<;>norm_num at* <;>omega
def Ms6 (e D y:ℤ):Prop:=
 ∀g:ℤ,32∣g ->D-8<=y/\ (g-2*e<=y \/2*D-g+2*e<=y)
lemma LHi (s:Split Ws) (df:∂ f≠0) (dm:∂ (Ws*f)≠0) (sm:l<4)
 (eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Ws) (uy:ord x (∂ Ws)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)):
 Ms6 (ord x Ws) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Ws*f/∂ (Ws*f))^2)):=by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Ws+ord x (∂ f/f)
 .obtain ⟨unit,ord⟩:=HCx s df dm x uy fu pos
  rw[eq,Vj x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[AOi x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     Vj x du,Vj x (div_ne_zero mn dm),AOi x mn dm,unit,
     Tp x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact SiM sm rfl gd ord (ugV x (nz du) du)
 have lo:=DE8 df x fu
 have bound:=JrC s mn dm sm eq du x
 rw[Tp x s.nz (nz df),fu,_root_.add_zero] at bound
 omega
lemma MrF (s:Split Ws) (df:∂ f≠0) (dm:∂ (Ws*f)≠0)
 (R:E) (eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=R^(16:ℕ)) (x:F)
 (ey:0<=ord x Ws) (uy:ord x (∂ Ws)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)):
 (ord x (∂ f/f)+2*ord x Ws)%16=0:=by
 by_cases pos:0<ord x Ws+ord x (∂ f/f)
 .have h:=(HCx s df dm x uy fu pos).2
  have rn:R≠0:=by
   intro rz
   have z:ord x (0:E)=0:=by simp[ord]
   rw[eq,rz,zero_pow (by decide:(16:ℕ)≠0),z] at h
   omega
  rw[eq,Vj x rn] at h
  norm_num at h
  omega
 have lo:=DE8 df x fu
 omega
lemma SlO (s:Split Ws) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Ws*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Ws) (nh:12<=ord x (f+1)):
 max (ord x Ws+ord x (f+1)-(ord x Ws+ord x (f+1))%16) (ord x Ws+ord x (f+1)+2-(ord x Ws+ord x (f+1)+2)%16-4)<=(2:ℤ)^l*ord x (∂ U):=by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Ws*(f+1))=(U+V)^(2^l):=by
  rw[DZU,<-hv,<-eq,mul_add,mul_one,ufR]
 have dz:∂ (U+V)=∂ U:=Dz5 dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Ws*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=ugV x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,Vj x nn,Nat.cast_pow,Nat.cast_ofNat,Tp x s.nz (nz fn)] at h
 have q:=ugV x nn dn
 rw[dz] at q
 exact Sj2 sm rfl (by omega:ord x Ws+ord x (f+1)-(ord x Ws+ord x (f+1))%2<=(2:ℤ)^l*ord x (U+V)) q
lemma M8s (s:Split Ws) (A R:E) (eq:A+Ws/∂ Ws=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0):16∣ord x A:=by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[DZU,show 2^4=(16:ℕ) by decide,<-eq,de,<-add_assoc,
   add_assoc (A+P),<-pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=uiJ x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn;apply z.1
  rw[h,hn,zero_pow (by decide:2^4≠(0:ℕ))]
 rw[<-z.2,h,Vj x n]
 norm_num
def Ci2 (m:ℤ):ℤ:=if 8<=m%16 then -8 else if 4<=m%16 then -4 else 0
lemma Oio {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4<=1)
 (lo:a-a%2<=b) (bd:t-p*a<=t%2) (dv:t-p*a<0 ->16∣t-p*a):
 Ci2 t<=p*(b-a):=by
 have alt:t-p*a=0 \/t-p*a=1 \/16∣t-p*a:=by
  by_cases n:t-p*a<0
  .exact .inr (.inr (dv n))
  omega
 clear dv
 unfold Ci2
 subst p
 interval_cases l<;>norm_num at* <;>split_ifs<;>omega
lemma MrE (s:Split Ws) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Ws/∂ Ws=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4<=1):
 Ci2 (ord x M)<=ord x ((∂ U/U)^(2^l)):=by
 have un:=nz du
 have b:=IEi mn dm x
 have d:=M8s s _ R eq (div_ne_zero mn dm) x
 rw[AOi x mn dm,de,Vj x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[Vj x (div_ne_zero du un),AOi x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[<-de]
  exact uzS (ABB M)
 exact Oio pos sm rfl tw (ugV x un du) b d
lemma LKH (s:Split Ws) (df:∂ f≠0) (dm:∂ (Ws*f)≠0) (sm:l<4)
 (de:∂ (Ws*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Ws) (eu:ord x Ws<=1) (uy:ord x (∂ Ws)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:Ci2 (ord x (Ws*f))<=ord x ((∂ U/U)^(2^l))):
 max (ord x Ws+ord x (f+1)-(ord x Ws+ord x (f+1))%16) (ord x Ws+ord x (f+1)+2-(ord x Ws+ord x (f+1)+2)%16-4)<=ord x ((∂ U/U)^(2^l)):=by
 by_cases h:ord x Ws+ord x (f+1)<14
 .rw[Tp x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold Ci2 at lo
  rw[max_le_iff]
  split_ifs at lo<;>omega
 have q:=SlO s df sm de du x ey (by omega)
 have z:=OjO s df x ey uy fu (by omega)
 rw[de,Vj x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[Vj x (div_ne_zero du (nz du)),AOi x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q
def BHH (Ws f:E) (x:F):Prop:=
  0<=ord x Ws/\ ord x Ws<=1/\ ord x (∂ Ws)=0/\ ord x f=0/\ 0<ord x (f+1)
def Lbj (Ws f T:E):Prop:=
  (∀x:F,-2*(ord x (Ws*f)%2)<=ord x T)/\
  ∀x:F,BHH Ws f x ->Ms6 (ord x Ws) (ord x (∂ f/f)) (ord x T)
def Second (Ws f T:E):Prop:=
  (∀x:F,Ci2 (ord x (Ws*f))<=ord x T)/\
  ∀x:F,BHH Ws f x ->(ord x (∂ f/f)+2*ord x Ws)%16=0/\
   max (ord x (f+1)+ord x Ws-(ord x (f+1)+ord x Ws)%16) (ord x (f+1)+ord x Ws+2-(ord x (f+1)+ord x Ws+2)%16-4)<=ord x T
theorem three (s:Split Ws) (df:∂ f≠0) (tw:∀x:F,ord x (Ws*f)%4<=1):
 (∃R:E,∂ (Ws*f)=R^(2^4)) \/
 ∃ T:E,Mb T<=0/\ (Lbj Ws f T \/Second Ws f T):=by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Ws*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 .exact Or.inl ⟨R,dr⟩
 have dm:∂ (Ws*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Ws*f/∂ (Ws*f)+Ws/∂ Ws) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 .have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have KX:=fun x=>MrE s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨KX,?_⟩⟩
  .rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨MrF s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact LKH s df dm sm de dw x ey eu uy fu nh (KX x)
 refine ⟨_,M3L s mn dm hs eq du,Or.inl ⟨JrC s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact LHi s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "jK" => algebraMap K L
private lemma K2 {a:K[X]} (ha:a≠0):KT a≠0:=
 (_root_.map_ne_zero_iff KT (IsFractionRing.injective K[X] E)).mpr ha
theorem At2 {a:K[X]} (ha:a≠0):ext (KT a)≠0:=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (K2 ha)
theorem EYt:Ou (ext (A.AHp B))=(ext (KT B.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have Gbp:(ACN (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[ACN,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change Ou (ext (algebraMap K[X] E (ACN (C A.eta) B.num B.den)))=_
 rw[uh8,ufU,Gbp,map_pow,map_pow]
private lemma K4 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (an:a≠0) (bn:b≠0) (h:u*b^128=a^4*v+c^128):
 v/b^128=(u+(c/b)^128)/a^4:=by
 have nb:=pow_ne_zero 128 bn
 rw[div_pow,div_eq_div_iff nb (pow_ne_zero 4 an),add_mul,div_mul_cancel₀ _ nb,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
theorem GBh (J e:K[X]) (en:e≠0) (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5)):
 Z5.Split (ext (A.AHp B)):=by
 let BPm:=ext (KT J)
 let AeD:=ext (KT e)
 let XY:=ext (KT (C A.gamma))
 let y₀:=ext (A.AHp B)
 have an:=At2 (C_ne_zero.mpr A.AoP)
 have ee:=At2 en
 have dy:Ou y₀=AeD^128:=by
  dsimp only[y₀,AeD]
  rw[EYt,Zm,map_pow,map_pow,<-pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B),?_,?_,?_⟩
 .rw[dy]
  exact pow_ne_zero _ ee
 .intro l sm
  refine ⟨(AeD^(2^(6-l)))^2,Z5.uzS _,?_⟩
  rw[dy,<-pow_mul,<-pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l<;>decide]
 intro l sm
 have loc:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
 rw[lB,Zm,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at loc
 have h:=congrArg (fun p:K[X]=>ext (KT p)) loc
 simp only[map_mul,map_pow,map_add] at h
 have eq:y₀/Ou y₀=(ext (KT LY)+(BPm/AeD)^128)/XY^4:=by
  rw[dy]
  apply K4 (a:=XY) (b:=AeD) (c:=BPm) an ee
  dsimp only[y₀,Ym.AHp,BPm,XY,AeD]
  rw[Zm]
  exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP (l+1) (by omega)
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have hc:c^(2^(l+1))=XY^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[BJl,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
 let V:=(ext (KT high)+(BPm/AeD)^(2^(6-l)))/c
 refine ⟨ext (KT low)/XY^4,V,div_ne_zero (At2 ln) (pow_ne_zero 4 an),?_,?_,?_⟩
 .intro x
  rw[AOi x (At2 ln) (pow_ne_zero 4 an),Vj x an,uiZ,ucj]
  simp
 .rw[ufz (At2 ln) (pow_ne_zero 4 an),udA an,
     uec jK _ (K2 ln),uec jK _ (K2 (C_ne_zero.mpr A.AoP))]
  simp only[KT,AAJ,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at deg
  exact_mod_cast deg
 .rw[eq,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,<-pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,hc,Z5.DZU,<-pow_mul (BPm/AeD),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l<;>decide,
      <-add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
