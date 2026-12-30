import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem uv8 (p q:F[X]) (qn:ι q≠0):
  Ou (ι p/ι q)=ι (p*q).derivative/(ι q)^2:=by
 rw[uv7 _ _ qn,ufU,ufU,
  derivative_mul,map_add,map_mul,map_mul]
theorem uq2 (x:F) {v:E} (vn:v≠0) (h:ord x v%2=1):
  Ou v≠0/\ord x (Ou v)=ord x v-1:=by
 obtain ⟨p,q,Jfm,repr⟩:=IsFractionRing.div_surjective F[X] v
 have qn:=nonZeroDivisors.ne_zero Jfm
 have pn:p≠0:=fun z=>vn (by rw[<-repr,z,map_zero,zero_div])
 have nz (p:F[X]) (pn:p≠0):ι p≠0:=fun z=>pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have or:=ICQ (x:=x) pn qn repr.symm
 rw[or] at h
 have hm:(p*q).rootMultiplicity x%2=1:=by
  rw[rootMultiplicity_mul (mul_ne_zero pn qn)]
  omega
 obtain ⟨nzD,ordD⟩:=(u4G x (p*q) (mul_ne_zero pn qn)).1 hm
 have L5:Ou v=ι (p*q).derivative/(ι q)^2:=by
  rw[<-repr,uv8 _ _ (nz _ qn)]
 refine ⟨L5 ▸ div_ne_zero (nz _ nzD) (pow_ne_zero 2 (nz _ qn)),?_⟩
 rw[L5,AOi x (nz _ nzD) (pow_ne_zero 2 (nz _ qn))]
 rw[Vj _ (nz _ qn),AKm,AKm,or,ordD,rootMultiplicity_mul (mul_ne_zero pn qn)]
 omega
theorem ugV (x:F) {v:E} (vn:v≠0) (dn:Ou v≠0):
  ord x v-ord x v%2<=ord x (Ou v):=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] v
 have qne:=nonZeroDivisors.ne_zero qn
 have pne:p≠0:=fun z=>vn (by rw[<-repr,z,map_zero,zero_div])
 have nz (f:F[X]) (hn:f≠0):ι f≠0:=fun z=>hn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have dp:(p*q).derivative≠0:=fun z=>dn (by
  rw[<-repr,uv8 _ _ (nz _ qne),z,map_zero,zero_div])
 have d:=(IES x (p*q) (mul_ne_zero pne qne) dp).1
 rw[rootMultiplicity_mul (mul_ne_zero pne qne)] at d
 rw[<-repr,uv8 _ _ (nz _ qne),AOi x (nz _ dp) (pow_ne_zero 2 (nz _ qne)),
  Vj x (nz _ qne),AKm,AKm,uo4 _ pne qne]
 omega
theorem uhJ (v:E):Ou (v^2)=0:=by
 rw[pow_two,ugO,mul_comm (Ou v) v]
 exact CharTwo.add_self_eq_zero _
theorem u5L (v:E):Ou (v^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,uhJ]
theorem SiQ (v:E):Ou (v^3)=v^2*Ou v:=by
 rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one,ugO,uhJ,zero_mul,zero_add]
theorem u8Q (x:F) (p q:F[X]) (qne:q≠0)
  (flat:q.derivative=0) (n:ℕ) (divides:(X-C x)^n*q∣p.derivative):
  Ou (ι p/ι q)=0\/(n:ℤ)<=ord x (Ou (ι p/ι q)):=by
 have qn:ι q≠0:=fun z=>qne ((IsFractionRing.injective F[X] E) (by simpa using z))
 have d:Ou (ι p/ι q)=ι p.derivative/ι q:=by
  rw[uv7 _ _ qn,ufU,ufU,flat,
   map_zero,mul_zero,add_zero]
  field_simp
 by_cases pn:p.derivative=0
 .exact Or.inl (by rw[d,pn,map_zero,zero_div])
 refine Or.inr ?_
 obtain ⟨U,hU⟩:=divides
 have Un:U≠0:=fun z=>pn (by rw[hU,z,mul_zero])
 have h:=congrArg (Polynomial.rootMultiplicity x) hU
 have zn:=pow_ne_zero n (X_sub_C_ne_zero x)
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero zn qne) Un),
  rootMultiplicity_mul (mul_ne_zero zn qne),rootMultiplicity_X_sub_C_pow] at h
 rw[d,uo4 x pn qne]
 omega
omit [PerfectRing F 2] in
theorem u2Z (x:F) {a b c:E} (an:a≠0) (bn:b≠0) (cn:c≠0)
  (ACX:ord x a<ord x b) (AM1:ord x a<ord x c):ord x (a+b+c)=ord x a:=by
 rw[add_assoc]
 by_cases z:b+c=0
 .rw[z,add_zero]
 have h:=ulG x bn cn z
 exact (uiJ x an z (by omega)).2
end
section
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
open Polynomial
local notation "E" => FractionRing F[X]
omit [PerfectRing F 2] in
private theorem K9 (a b c V M d e R:E) (dn:d≠0) (rn:R≠0)
  (eq:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  c=a*R^4*(((V+M*e^2*R/d^2)/R)^4+M^3)+b*V^2:=by
 rw[eq,div_pow,show (V+M*e^2*R/d^2)^4=V^4+(M*e^2*R/d^2)^4 from
  add_pow_char_pow V (M*e^2*R/d^2) 2 2]
 field_simp
 ring
theorem Mx4 (x:F) (U M lam:E) (mn:M≠0) (ln:lam≠0)
  (mo:ord x M=0) (lo:ord x lam=0) (md:Ou M=lam):
  U^4+M^3≠0/\ord x (U^4+M^3)<=1:=by
 have e:Ou (U^4+M^3)=M^2*lam:=by
  rw[ufR,u5L,SiQ,md,zero_add]
 have dn:Ou (U^4+M^3)≠0:=e ▸ mul_ne_zero (pow_ne_zero 2 mn) ln
 have n:U^4+M^3≠0:=by
  intro z
  apply dn
  rw[z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have h:=ugV x n dn
 rw[e,Tp _ (pow_ne_zero 2 mn) ln,Vj _ mn,mo,lo] at h
 exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private theorem L6 (x:F) (U M:E) (mn:M≠0) (mo:ord x M=1):
  U^4+M^3≠0/\ord x (U^4+M^3)<=3:=by
 have m:ord x (M^3)=3:=by rw[Vj _ mn,mo];norm_num
 by_cases un:U=0
 .simpa only [un,zero_pow (by decide:4≠0),zero_add,m] using
   (show M^3≠0/\(3:ℤ)<=3 from ⟨pow_ne_zero 3 mn,le_rfl⟩)
 have u:=Vj x un 4
 by_cases h:ord x (U^4)<ord x (M^3)
 .obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) h
  exact ⟨n,by omega⟩
 .have lt:ord x (M^3)<ord x (U^4):=by omega
  obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt
  rw[add_comm] at n e
  exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private theorem Kj (x:F) (U M:E) (un:U≠0) (mn:M≠0)
  (mo:ord x M=1):ord x (U^4+M^3)=min (4*ord x U) 3:=by
 have m:ord x (M^3)=3:=by rw[Vj _ mn,mo];norm_num
 have u:ord x (U^4)=4*ord x U:=by rw[Vj _ un];norm_num
 by_cases h:4*ord x U<3
 .have lt:ord x (U^4)<ord x (M^3):=by omega
  rw[(uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) lt).2,u,min_eq_left h.le]
 .have lt:ord x (M^3)<ord x (U^4):=by omega
  rw[add_comm,(uiJ x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt).2,m,min_eq_right (by omega)]
omit [CharP F 2] [PerfectRing F 2] in
private theorem K4 (x:F) (a b c:E) (an:a≠0) (bn:b≠0)
  (sum:c=a+b) (low:ord x a<ord x c):ord x a=ord x b:=by
 by_contra! h
 rcases lt_or_gt_of_ne h with ls|ls
 .have e:=(uiJ x an bn ls).2
  rw[<-sum] at e
  omega
 .have e:=(uiJ x bn an ls).2
  rw[add_comm,<-sum] at e
  omega
theorem RjK (x:F) (a b c V M d e R lam:E) (yn τ:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (rn:R≠0) (ln:lam≠0)
  (Gas:ord x M=0) (L7:ord x lam=0) (md:Ou M=lam)
  (bo:0<=ord x b) (co:0<=ord x c) (Qw:ord x R<0)
  (GZC:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (wr:5*(-ord x V)<=ord x a+ord x b-yn+8*τ)
  (AE6:(ord x a+ord x b-yn)%2=0) (L8:0<=yn/\yn<=1):
  3*(-ord x R)<=ord x a\/20*(-ord x R)+3*ord x b-3*yn<=7*ord x a+16*τ:=by
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 obtain ⟨zn,zo⟩:=Mx4 x U M lam Mn ln Gas L7 md
 change Xi≠0 at zn
 change ord x Xi<=1 at zo
 have form:c=a*R^4*Xi+b*V^2:=K9 a b c V M d e R dn rn GZC
 have K3:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,Tp _ an (pow_ne_zero 4 rn),Vj _ rn]
  ring
 have bV:ord x (b*V^2)=ord x b+2*ord x V:=by rw[Tp _ bn (pow_ne_zero 2 vn),Vj _ vn];ring
 by_cases ZU:3*(-ord x R)<=ord x a
 .exact Or.inl ZU
 have low:ord x (a*R^4*Xi)<ord x c:=by rw[K3];omega
 have tie:=K4 x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) form low
 rw[K3,bV] at tie
 have AAO:20*(-ord x R)<=7*ord x a-3*ord x b+5*ord x Xi-2*yn+16*τ:=by omega
 by_cases yy:yn=0
 .have L9:ord x Xi%2=0:=by omega
  exact Or.inr (by omega)
 .exact Or.inr (by omega)
theorem RjO (Qw leading:ℤ) (pos:0<Qw) (row:20*Qw<=7*leading+3):
  11*Qw<=4*leading:=by
 by_cases ZU:4<=Qw
 .omega
 have h:Qw=1\/Qw=2\/Qw=3:=by omega
 rcases h with h|h|h<;>rw[h] at row ⊢<;>omega
omit [PerfectRing F 2] in
theorem JiW (x:F) (a b c V M d e R:E) (AF5 AeD:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (rn:R≠0)
  (Mon:ord x M=1) (co:AF5<=ord x c)
  (form:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (wr:5*(-ord x V)+AeD<=ord x a+ord x b-1):
  4*(-ord x R)+AF5-3<=ord x a \/
   20*(-ord x R)<=7*ord x a-3*(ord x b-1)+10-2*AeD:=by
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 obtain ⟨zn,zo⟩:=L6 x U M Mn Mon
 change Xi≠0 at zn
 change ord x Xi<=3 at zo
 have C:c=a*R^4*Xi+b*V^2:=K9 a b c V M d e R dn rn form
 have K3:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,Tp _ an (pow_ne_zero 4 rn),Vj _ rn]
  ring
 have bV:ord x (b*V^2)=ord x b+2*ord x V:=by rw[Tp _ bn (pow_ne_zero 2 vn),Vj _ vn];ring
 by_cases high:AF5<=ord x (a*R^4*Xi)
 .rw[K3] at high
  exact Or.inl (by omega)
 have low:ord x (a*R^4*Xi)<ord x c:=by omega
 have tie:=K4 x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) C low
 rw[K3,bV] at tie
 exact Or.inr (by omega)
def Fj6 (a H ρ τ m AF5:ℤ):Prop:=
 ∃ AFP:ℤ,
  ((-m-ρ<1-2*τ/\AFP=a-4*m) \/
   (1-2*τ< -m-ρ/\AFP=a+4+4*ρ-8*τ) \/
   (-m-ρ=1-2*τ/\a+4+4*ρ-8*τ<=AFP/\AFP<=a+4*ρ+3))/\
  ((AF5<=AFP/\AF5<=1+H-2*m)\/AFP=1+H-2*m)
omit [PerfectRing F 2] in
theorem RjN (x:F) (a b c V M d e R:E) (AF5:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (Mn:M≠0) (dn:d≠0) (en:e≠0) (rn:R≠0)
  (Mon:ord x M=1) (Itm:ord x e=0) (dr:0<ord x d) (co:AF5<=ord x c)
  (form:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  Fj6 (ord x a) (ord x b-1) (ord x R) (ord x d) (-ord x V) AF5:=by
 let C8A:=V/R
 let Dcm:=M*e^2/d^2
 let U:=(V+M*e^2*R/d^2)/R
 let Xi:=U^4+M^3
 have K2:U=C8A+Dcm:=by unfold U C8A Dcm;field_simp
 have K5:C8A≠0:=div_ne_zero vn rn
 have K6:Dcm≠0:=div_ne_zero (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn)
 have Kl:ord x C8A=ord x V-ord x R:=AOi x vn rn
 have DUZ:ord x Dcm=1-2*ord x d:=by
  unfold Dcm
  rw[AOi _ (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn),
   Tp _ Mn (pow_ne_zero 2 en),Vj _ en,Vj _ dn,Mon,Itm]
  ring
 obtain ⟨zn,zo⟩:=L6 x U M Mn Mon
 change Xi≠0 at zn
 change ord x Xi<=3 at zo
 have sum:c=a*R^4*Xi+b*V^2:=K9 a b c V M d e R dn rn form
 have K8:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,Tp _ an (pow_ne_zero 4 rn),Vj _ rn]
  ring
 have K7:ord x (b*V^2)=ord x b+2*ord x V:=by rw[Tp _ bn (pow_ne_zero 2 vn),Vj _ vn];ring
 refine ⟨ord x (a*R^4*Xi),?_,?_⟩
 .rcases lt_trichotomy (ord x C8A) (ord x Dcm) with h|h|h
  .obtain ⟨n,e⟩:=uiJ x K5 K6 h
   have Un:U≠0:=K2.symm ▸ n
   have small:4*ord x U<=3:=by rw[K2,e];omega
   have xi:ord x Xi=4*ord x U:=by
    unfold Xi
    rw[Kj x U M Un Mn Mon,min_eq_left small]
   rw[K8,xi,K2,e]
   exact Or.inl ⟨by omega,by omega⟩
  .have lo:4*(1-2*ord x d)<=ord x Xi:=by
    by_cases u:U=0
    .unfold Xi
     rw[u,zero_pow (by decide:4≠0),zero_add,Vj _ Mn,Mon]
     omega
    have r:min (ord x C8A) (ord x Dcm)<=ord x U:=
     K2.symm ▸ ulG x K5 K6 (K2 ▸ u)
    unfold Xi
    rw[Kj x U M u Mn Mon]
    omega
   rw[K8]
   exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  .obtain ⟨n,e⟩:=uiJ x K6 K5 h
   rw[add_comm] at n e
   have Un:U≠0:=K2.symm ▸ n
   have small:4*ord x U<=3:=by rw[K2,e];omega
   have xi:ord x Xi=4*ord x U:=by
    unfold Xi
    rw[Kj x U M Un Mn Mon,min_eq_left small]
   rw[K8,xi,K2,e]
   exact Or.inr (Or.inl ⟨by omega,by omega⟩)
 .by_cases hi:AF5<=ord x (a*R^4*Xi)
  .by_cases hj:AF5<=1+(ord x b-1)-2*(-ord x V)
   .exact Or.inl ⟨hi,hj⟩
   have low:ord x (b*V^2)<ord x c:=by rw[K7];omega
   have swap:c=b*V^2+a*R^4*Xi:=sum.trans (add_comm _ _)
   have tie:=K4 x _ _ _ (mul_ne_zero bn (pow_ne_zero 2 vn))
    (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn) swap low
   rw[K7] at tie
   omega
  .have low:ord x (a*R^4*Xi)<ord x c:=by omega
   have tie:=K4 x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 vn)) sum low
   rw[K7] at tie
   exact Or.inr (by omega)
