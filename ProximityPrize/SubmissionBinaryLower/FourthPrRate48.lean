import ProximityPrize.SubmissionBinaryLower.ColdPay73
import ProximityPrize.SubmissionBinaryLower.BlockInfPay51
import ProximityPrize.SubmissionBinaryLower.Line60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
open Wz.vP.AAA.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def O1 (y:K):=EuclideanDomain.gcd (p.r y) (u.ASr y)
theorem M5Z (hq:q=1\/q=2) {W:Finset K} (sub:W⊆u.V)
  (short:∀y∈W,(O1 u y).natDegree<(p.r u.z).natDegree):
  Set.InjOn u.ARB (↑W:Set K):=by
 intro a ha b hb eq
 by_contra ne
 have h:=(u.tags (sub ha) (sub hb)).mp eq
 rw[denom,denom,<-mul_assoc,<-mul_assoc] at h
 have e:=mul_right_cancel₀ v.tn h
 have d:p.r a∣u.ASr a:=(p.FpH hq ne).dvd_of_dvd_mul_right (by rw[e];exact dvd_mul_left _ _)
 have ad:p.r a∣O1 u a:=EuclideanDomain.dvd_gcd dvd_rfl d
 have g:O1 u a≠0:=ne_zero_of_dvd_ne_zero (u.good a (sub ha)).rn (EuclideanDomain.gcd_dvd_left _ _)
 exact (short a ha).not_ge ((u.oY a (sub ha)).trans_le (natDegree_le_of_dvd ad g))
theorem GTw {y:K} (hy:y∈u.V):∃n e:K[X],IsCoprime n e/\
  p.r y=O1 u y*e/\u.ASr y=O1 u y*n:=by
 obtain ⟨e,he⟩:=show O1 u y∣p.r y from EuclideanDomain.gcd_dvd_left _ _
 obtain ⟨n,hn⟩:=show O1 u y∣u.ASr y from EuclideanDomain.gcd_dvd_right _ _
 refine ⟨n,e,?_,he,hn⟩
 have gn:O1 u y≠0:=left_ne_zero_of_mul (show O1 u y*e≠0 by rw[<-he];exact (u.good y hy).rn)
 refine ⟨EuclideanDomain.gcdB (p.r y) (u.ASr y),EuclideanDomain.gcdA (p.r y) (u.ASr y),?_⟩
 apply mul_left_cancel₀ gn
 rw[mul_one]
 have z:=EuclideanDomain.gcd_eq_gcd_ab (p.r y) (u.ASr y)
 change O1 u y=_ at z
 linear_combination-EuclideanDomain.gcdA (p.r y) (u.ASr y)*he -
  EuclideanDomain.gcdB (p.r y) (u.ASr y)*hn-z
theorem image {y:K} (hy:y∈u.V):
  u.ASr y=u.denom u.z*(x.d y (u.good y hy).mem).D.P-v.u u.z y:=by
 rw[<-x.msg,sub_eq_add_neg,CharTwo.neg_eq]
 rfl
theorem Cit {B:K->K[X]} {y:K} (hy:u.Asm B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.APd) (dr:(p.r y).derivative=0):
  Shift (x.d y hy.good.mem).D (x.d u.z u.hz.mem).D (p.r y) v.t
   (u.denom u.z) (v.u u.z y) (j.h u.z) (j.h y):=by
 have z:=hy.sa
 have a:=z
 rw[j.ea _ u.hz.mem] at z
 rw[x.a _ u.hz.mem] at a
 exact ⟨hy.good.rn,dr,v.tn,mul_ne_zero u.hz.rn v.tn,hy.st,hy.sr.mul_right hy.st,
  z.of_mul_right_left,clean,a,x.AHN _ _,u.IiP x hy.mem,u.LRd x hy.mem⟩
end
section
theorem fa {y:K} (hy:y∈u.V) (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  (f.a y*f.a u.z).derivative=0:=by
 have E:=u.flat y hy
 rw[vP.AAA.d,vP.AAA.xh,vP.AAA.xh,
  show j.h u.z*p.r u.z*(j.h y*p.r y)=j.h y*j.h u.z*(p.r y*p.r u.z) by ring,
  derivative_mul,derivative_mul (f:=p.r y),dr,dz] at E
 simp only[zero_mul,mul_zero,zero_add,add_zero] at E
 have h:=(mul_eq_zero.mp E).resolve_right (mul_ne_zero (u.good y hy).rn u.hz.rn)
 rw[j.ea _ (u.good y hy).mem,j.ea _ u.hz.mem,
  show j.h y*j.A*(j.h u.z*j.A)=j.h y*j.h u.z*j.A^2 by ring,
  derivative_mul,h,uc9]
 ring
def APy (ABI:Bool) (y:K):=5*ub7.Count.ufI ABI*(p.r u.z).natDegree -
    4*ub7.Count.ufI ABI*(O1 u y).natDegree
theorem compose (ABI:Bool) {B:K->K[X]} {y:K} (hy:u.Asm B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.APd)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (ub7.Frame (p.r y) (f.a u.z) μ (ZG g.F y))/\
  p.r y=b*e/\b∣P y-μ/\IsCoprime (p.r y) h/\
  ((ZG g.F y).coeff 1).eval (P y)=b^4*h/\
  APy u ABI y<=ub7.Count.ufI ABI*(p.r u.z).natDegree+4*ub7.Count.ufI ABI*e.natDegree:=by
 have s:=Cit u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.IlA
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.H82.mul_right ca.of_mul_right_right
 rw[<-j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.D0U x hy.mem
 rw[x.CRr p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=GTw u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨UZ,h,hc,he⟩:=s.Iih vm cp re ne ct
 rw[<-(x.d y hy.good.mem).AV0]
 rw[(x.d y hy.good.mem).message] at UZ he
 refine ⟨μ,O1 u y,e,h,fr,re,UZ,hc,?_,?_⟩
 .rw[<-Mt.f1]
  exact he
 .have eq:=congrArg Polynomial.natDegree re
  have hn:O1 u y*e≠0:=by rw[<-re];exact hy.good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw[APy,u.oY _ hy.mem]
  cases ABI<;>norm_num[ub7.Count.ufI]<;>omega
end
section
theorem DEq (hq:q=1\/q=2):p.AE9.natDegree<=(p.r u.z).natDegree/\
  p.AIo.natDegree<=(p.r u.z).natDegree:=by
 obtain ⟨y,hy,ne⟩:=Finset.exists_mem_ne (s:=u.V) (by have:=u.size;omega) u.z
 have n:(y^q-u.z^q)≠0:=by
  intro z
  have e:=uoh hq ne
  rw[ABF,ABF,sub_eq_add_neg,CharTwo.neg_eq,
   <-add_pow_char _ _ 2] at e
  have z':C (y^q)+C (u.z^q)=(0:K[X]):=by
   rw[<-map_add,<-CharTwo.neg_eq (u.z^q),<-sub_eq_add_neg,z,map_zero]
  rw[z',zero_pow (by decide:2≠0)] at e
  exact e.ne_zero rfl
 have c:=natDegree_sub_le (p.r y) (p.r u.z)
 rw[<-u.oY _ hy,max_self] at c
 have dif:p.r y-p.r u.z=C (y^q-u.z^q)*p.AIo:=by
  rw[map_sub]
  unfold vP.AAA.r vP.x
  ring
 rw[dif,natDegree_C_mul n] at c
 refine ⟨?_,c⟩
 have e:p.AE9=p.r u.z-C (u.z^q)*p.AIo:=by
  unfold vP.AAA.r vP.x
  ring
 rw[e]
 exact (natDegree_sub_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact c)))
def path (hq:q=1\/q=2) (hd:0<(p.r u.z).natDegree) (m:p.AE9.derivative=0)
  (n:p.AIo.derivative=0) {U:Finset K} (sub:U⊆u.V):ub7.Graph K q (p.r u.z).natDegree:=
 ⟨p.AE9,p.AIo,U,hq,hd,(DEq u hq).1,(DEq u hq).2,m,n,
  fun z hz=>(u.oY z (sub hz)).symm,
  fun z _=>p.WU.add_mul_right_left (C (z^q)),fun _ _ _ _ h=>p.FpH hq h⟩
end
section
theorem EsJ {r b t:K[X]} (c:IsCoprime r t) (h:b∣t):IsCoprime r b:=by
 obtain ⟨L,hL⟩:=h
 rw[hL] at c
 exact c.of_mul_right_left
include x in
theorem kM (ABI:Bool) (hq:q=1\/q=2) (hd:0<(p.r u.z).natDegree) (m:p.AE9.derivative=0)
  (n:p.AIo.derivative=0) {U:Finset K} {B:K->K[X]} (ok:∀y∈U,u.Asm B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.APd):
  ∃G:ub7.Graph K q (p.r u.z).natDegree,G.S=U/\
   ∃A:K[X],A≠0/\A.natDegree<=375730/\
   G.CxI A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI ABI) (APy u ABI):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[vP.AAA.r,vP.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,b,e,h,fr,re,UZ,hc,he,gn⟩:=compose u x ABI (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,b,e,h,fr,?_,?_,re,UZ,hc,he,gn⟩
 .exact EsJ (ok y hy).st (normalize_associated v.t).dvd
 .intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣LY:=by
   unfold LY
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (EsJ (ok y hy).sn h).symm
end
section
theorem LIe {a b:K[X]} (cp:IsCoprime a b) (h:(a*b).derivative=0):
  a.derivative=0:=by
 rw[derivative_mul] at h
 have dv:a∣a.derivative:=cp.dvd_of_dvd_mul_right ⟨-b.derivative,by linear_combination h⟩
 by_contra n
 have lo:=natDegree_le_of_dvd dv n
 have ne:a≠0:=by intro z;rw[z,map_zero] at n;contradiction
 exact (not_lt_of_ge lo) (natDegree_derivative_lt (by
  by_contra! p
  have hm:a.natDegree=0:=by omega
  exact n (by rw[eq_C_of_natDegree_eq_zero hm,derivative_C])))
theorem HTH (h:(p.AE9*p.AIo).derivative=0):
  p.AE9.derivative=0/\p.AIo.derivative=0:=
 ⟨LIe p.WU h,LIe p.WU.symm (by rw[mul_comm];exact h)⟩
theorem OfG {R:Mt} {n e t:K[X]} (cn:IsCoprime n e)
  (an:IsCoprime e (R.gj 2)) (tn:IsCoprime e t)
  (c:AV2 R n (e*t)=0) {ξ:L₀} (rt:ALf ξ e=0):ALf ξ e.derivative=0:=by
 have nz:=((A19 _ _).mp cn ξ).resolve_right (not_not.mpr rt)
 have az:=((A19 _ _).mp an ξ).resolve_left (not_not.mpr rt)
 have tz:=((A19 _ _).mp tn ξ).resolve_left (not_not.mpr rt)
 have h:=congrArg (ALf ξ) c
 rw[AV2,derivative_mul] at h
 simp only[ATn,map_mul,map_add,map_pow,rt,zero_mul,zero_pow (by decide:2≠0),
  zero_pow (by decide:4≠0),mul_zero,add_zero,zero_add,map_zero] at h
 by_contra ne
 exact mul_ne_zero (mul_ne_zero nz (mul_ne_zero ne tz)) (mul_ne_zero az (pow_ne_zero _ nz)) h
include x in
theorem Iet {B:K->K[X]} {y:K} (hy:u.Asm B g y)
  (WU:IsCoprime (p.r y) (p.AE9*p.AIo).derivative):
  (O1 u y).natDegree=(p.r u.z).natDegree:=by
 obtain ⟨n,e,cp,re,ne⟩:=GTw u hy.mem
 have ct:=u.D0U x hy.mem
 have hn:O1 u y*e≠0:=by rw[<-re];exact hy.good.rn
 have gn:=left_ne_zero_of_mul hn
 have ea:=hy.sa
 have et:=hy.st
 rw[x.a _ u.hz.mem,re] at ea
 rw[re] at et
 rw[x.CRr p _ u.hz.mem,ne,denom,re,mul_assoc,Shift.LWX] at ct
 have val:=(mul_eq_zero.mp ct).resolve_left (pow_ne_zero _ gn)
 have cq:IsCoprime e 0:=by
  apply (A19 _ _).mpr
  intro ξ
  left
  intro ex
  have d:=OfG cp ea.of_mul_left_right et.of_mul_left_right val ex
  have z:=(A19 _ _).mp WU ξ
  have m:(p.AE9*p.AIo).derivative=(p.r y*p.AIo).derivative:=by
   rw[vP.AAA.r,add_mul,mul_assoc,<-sq,derivative_add,derivative_mul (f:=vP.x q y),
    vP.x,derivative_C,uc9]
   ring
  rw[m,re,derivative_mul,derivative_mul] at z
  simp[map_mul,map_add,ex,d] at z
 have ed:e.natDegree=0:=natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cq)
 rw[u.oY y hy.mem,re,natDegree_mul gn (right_ne_zero_of_mul hn),ed,add_zero]
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
open Wz.vP.AAA.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def uuA (U:Finset K):Prop:=
 ∃N H:K[X],N.natDegree<=1833000/\H.natDegree<=780000/\
 ∀y∈U,∀e:K[X],p.r y=O1 u y*e->
   IsCoprime (O1 u y) e/\ IsCoprime e H/\ e∣H*w.P y-N
theorem uuA.mono {U E:Finset K} {u:v.Equiv w} (h:uuA u U) (sub:E⊆U):uuA u E:=by
 obtain ⟨N,H,nd,hd,r⟩:=h
 exact ⟨N,H,nd,hd,fun y hy=>r y (sub hy)⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
set_option maxHeartbeats 1650000
theorem Jmm {F:Type} [Field F] {B:F[X][X]} {n:ℕ} (P Q e:F[X]) (dv:e∣Q):
 (Ideal.Quotient.mk (Ideal.span {e})) (Push.form B n P Q)=
 (Ideal.Quotient.mk (Ideal.span {e})) (B.coeff n*P^n):=by
 rw[Push.form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,map_add]
 have u:e∣∑ i∈Finset.range n,B.coeff i*P^i*Q^(n-i):=by
   apply Finset.dvd_sum
   intro k hk
   exact dvd_mul_of_dvd_right (dv.trans
     (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne')) _
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr u),zero_add]
theorem Sjh {F:Type} [Field F] [CharP F 2]
  {d:AEP (FractionRing F[X])} (na:Native (F:=F) d)
  (A a h:F[X][X]) (P R T c e:F[X]) (y:FractionRing F[X])
  (ad:a.natDegree=0) (bd:A.natDegree<=14) (hd:h.natDegree<=4)
  (rn:R≠0) (tn:T≠0) (WU:IsCoprime P e) (ct:IsCoprime R T)
  (re:R=c*e) (flat:R.derivative=0)
  (ye:algebraMap F[X] _ (e*T)*y=algebraMap F[X] _ P)
  (ej:eval₂RingHom (algebraMap F[X] _) y A=
    (eval₂RingHom (algebraMap F[X] _) y a)^2*(eval₂RingHom (algebraMap F[X] _) y h)^3*d.d2 y):
  e∣A.coeff 14*(c*P)+(a.coeff 0)^2*(h.coeff 4)^3*T*hasseDeriv 2 R:=by
  let ρ:=algebraMap F[X] (FractionRing F[X])
  let Q:=e*T
  have en:e≠0:=right_ne_zero_of_mul (re ▸ rn:c*e≠0)
  have nz:Q≠0:=mul_ne_zero en tn
  have t:IsCoprime e T:=ct.of_isCoprime_of_dvd_left ⟨c,re.trans (mul_comm _ _)⟩
  have yy:ρ Q*y=ρ P:=ye
  have rt:ρ (R*T^4)*y=ρ (c*P*T^3):=by
   rw[show R*T^4=c*T^3*Q by rw[re];unfold Q;ring,map_mul,mul_assoc,yy,<-map_mul];congr 1;ring
  have eq:=congrArg d.d2 rt
  rw[map_mul ρ R,map_pow ρ T,d.m2,d.m1,d.m2,na.ApW,hasseDeriv_one,flat,map_zero,
    (d.BSv _).1,(d.BSv _).2.1,na.map2,na.map2] at eq
  simp only [mul_zero,zero_mul,zero_add,add_zero] at eq
  have cl:c*T^3*Push.form A 14 P Q=
   Push.form a 0 P Q ^2*Push.form h 4 P Q ^3*(Q*hasseDeriv 2 (c*P*T^3) -hasseDeriv 2 R*T^4*P):=by
   apply IsFractionRing.injective F[X] (FractionRing F[X])
   change ρ _=ρ _
   have pp:ρ (R*T^4)=ρ (c*T^3*Q):=by rw[re];unfold Q;congr 1;ring
   simp only [map_mul,map_pow] at pp
   simp only [map_mul,map_pow,map_sub]
   rw[CWz _ _ bd nz ye,CWz _ _ ad.le nz ye,CWz _ _ hd nz ye,ej,<-eq,pp,<-yy]
   ring
  rw[CharTwo.sub_eq_add] at cl
  apply (t.pow_right (n:=3) |>.mul_right (WU.symm.pow_right (n:=13))).dvd_of_dvd_mul_left
  let π:=Ideal.Quotient.mk (Ideal.span {e})
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have zz:=congrArg π cl
  have qd:e∣Q:=dvd_mul_right _ _
  have q0:π Q=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr qd)
  simp only [map_mul,map_pow,map_add,q0,zero_mul,zero_add] at zz
  rw[show π (Push.form A 14 P Q)=_ from Jmm P Q e qd,
     show π (Push.form a 0 P Q)=_ from Jmm P Q e qd,
     show π (Push.form h 4 P Q)=_ from Jmm P Q e qd] at zz
  have p0:π (c*T^3*(A.coeff 14*P^14)+(a.coeff 0*P^0)^2*(h.coeff 4*P^4)^3*
    (hasseDeriv 2 R*T^4*P))=0:=by
    rw[<-CharTwo.sub_eq_add,map_sub,sub_eq_zero]
    simpa only [π,map_mul,map_pow] using zz
  change π _=0
  convert p0 using 2
  ring
open udl
def uwL (p:j.AAA):=p.AIo*hasseDeriv 2 p.AE9-p.AE9*hasseDeriv 2 p.AIo
def Hes (β L₀:K[X]):=β*p.r u.z*v.V+L₀*uwL p
def DoY (β:K[X]):=β*p.r u.z*p.AIo*v.t
theorem R9n {y:K} (hy:y∈u.V) (β L₀ n e:K[X])
 (re:p.r y=O1 u y*e) (ne:u.ASr y=O1 u y*n)
 (ct:IsCoprime (p.r y) v.t) (cc:IsCoprime (p.r y) (p.r u.z))
 (cb:β=0\/IsCoprime (p.r y) β) (cl:IsCoprime (p.r y) L₀)
 (cw:IsCoprime (p.r y) (uwL p))
 (oI:e∣β*(O1 u y*n)+L₀*hasseDeriv 2 (p.r y)):
 IsCoprime (O1 u y) e/\ IsCoprime e (u.DoY β)/\
 e∣u.DoY β*w.P y-u.Hes β L₀:=by
 have er:e∣p.r y:=⟨_,re.trans (mul_comm _ _)⟩
 have we:uwL p=p.AIo*hasseDeriv 2 (p.r y)-p.r y*hasseDeriv 2 p.AIo:=by
   have lin:hasseDeriv 2 (p.r y)=hasseDeriv 2 p.AE9+vP.x q y*hasseDeriv 2 p.AIo:=by
    unfold AAA.r vP.x
    rw[C_mul',map_add,map_smul,C_mul']
   rw[lin];unfold uwL AAA.r;ring
 have co:IsCoprime (p.r y) p.AIo:=p.WU.add_mul_right_left _
 have br:e∣p.AIo*β*(O1 u y*n)+L₀*uwL p:=by
  rw[we]
  convert dvd_sub (dvd_mul_of_dvd_right oI p.AIo)
    (dvd_mul_of_dvd_left er (L₀*hasseDeriv 2 p.AIo)) using 1
  ring
 have eh:IsCoprime e (u.DoY β):=by
  rcases cb with rfl|cb
  .simp only[mul_zero,zero_mul,zero_add] at br
   have cp:=(cl.mul_right cw).of_isCoprime_of_dvd_left er
   exact isCoprime_one_left.of_isCoprime_of_dvd_left (cp.isUnit_of_dvd' (dvd_refl e) br).dvd
  exact (((cb.mul_right cc).mul_right co).mul_right ct).of_isCoprime_of_dvd_left er
 refine ⟨?_,eh,?_⟩
 .have cp:=(cl.mul_right cw).of_isCoprime_of_dvd_left er
  obtain ⟨a,b,eq⟩:=cp
  obtain ⟨c,ec⟩:=br
  exact ⟨-(b*p.AIo*β*n),a+b*c,by linear_combination eq-b*ec⟩
 .rw[<-ne] at br
  have eq:p.AIo*u.ASr y=p.r u.z*p.AIo*v.t*w.P y+(p.r u.z-p.r y)*v.V:=by
   unfold ASr Reduced.u AAA.r
   rw[show p.AE9+vP.x q u.z*p.AIo-(p.AE9+vP.x q y*p.AIo)=
     (vP.x q u.z+vP.x q y)*p.AIo by rw[<-CharTwo.sub_eq_add (vP.x q u.z) (vP.x q y)];ring]
   ring
  rw[CharTwo.sub_eq_add]
  unfold DoY Hes
  convert dvd_add br (dvd_mul_of_dvd_left er (β*v.V)) using 1
  linear_combination -β*eq
include N in
theorem R9l {y:K} (hy:y∈u.V)
 (A a h:Nd K) (ad:a.natDegree=0) (bd:A.natDegree<=14) (hd:h.natDegree<=4)
 (flat:(p.r y).derivative=0)
 (ct:IsCoprime (p.r y) v.t) (cc:IsCoprime (p.r y) (p.r u.z))
 (cb:A.coeff 14=0\/IsCoprime (p.r y) (A.coeff 14)) (ca:IsCoprime (p.r y) (a.coeff 0))
 (ch:IsCoprime (p.r y) (h.coeff 4))
 (cw:IsCoprime (p.r y) (uwL p))
 (ej:E(u.ARB y) A=(E(u.ARB y) a)^2*(E(u.ARB y) h)^3*d.d2 (u.ARB y))
 (e:K[X]) (re:p.r y=O1 u y*e):
 IsCoprime (O1 u y) e/\ IsCoprime e (u.DoY (A.coeff 14))/\
 e∣u.DoY (A.coeff 14)*w.P y-u.Hes (A.coeff 14) ((a.coeff 0)^2*(h.coeff 4)^3*v.t):=by
 obtain ⟨n,E,WU,ee,ne⟩:=GTw u hy
 have rn:=(u.good y hy).rn
 have gn:O1 u y≠0:=left_ne_zero_of_mul (show O1 u y*e≠0 by rw[<-re];exact rn)
 obtain rfl:=mul_left_cancel₀ gn (ee.symm.trans re)
 have ye:φ (E*v.t)*u.ARB y=φ n:=by
  apply mul_left_cancel₀ ((_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr gn)
  rw[<-mul_assoc,<-map_mul,<-map_mul,<-ne,<-mul_assoc,<-ee]
  exact (u.ID7 hy).symm
 exact u.R9n hy _ _ _ _ ee ne ct cc cb ((ca.pow_right.mul_right ch.pow_right).mul_right ct)
   cw (Sjh N A a h n (p.r y) v.t (O1 u y) E _ ad bd hd rn v.tn WU ct ee flat ye ej)
set_option maxHeartbeats 1200000
theorem SmS (hq:q=1\/q=2) (β a h:K[X])
 (bd:β.natDegree<=752000) (ad:2*a.natDegree+3*h.natDegree<=1800000)
 (hd:h.natDegree<=373600) (td:v.t.natDegree<=5071) (rd:(p.r u.z).natDegree<=10664)
 (ix:uez.AKg v u.z<=4949):
 (u.Hes β (a^2*h^3*v.t)).natDegree<=1833000/\
 (u.DoY β).natDegree<=780000/\(uwL p).natDegree<=21326:=by
 obtain ⟨d0,d1⟩:=DEq u hq
 have AQi:=Polynomial.natDegree_hasseDeriv_le p.AE9 2
 have AzK:=Polynomial.natDegree_hasseDeriv_le p.AIo 2
 have wd:(uwL p).natDegree<=21326:=by
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have vd:v.V.natDegree<=1069400:=by unfold uez.AKg wY at ix;omega
 have br:=(natDegree_mul_le (p:=β) (q:=p.r u.z))
 have h₀:=natDegree_mul_le (p:=β*p.r u.z) (q:=p.AIo)
 have ACX:=natDegree_mul_le (p:=a^2) (q:=h^3)
 rw[natDegree_pow,natDegree_pow] at ACX
 have AM1:=natDegree_mul_le (p:=a^2*h^3) (q:=v.t)
 exact ⟨(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))),
  natDegree_mul_le.trans (by omega),wd⟩
include N in
theorem SVk (hq:q=1\/q=2) {U:Finset K} {V:Finset RatK} (sub:U⊆u.V)
 (inj:Set.InjOn u.ARB ↑U) (sv:V⊆U.image u.ARB)
 (A a:Nd K) (ad:a.natDegree=0) (bd:A.natDegree<=14)
 (Abh:BmL d D.f1 D.f0 A a 1300 V)
 (sd:(a.coeff 0).natDegree<=1000000) (sb:(A.coeff 14).natDegree<=752000) (s76:2*(a.coeff 0).natDegree+3*cost D<=1800000)
 (td:v.t.natDegree<=5071) (rd:(p.r u.z).natDegree<=10664)
 (ix:uez.AKg v u.z<=4949) (tc:cost D<=373600) (ct:AYY D)
 (m:p.AE9.derivative=0) (n:p.AIo.derivative=0)
 (cw:uwL p≠0):
 ∃W⊆U,V.card<=W.card+4000000/\uuA u W:=by
 obtain ⟨T,ts,nt,tracked⟩:=Abh.clean
 obtain ⟨Ws,ys,cy,ys'⟩:=ABT inj (ts.trans sv)
 have n₀:a.coeff 0≠0:=by
  simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr Abh.oI.gn)
 let B:=if A.coeff 14=0 then (1:K[X]) else A.coeff 14
 have an:B≠0:=by unfold B;split_ifs with h;exact one_ne_zero;exact h
 have bn:B.natDegree<=1600000:=by unfold B;split_ifs;simp;exact sb.trans (by decide)
 obtain ⟨nd,dd,wd⟩:=u.SmS hq (A.coeff 14) (a.coeff 0) (D.gj 2) sb (by have:=(Aiy D).1;omega) ((Aiy D).1.trans tc) td rd ix
 obtain ⟨Y₀₁,BDH,l₁,c₁⟩:=p.clean hq Ws _ an
 obtain ⟨Y₀₂,BRP,l₂,c₂⟩:=p.clean hq Y₀₁ _ n₀
 obtain ⟨Y₀₃,E1r,l₃,AtV⟩:=p.clean hq Y₀₂ _ D.ucc
 obtain ⟨Y₀₄,s₄,l₄,BgG⟩:=p.clean hq Y₀₃ _ v.tn
 obtain ⟨Y₀₅,s₅,l₅,c₅⟩:=p.clean hq Y₀₄ _ u.hz.rn
 obtain ⟨W,sw,lw,cc⟩:=p.clean hq Y₀₅ _ cw
 refine ⟨W,sw.trans (s₅.trans (s₄.trans (E1r.trans (BRP.trans (BDH.trans ys))))),?_,_,_,nd,dd,?_⟩
 .have:=(Aiy D).1
  omega
 intro y hy
 have AN6:=sw hy
 have ANq:=s₅ AN6
 have AGk:=s₄ ANq
 have jO:=E1r AGk
 have jS:=BRP jO
 have y₀:=BDH jS
 have flat:(p.r y).derivative=0:=by
  rw[vP.AAA.r,vP.x,derivative_add,derivative_mul,m,n,derivative_C];ring
 have hc:=ct.hc
 change (D.f1.map μ).natDegree=4 at hc
 rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hc
 have eq:D.f1.coeff 4=D.gj 2:=D.ukh 2
 have cb:A.coeff 14=0\/IsCoprime (p.r y) (A.coeff 14):=by
  by_cases k:A.coeff 14=0
  .exact Or.inl k
  exact Or.inr (by simpa only [B,if_neg k] using c₁ y jS)
 rw[<-eq]
 exact u.R9l N (sub (ys y₀)) A a D.f1 ad bd hc.le flat
   (BgG _ ANq) (c₅ _ AN6) cb (c₂ _ jO) (eq.symm ▸ AtV _ AGk) (cc _ hy)
   (tracked _ (ys' y y₀)).2
theorem SjV (hq:q=1\/q=2) {y z:K} (hy:y∈u.V) (hz:z∈u.V) (neq:y≠z)
 (tag:u.ARB y=u.ARB z) (e:K[X]) (re:p.r y=O1 u y*e):IsUnit e:=by
 have eq:=(u.tags hy hz).mp tag
 unfold denom at eq
 rw[<-mul_assoc,<-mul_assoc] at eq
 have dv:p.r y∣u.ASr y:=(p.FpH hq neq).dvd_of_dvd_mul_right
   (by rw[mul_right_cancel₀ v.tn eq];exact dvd_mul_left _ _)
 have dm:p.r y∣O1 u y:=EuclideanDomain.dvd_gcd (dvd_refl _) dv
 have en:e≠0:=right_ne_zero_of_mul (show O1 u y*e≠0 by rw[<-re];exact (u.good y hy).rn)
 have gn:O1 u y≠0:=left_ne_zero_of_mul (show O1 u y*e≠0 by rw[<-re];exact (u.good y hy).rn)
 rw[re] at dm
 exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left gn).mp (by rwa[mul_one]))
theorem SBx (hq:q=1\/q=2) {W U:Finset K} (sub:W⊆u.V) (su:U⊆W)
 (pk:uuA u U):
     ∃V⊆W,W.card+(U.image u.ARB).card<=V.card+(W.image u.ARB).card/\ uuA u V:=by
 classical
 let V:=W.filter fun y=>y∈U \/∃z∈W,y≠z/\ u.ARB y=u.ARB z
 have sv:V⊆W:=Finset.filter_subset _ _
 have tidy (y:K) (hy:y∈W\V) (z:K) (hz:z∈W) (nt:u.ARB y=u.ARB z):y=z:=by
   by_contra no
   have a:=Finset.mem_sdiff.mp hy
   exact a.2 (Finset.mem_filter.mpr ⟨a.1,Or.inr ⟨z,hz,no,nt⟩⟩)
 have inj:Set.InjOn u.ARB ↑(W\V):=fun y hy z hz=>tidy y hy z (Finset.mem_sdiff.mp hz).1
 have image:(W\V).image u.ARB⊆(W.image u.ARB)\(U.image u.ARB):=by
  intro z hz
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
  have a:=Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ a.1,?_⟩
  intro h
  obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp h
  obtain rfl:=tidy y hy b (su hb) eq.symm
  exact a.2 (Finset.mem_filter.mpr ⟨a.1,Or.inl hb⟩)
 refine ⟨V,sv,?_,?_⟩
 .have sz:=Finset.card_le_card image
  rw[Finset.card_image_of_injOn inj] at sz
  have DAU:=Finset.card_sdiff_add_card_eq_card sv
  have CZ0:=Finset.card_sdiff_add_card_eq_card (Finset.image_mono u.ARB su)
  omega
 obtain ⟨N,H,nd,hd,r⟩:=pk
 refine ⟨N,H,nd,hd,?_⟩
 intro y hy e re
 obtain ⟨h,s⟩:=Finset.mem_filter.mp hy
 rcases s with good|⟨z,hz,ne,eq⟩
 .exact r _ good e re
 have unit:=u.SjV hq (sub h) (sub hz) ne eq e re
 have aux (k:K[X]):IsCoprime e k:=isCoprime_one_left.of_isCoprime_of_dvd_left unit.dvd
 exact ⟨(aux _).symm,aux _,unit.dvd⟩
private theorem K2 (A:K[X]) {i:ℕ} (hi:0< i) (h:A∣hasseDeriv i A):
 hasseDeriv i A=0:=by
 by_cases d:A.natDegree=0
 .exact hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)
 by_contra e
 have l:=natDegree_le_of_dvd h e
 have u:=Polynomial.natDegree_hasseDeriv_le A i
 omega
private theorem K7 {A B:K[X]} (cp:IsCoprime A B) (k:ℕ) (hk:0<k)
 (eq:A*hasseDeriv k B-B*hasseDeriv k A=0):
 hasseDeriv k A=0/\ hasseDeriv k B=0:=by
 have e:=sub_eq_zero.mp eq
 exact ⟨K2 A hk (cp.dvd_of_dvd_mul_left (by rw[<-e];exact dvd_mul_right _ _)),
    K2 B hk (cp.symm.dvd_of_dvd_mul_left (by rw[e];exact dvd_mul_right _ _))⟩
private theorem K8 {A:K[X]} (h:hasseDeriv 1 A=0) (s:hasseDeriv 2 A=0):
 ∃w:K[X],A=w^4:=by
 rw[hasseDeriv_one] at h
 obtain ⟨v,hv⟩:=(uiP _).mp h
 rw[hv,ulk] at s
 obtain ⟨w,hw⟩:=(uiP _).mp (eq_zero_of_pow_eq_zero s)
 exact ⟨w,by rw[hv,hw,<-pow_mul]⟩
theorem SfE (fl:(p.AE9*p.AIo).derivative=0) (wz:uwL p=0):∀y:K,∃w:K[X],p.r y=w^4:=by
 obtain ⟨APg,AHl⟩:=udl.HTH fl
 obtain ⟨ACX,h₀⟩:=K7 p.WU.symm 2 (by decide) wz
 intro y
 apply K8
 .rw[hasseDeriv_one,vP.AAA.r,vP.x,derivative_add,derivative_mul,derivative_C,APg,AHl]
  ring
 unfold AAA.r vP.x
 rw[C_mul',map_add,map_smul,h₀,ACX,smul_zero,add_zero]
end
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
open ucl
open ucu (sK)
open ucg
open udj (regular three)
open ubx (Tg)
section
open ueX.udl (yY)
open Wz.vP.AAA.Reduced
open Wz.vP.AAA.Reduced.Equiv
open ucD.uc3 (YX)
theorem FnV {z:K} (d:yK g z (P z) (Az z)):
  sK d.D=ueX.udl.yY g:=by
 let B:=Finset.univ.filter fun i:I=>g.k i=2
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (fun i=>i∈regular g)
 have gs:B.filter (fun i=>i∈regular g)=regular g:=by
  ext i
  simp[B,udj.regular]
 have no:B.filter (fun i=>i∉regular g)=Finset.univ.filter (fun i=>g.k i=2/\i∉regular g):=by
  unfold B
  rw[Finset.filter_filter]
 rw[gs,no] at eq
 rw[<-ucu.uss d]
 unfold ucu.VF ueX.udl.yY
 change B.card-_=_
 omega
theorem FWj {z:K} (d:yK g z (P z) (Az z)) (t:K[X]):
  YX d.D t=(ON g (normalize t)).card:=by
 unfold YX ON
 rw[d.orders]
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 apply and_congr_right
 intro _
 change t.IsRoot _↔(normalize t).IsRoot _
 rw[Polynomial.dvd_iff_isRoot.symm,Polynomial.dvd_iff_isRoot.symm,dvd_normalize_iff]
def mass (g:Model Kc Kl q) (Az:K->Finset I) (y:K):=
 ((Az y).filter fun i=>g.k i=0).card
theorem LRx {y:K} (d:yK g y (P y) (Az y)):d.D.a0=mass g Az y:=by
 unfold Mt.a0 mass
 rw[d.ARs,d.orders]
theorem DaG {y:K} (Az:K->Finset I):mass g Az y<=count g.k 0:=by
 exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
end
section
open ueX.udl (Idq DGT effective BCd ufJ A48)
open Wz.vP.AAA.Reduced
open Wz.vP.AAA.Reduced.Equiv
open ucD.uc3 (YX)
open uht (EG0)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
theorem Jkw:
  (p.AE9*p.AIo).derivative.natDegree<=375730:=by
 by_cases a:p.AE9=0
 .simp[a]
 by_cases b:p.AIo=0
 .simp[b]
 have aa:=j.b0d
 have bb:=j.b1d
 rw[p.e0,natDegree_mul p.gn (pow_ne_zero _ a),natDegree_pow] at aa
 rw[p.e1,natDegree_mul p.gn (pow_ne_zero _ b),natDegree_pow] at bb
 have h:=natDegree_derivative_le (p.AE9*p.AIo)
 have t:=natDegree_mul_le (p:=p.AE9) (q:=p.AIo)
 omega
def utR (Ci2:ℤ) (u:v.Equiv w) (x:Pin f w g P Az) (AtL:K[X]) (ix:ℕ) (y:K):=
 uc3.udI.AOj.uij (x.d u.z u.hz.mem).D (p.r u.z) v.t AtL ix
  (2401+mass g Az y+YX (x.d u.z u.hz.mem).D v.t) (O1 u y).natDegree Ci2
def AZl (u:v.Equiv w) (x:Pin f w g P Az) (AtL:K[X]) (ix:ℕ) (y:K):=
 uc3.udI.AOj.uij (x.d u.z u.hz.mem).D (p.r u.z) v.t AtL ix
  (2401+mass g Az y+YX (x.d u.z u.hz.mem).D v.t) (O1 u y).natDegree 515
end
section
set_option maxHeartbeats 2000000
theorem SYg (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ANY g) (wh:g.WF<=5618604)
  {AtL:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {ABI:Bool} {AK2:ℕ->ℕ->Prop} (led:Flj (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree AtL.natDegree ix (p.r u.z) AtL eligible ABI AK2)
  (safe:EXP (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix ABI)
  {W:Finset K} (sub:W⊆S) (sz:100000000000<=W.card)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (p0:ueX.udl.Data g (ON g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(ON g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (AD1:β=0->p0.AD1=true)
  (ready:ub7.ulB.A8R g.F W (g.WF-1048574) ix β)
  (pass:DUR (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 ABI d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=56216000 \/
   2200*((x.d u.z u.hz.mem).D.Mg-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+234200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=1/\36<=d/\d<=10664/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=375730/\
     a.CxI A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI ABI) tax)):
  AFe Kc Kl q W P Az (4580000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have Kw:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.US _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a Kw
 have ex:=FnV (P:=P) (Az:=Az) a
 have js:=FWj (P:=P) (Az:=Az) a v.t
 have small:=safe.GUQ
 have high:B<=127000000:=by have:=led.vK;omega
 have Bme:=safe.Bme
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold DUR at pass
 rw[n0,n1,n3,ex,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at Bme
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):yK g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.Exc73.Azh g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.Uu) Kw
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β ABI bl
  (ueX.udl.Exc73.u1k g _ _ _ _ p0 ed dd bl AD1) ⟨by have:=led.vK;omega,small.2⟩ ⟨by omega,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 .rw[natDegree_normalize]
  exact pass
 .intro y hy
  rw[<-(pick y hy).message]
  exact (pick y hy).D.Azg
 .intro y hy
  have h:=(pick y hy).D.A1m
  rw[<-Mt.F,(pick y hy).AV0,(pick y hy).message] at h
  exact h
 .intro y hy
  rw[<-(pick y hy).ARs]
  exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a
 .intro y hy i
  have h:=(pick y hy).BR9 i
  rw[(pick y hy).ARs,(pick y hy).message,(pick y hy).Atw] at h
  exact h
 .intro y hy i hi
  rw[<-(pick y hy).ARs]
  exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 .simpa only [mul_zero,zero_add,mass] using low
 .exact fun y hy i hk UZ=>EG0 (pick y hy) i hk UZ
 .intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  .have:=BIm y hy
   omega
  exact ueX.udl.B3F g win.lower Kw _ _ (by unfold DGT;omega) _ (by
   rw[<-(pick y hy).ARs]
   exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a)
   (fun i hi=>by
    rw[<-(pick y hy).ARs]
    exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 .rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g Kw
  have te:(three g).card=count g.k 3:=rfl
  change count g.k 0+count g.k 1+count g.k 3+(regular g).card+(ueX.udl.Exc73.uhu g).card=2097152 at eq
  unfold ueX.udl.Exc73.effective ueX.udl.Exc73.BCd ueX.udl.Exc73.ufJ ueX.udl.Exc73.A48
  rw[natDegree_normalize,te]
  omega
theorem SYe (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ANY g) (wh:g.WF<=5618604)
  {AtL:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {ABI:Bool} {AK2:ℕ->ℕ->Prop} (led:Flj (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree AtL.natDegree ix (p.r u.z) AtL eligible ABI AK2)
  (safe:EXP (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix ABI)
  {W:Finset K} (sub:W⊆S) (sz:100000000000<=W.card)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (p0:ueX.udl.Data g (ON g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(ON g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (AD1:β=0->p0.AD1=true)
  (ready:ub7.ulB.A8R g.F W (g.WF-1048574) ix β)
  (pass:ukC (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 ABI d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=56216000 \/
   2200*((x.d u.z u.hz.mem).D.Mg-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+234200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=1/\36<=d/\d<=10664/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=375730/\
     a.CxI A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI ABI) tax)):
  AFe Kc Kl q W P Az (4580000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have Kw:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.US _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a Kw
 have ex:=FnV (P:=P) (Az:=Az) a
 have js:=FWj (P:=P) (Az:=Az) a v.t
 have small:=safe.Au9 B o _ β pass cost
 have high:B<=127000000:=by have:=led.vK;omega
 have Bme:=safe.Bme
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold ukC at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at Bme
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):yK g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.Azh g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.Uu) Kw
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β ABI bl
  (ueX.udl.u1k g _ _ _ _ p0 ed dd bl AD1) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 .rw[natDegree_normalize]
  exact pass
 .intro y hy
  rw[<-(pick y hy).message]
  exact (pick y hy).D.Azg
 .intro y hy
  have h:=(pick y hy).D.A1m
  rw[<-Mt.F,(pick y hy).AV0,(pick y hy).message] at h
  exact h
 .intro y hy
  rw[<-(pick y hy).ARs]
  exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a
 .intro y hy i
  have h:=(pick y hy).BR9 i
  rw[(pick y hy).ARs,(pick y hy).message,(pick y hy).Atw] at h
  exact h
 .intro y hy i hi
  rw[<-(pick y hy).ARs]
  exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 .simpa only [mul_zero,zero_add,mass] using low
 .exact fun y hy i hk UZ=>EG0 (pick y hy) i hk UZ
 .intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  .have:=BIm y hy
   omega
  exact ueX.udl.B3F g win.lower Kw _ _ (by unfold DGT;omega) _ (by
   rw[<-(pick y hy).ARs]
   exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a)
   (fun i hi=>by
    rw[<-(pick y hy).ARs]
    exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 .rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g Kw
  have te:(three g).card=count g.k 3:=rfl
  unfold effective BCd ufJ A48
  rw[natDegree_normalize,te]
  omega
theorem SYf (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ANY g) (wh:g.WF<=5618604)
  {AtL:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {ABI:Bool} {AK2:ℕ->ℕ->Prop} (led:Flj (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree AtL.natDegree ix (p.r u.z) AtL eligible ABI AK2)
  (safe:EXP (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix ABI)
  {W:Finset K} (sub:W⊆S) (sz:7000000000<=W.card)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (p0:ueX.udl.Data g (ON g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(ON g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (AD1:β=0->p0.AD1=true)
  (ready:ub7.ulB.A8R g.F W (g.WF-1048574) ix β)
  (pass:ukC (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 ABI d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=56216000 \/
   2200*((x.d u.z u.hz.mem).D.Mg-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+234200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=4/\36<=d/\d<=10664/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=375730/\
     a.G1P A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI ABI) tax)):
  AFe Kc Kl q W P Az (4580000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have Kw:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.US _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a Kw
 have ex:=FnV (P:=P) (Az:=Az) a
 have js:=FWj (P:=P) (Az:=Az) a v.t
 have small:=safe.Au9 B o _ β pass cost
 have high:B<=127000000:=by have:=led.vK;omega
 have Bme:=safe.Bme
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold ukC at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at Bme
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):yK g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.IyL g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.Uu) Kw
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β ABI bl
  (ueX.udl.u1k g _ _ _ _ p0 ed dd bl AD1) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 .rw[natDegree_normalize]
  exact pass
 .intro y hy
  rw[<-(pick y hy).message]
  exact (pick y hy).D.Azg
 .intro y hy
  have h:=(pick y hy).D.A1m
  rw[<-Mt.F,(pick y hy).AV0,(pick y hy).message] at h
  exact h
 .intro y hy
  rw[<-(pick y hy).ARs]
  exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a
 .intro y hy i
  have h:=(pick y hy).BR9 i
  rw[(pick y hy).ARs,(pick y hy).message,(pick y hy).Atw] at h
  exact h
 .intro y hy i hi
  rw[<-(pick y hy).ARs]
  exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 .simpa only [mul_zero,zero_add,mass] using low
 .exact fun y hy i hk UZ=>EG0 (pick y hy) i hk UZ
 .intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  .have:=BIm y hy
   omega
  exact ueX.udl.B3F g win.lower Kw _ _ (by unfold DGT;omega) _ (by
   rw[<-(pick y hy).ARs]
   exact (show A48<=ubx.A by decide).trans (pick y hy).D.A5a)
   (fun i hi=>by
    rw[<-(pick y hy).ARs]
    exact (pick y hy).BO1 i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 .rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g Kw
  have te:(three g).card=count g.k 3:=rfl
  unfold effective BCd ufJ A48
  rw[natDegree_normalize,te]
  omega
end
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
section
theorem det_id (a b:K):
  u.ASr a*p.r b+u.ASr b*p.r a=p.r u.z*u.BTr a b:=by
 apply mul_right_cancel₀ v.tn
 calc
  _=u.ASr a*u.denom b+u.ASr b*u.denom a:=by rw[add_mul,mul_assoc,mul_assoc];rfl
  _=u.denom u.z*u.BTr a b:=u.HW2 a b
  _=_:=by unfold denom;ring
theorem O3G {a:K} (ha:a∈u.V):
  (u.ASr a).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree+AKg v u.z:=by
 have e:(v.u u.z a).natDegree<=v.V.natDegree:=by
  change ((C (u.z^q)+C (a^q))*v.V).natDegree<=_
  rw[<-map_add]
  exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add])
 unfold ASr AKg
 apply (natDegree_add_le _ _).trans
 refine max_le ?_ ?_
 .have:=w.pd _ (u.good a ha).mem
  apply natDegree_mul_le.trans
  have d:=natDegree_mul_le (p:=p.r u.z) (q:=v.t)
  norm_num[wY] at*
  omega
 .norm_num[wY] at*;omega
theorem LqA (x:Pin f w g P Az) (ch:A0K u g B):
  let D:=(x.d u.z u.hz.mem).D
  (D.gj 2).natDegree+4*AKg v u.z+5242874<=D.Mg/\
  (D.gj 1).natDegree+2*AKg v u.z+2+5242874<=2097152+D.Mg:=by
 dsimp only
 obtain ⟨a,b⟩:=ch.safe
 have t:=(x.d u.z u.hz.mem).D.ARc
 rw[<-x.a u.z u.hz.mem,<-x.b u.z u.hz.mem,(x.d u.z u.hz.mem).weight]
 rw[(x.d u.z u.hz.mem).weight] at t
 norm_num[wY] at*
 omega
theorem Dtd (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B):
  uh7 (x.d u.z u.hz.mem).D v.t:=by
 refine ⟨v.tn,?_,?_⟩
 .rw[<-x.m2 u.z u.hz.mem,<-x.m1 u.z u.hz.mem,<-x.a u.z u.hz.mem,<-x.b u.z u.hz.mem,<-x.c u.z u.hz.mem]
  exact u.IEB x hq ch.rt
 .rw[(x.d u.z u.hz.mem).orders]
  exact fun i hi=>u.JsC x hq i hi ch.rt
theorem Haf (hq:q=1\/q=2) (ch:A0K u g B) {a b:K} (ne:a≠b):
  IsCoprime v.t (u.ASr a*p.r b+u.ASr b*p.r a):=by
 rw[u.det_id,BTr,denom,denom,<-mul_assoc,<-mul_assoc,<-add_mul]
 have gu:IsUnit (O1 (q:=q) a b):=(D2K (Ed3 hq ne)).mpr (Hrr _ _)
 have ug:IsCoprime v.t (v.u a b):=((isCoprime_zero_left.mpr gu).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right v.WU
 exact ch.rt.symm.mul_right (ug.mul_add_right_right _)
set_option maxHeartbeats 480000 in
theorem HXO (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (all:∀y∈W,u.Asm B g y) (sz:6<=W.card) (inj:Set.InjOn u.ARB W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  {XC:ℕ} (K6:∀y∈W,2401+(u.DJk x y).card<=XC):
  ugW (x.d u.z u.hz.mem).D W u.ASr p.r (p.r u.z) v.t U (AKg v u.z) XC:=by
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 refine ⟨u.hz.rn,v.tn,un,ur,ch.rt,ch.rn,(u.Dtd x hq ch).clear,
  u.OjK x (all l hl).mem (all l hl).rx ⟨_,hu⟩ ur,?_,?_,?_,?_,?_⟩
 .intro y hy
  have d:=all y hy
  exact ⟨d.good.rn,(u.oY y d.mem).symm,d.sn,by rw[<-x.a u.z u.hz.mem];exact d.sa,d.st,d.sr⟩
 .exact fun y hy=>u.O3G (all y hy).mem
 .intro y hy
  refine ⟨?_,u.DER x ch (all y hy).mem (all y hy).rg hu hc⟩
  rw[<-x.CRr p u.z u.hz.mem]
  exact u.D0U x (all y hy).mem
 .intro y hy
  have hs:=u.many x y (all y hy).mem
  have hm:=K6 y hy
  unfold denom at hs
  omega
 .intro y hy z hz ne
  rw[u.det_id]
  have n:u.ARB y≠u.ARB z:=fun eq=>ne (inj hy hz eq)
  exact ⟨mul_ne_zero u.hz.rn (u.LdF (all y hy).mem (all z hz).mem n),dvd_mul_right _ _⟩
end
section
open uc3 uc3.udI uc3.udI.AOj N47 ug2
open ugW (A19 ALf BPA)
local notation "L" => AlgebraicClosure K
variable {A R:K->K[X]} {a b c i l:K} {n:ℕ} {o:L}
def umI (A R:K->K[X]) (a i:K):Prop:=
 a∈u.V/\∃d:K[X],u.ASr a=d*A i/\p.r a=d*R i
theorem IAb (a b:K):u.BTr a b=
 w.P b*u.denom a-w.P a*u.denom b+C (b^q-a^q)*v.V:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq,map_sub,sub_eq_add_neg,CharTwo.neg_eq,add_comm (w.P b*_)]
 unfold BTr Reduced.u vP.x
 rw[add_comm (C (b^q))]
theorem M6c (a b c:K):
 u.denom a*uhC (fun y=>y^q) w.P a b c=
 C (b^q-a^q)*u.BTr a c-C (c^q-a^q)*u.BTr a b:=by
 rw[u.IAb,u.IAb]
 unfold uhC denom
 simp only[map_sub,AAA.r,vP.x]
 ring
theorem Jqq (hq:q=1\/q=2) {a b:K} (ne:a≠b):a^q≠b^q:=by
 intro e
 exact Ed3 hq ne (by change C (a^q)+C (b^q)=0;rw[e,CharTwo.add_self_eq_zero])
theorem RtG (hq:q=1\/q=2) (ha:a∈u.V) (hb:b∈u.V) (ne:a≠b)
 (KG:AKg v u.z≠0):
 (u.BTr a b).natDegree=1048575+(p.r u.z).natDegree+v.t.natDegree+AKg v u.z:=by
 have d (s:K) (hs:s∈u.V):(u.denom s).natDegree=(p.r u.z).natDegree+v.t.natDegree:=by
  rw[denom,natDegree_mul (u.good _ hs).rn v.tn,u.oY s hs]
 have da:=w.pd _ (u.good a ha).mem
 have db:=w.pd _ (u.good b hb).mem
 have e:(w.P b*u.denom a-w.P a*u.denom b).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  .rw[d a ha];omega
  .rw[d b hb];omega
 rw[u.IAb]
 have nc:=sub_ne_zero.mpr (Jqq hq ne.symm)
 have lv:1048575+(p.r u.z).natDegree+v.t.natDegree<v.V.natDegree:=by
  unfold AKg wY at KG
  omega
 rw[natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul nc]
 .unfold AKg wY;omega
 rw[natDegree_C_mul nc]
 exact e.trans_lt lv
theorem Mws {d e:K[X]} (pa:u.ASr a=d*A i) (sa:p.r a=d*R i)
 (pb:u.ASr b=e*A l) (sb:p.r b=e*R l):
 p.r u.z*u.BTr a b=d*e*dif A R i l:=by
 rw[<-u.det_id,pa,sa,pb,sb,dif]
 ring
theorem Rtg (hq:q=1\/q=2) (ea:u.umI A R a i) (eb:u.umI A R b l)
 (ne:a≠b) (nn:0<n)
 (ok:i≠l→n<=width R v.t (AKg v u.z) i l-(dif A R i l).natDegree):
 u.BTr a b≠0->(u.BTr a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 intro nz
 obtain ⟨ha,d,pa,sa⟩:=ea
 obtain ⟨hb,e,pb,sb⟩:=eb
 have mul:=u.Mws pa sa pb sb
 have nd:(d*e)*dif A R i l≠0:=mul ▸ mul_ne_zero u.hz.rn nz
 have dn:=left_ne_zero_of_mul nd
 have df:=right_ne_zero_of_mul nd
 have il:i≠l:=by
  rintro rfl
  exact df (by rw[dif,CharTwo.add_self_eq_zero])
 have o:=ok il
 have dd:=congrArg natDegree mul
 rw[natDegree_mul u.hz.rn nz,natDegree_mul dn df,
    natDegree_mul (left_ne_zero_of_mul dn) (right_ne_zero_of_mul dn)] at dd
 have eh (y:K) (hy:y∈u.V) (m s:K[X]) (h:p.r y=m*s):
   m.natDegree+s.natDegree=(p.r u.z).natDegree:=by
  have h0:m*s≠0:=h ▸ (u.good _ hy).rn
  rw[<-natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),<-h,u.oY _ hy]
 have K9:=eh a ha d _ sa
 have sb':=eh b hb e _ sb
 unfold width at o
 by_cases KG:AKg v u.z=0
 .omega
 have:=u.RtG hq ha hb ne KG
 omega
end
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
private theorem K3 {D:K[X]} (h:IsCoprime D LY) (i:I):
  D.eval (BinaryIRSProfile.domain i)≠0:=by
 intro e
 obtain ⟨a,b,c⟩:=h
 have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
 simp only[eval_add,eval_mul,e,ujw,mul_zero,add_zero,eval_one,zero_ne_one] at t
private theorem K4 (D:Mt) (A:Finset I) (n:1476660≤A.card):4*1476660≤(∑i∈A,ugI.uma D i)+4*D.n0+2*D.n1:=by
  have jJ (i:I) (_:i∈A):4≤ugI.uma D i+4*(if D.k i=0 then 1 else 0)+2*(if D.k i=1 then 1 else 0):=by
   unfold ugI.uma
   split_ifs<;>omega
  have mass:=Finset.sum_le_sum jJ
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at mass
  have h0:(A.filter fun i=>D.k i=0).card≤D.n0:=by
   unfold Mt.n0
   apply Finset.card_le_card
   exact Finset.filter_subset_filter _ (Finset.subset_univ A)
  have h1:(A.filter fun i=>D.k i=1).card≤D.n1:=by
   unfold Mt.n1
   apply Finset.card_le_card
   exact Finset.filter_subset_filter _ (Finset.subset_univ A)
  rw [mul_comm A.card] at mass
  omega
private theorem Ab3 {a s t u w r n m v c:ℕ}
 (RA:4*1476660+c<=a+318675+v)
 (direct:4*1476660<=a+4*n+2*m)
 (KX:a<=s) (span:s+t=u+w) (MO:w<=4*r):
 4*1476660+c<=u+4*r+min (318675+v) (c+4*n+2*m):=by omega
theorem Mvn (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (all:∀y∈W,u.Asm B g y) (sz:6<=W.card) (y:K) (hy:y∈W):
  1476660<=((uff (x.d u.z u.hz.mem).D (u.ASr y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   udl.mass g Az y+YX (x.d u.z u.hz.mem).D v.t/\
  (udD.VJ g.WF g.k (Az y)<82995 ->
   let D:=(x.d u.z u.hz.mem).D
   4*1476660+cost D<=(∑i∈uff D (u.ASr y) (u.denom y) v.t,ugI.uma D i)+
     4*(udl.mass g Az y+YX D v.t)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1))):=by
 let d:=x.d y (all y hy).good.mem
 let A:=Finset.univ.filter fun i=>g.k i=0
 let H:=(Az y).filter fun i:I=>g.k i=0
 let T:=Finset.univ.filter fun i:I=>g.k i=1/\v.t.eval (BinaryIRSProfile.domain i)=0
 have n:1476660<=d.D.Az.card:=by have:=d.D.A5a;unfold ubx.A at this;omega
 have h:d.D.Az⊆(uff (x.d u.z u.hz.mem).D (u.ASr y) (u.denom y) v.t\A)∪(H∪T):=by
  intro i hi
  have sub:W⊆u.V:=fun z h=>(all z h).mem
  by_cases zero:g.k i=0
  .exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨d.ARs ▸ hi,zero⟩))
  by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
  .have low:¬2<=g.k i:=fun hi=>u.JsC x hq i hi ch.rt t
   exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩))
  have yn (z:K) (h:z∈W):(u.denom z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (K3 (all z h).sn i) t
  have zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (K3 ch.rn i) t
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩,by simp[A,zero]⟩)
  have a:=u.Hgx x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y
  unfold D1B at a
  rw[ASr,x.msg y (all y hy).good.mem,eval_add,eval_mul,d.D.BSG i hi,
   d.Atw,(x.d u.z u.hz.mem).Atw]
  change (u.denom u.z).eval _*(_+_)+_=_
  linear_combination a+(u.denom u.z).eval (BinaryIRSProfile.domain i)*
   (Kc i+y^q*Kl i)*CharTwo.two_eq_zero (R:=K) -
   (u.denom y).eval (BinaryIRSProfile.domain i)*(Kc i+u.z^q*Kl i)*CharTwo.two_eq_zero (R:=K)
 constructor
 .unfold YX
  rw[(x.d u.z u.hz.mem).orders,Nat.add_assoc]
  exact n.trans ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left (Finset.card_union_le H T) _)))
 intro O1 D
 let F:=uff D (u.ASr y) (u.denom y) v.t
 have inc:d.D.Az⊆F∪(H∪T):=by
  intro i hi
  rcases Finset.mem_union.mp (h hi) with p|p
  .exact Finset.mem_union_left _ (Finset.mem_sdiff.mp p).1
  .exact Finset.mem_union_right _ p
 have gl:udD.VJ D.Mg D.k d.D.Az<82995:=by
  unfold D
  rw[(x.d u.z u.hz.mem).weight,(x.d u.z u.hz.mem).orders,d.ARs]
  exact O1
 have RA:=ugI.M1A D d.D.Az n (x.US u.z u.hz.mem) gl
 have direct:=K4 D d.D.Az n
 have KX:(∑i∈d.D.Az,ugI.uma D i)<=∑i∈F∪(H∪T),ugI.uma D i:=
   Finset.sum_le_sum_of_subset inc
 have span:=Finset.sum_union_inter (s₁:=F) (s₂:=H∪T) (f:=ugI.uma D)
 have MO:(∑i∈H∪T,ugI.uma D i)<=4*(H.card+T.card):=by
  apply le_trans (b:=∑_i∈H∪T,(4:ℕ))
  .apply Finset.sum_le_sum
   intro i _hi
   have mem:g.k i=0∨g.k i=1:=by
    rcases Finset.mem_union.mp _hi with h|h
    ·exact .inl (Finset.mem_filter.mp h).2
    exact .inr (Finset.mem_filter.mp h).2.1
   unfold ugI.uma
   rw[show D.k i=g.k i by unfold D;rw[(x.d u.z u.hz.mem).orders]]
   split_ifs<;>omega
  rw[Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
 have tx:YX D v.t=T.card:=by unfold YX D;rw[(x.d u.z u.hz.mem).orders]
 rw[tx]
 change 4*1476660+cost D<=(∑i∈F,ugI.uma D i)+4*(H.card+T.card)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1))
 exact Ab3 RA direct KX span MO
theorem uxw (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (all:∀y∈W,u.Asm B g y) (sz:6<=W.card) (y:K) (hy:y∈W):
  1476660<=((uff (x.d u.z u.hz.mem).D (u.ASr y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   udl.mass g Az y+YX (x.d u.z u.hz.mem).D v.t:=
 (u.Mvn x hq ch all sz y hy).1
theorem Myy (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (pa:udK.ueG S 84 f.a)
  (all:∀y∈W,u.Asm B g y) (sz:6<=W.card) (inj:Set.InjOn u.ARB W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (vK:v.t.natDegree+AKg v u.z<=10000)
  (diag:let D:=(x.d u.z u.hz.mem).D
   uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+AKg v u.z)+2*(2401+D.n0+YX D v.t)))
  (AQr:let D:=(x.d u.z u.hz.mem).D
   ∀ l c:ℕ,l<=D.n0 ->109760<=D.n0+D.n1+D.n3 ->
   udI.AOj.uij D (p.r u.z) v.t U (AKg v u.z)
    (2401+l+YX D v.t) c (uwJ D.n0 D.n1 D.n3))
  (Ci2:ℤ) (small:Ci2<=515)
  (mid:let D:=(x.d u.z u.hz.mem).D
       42000<D.n0+D.n1+D.n3 ->Ci2<=504)
  (AAO:∀y∈W,udl.utR Ci2 u x U (AKg v u.z) y):
  (let D:=(x.d u.z u.hz.mem).D
   W.card<=Av6 (D.n0+D.n1+D.n3)):=by
 let d:=x.d u.z u.hz.mem
 have MO:=ulf d.D (u.Dtd x hq ch).tn
 have ls (y:K) (hy:y∈W):
   (u.DJk x y).card<=udl.mass g Az y+YX d.D v.t:=by
  have:=u.LHY x hq ch all sz y hy
  rw[udl.LRx (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at this
  exact this
 have lm (y:K):udl.mass g Az y<=d.D.n0:=by
  have cp:=x.US u.z u.hz.mem
  have Kw:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact cp i
  exact (udl.DaG (g:=g) (y:=y) Az).trans (ucg.ueQ d Kw).1.ge
 have data:=u.HXO x hq ch all sz inj hu ur hc (XC:=2401+d.D.n0+YX d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have pair:∀i∈W,∀l∈W,i≠l->IsCoprime v.t (u.ASr i*p.r l+u.ASr l*p.r i):=
  fun _ _ _ _ ne=>u.Haf hq ch ne
 obtain ⟨ha,hb⟩:=u.LqA x ch
 obtain ⟨σ,_⟩:=x.kM u.z u.hz.mem
 have K5:=u.Dbs x hq ch.rt
 refine le_trans (SkM (by omega) (x.AHN u.z u.hz.mem) (x.US u.z u.hz.mem) (x.Ay6 u.z u.hz.mem)
  data (u.Dtd x hq ch) (fun n=>uhr.JsB σ n K5 (u.Dtd x hq ch)
   (x.AHN u.z u.hz.mem) (u.uw8 x hq ch.rt pa (u.Dtd x hq ch))) pair (by lia) diag ha hb (uwJ d.D.n0 d.D.n1 d.D.n3) (Av6 (d.D.n0+d.D.n1+d.D.n3)-890000)
  rfl rfl (Finset.univ.filter fun i=>g.k i=0)
  (by unfold Mt.n0;rw[(x.d u.z u.hz.mem).orders])
  (fun i hi=>by rw[(x.d u.z u.hz.mem).orders];exact (Finset.mem_filter.mp hi).2) ?_) (by unfold Av6;split_ifs<;>decide)
 intro y hy
 refine ⟨2401+udl.mass g Az y+YX d.D v.t,?_,by omega,by have:=lm y;lia,?_⟩
 .by_cases A5B:109760<=d.D.n0+d.D.n1+d.D.n3
  .exact AQr _ _ (lm y) A5B
  .have outer:¬109800<=d.D.n0+d.D.n1+d.D.n3:=by omega
   have h:=AAO y hy
   unfold uwJ
   rw[if_neg outer,if_neg A5B]
   unfold udl.utR udI.AOj.uij at h
   unfold udI.AOj.uij
   dsimp only at mid
   unfold d at*
   unfold udl.O1 at h; clear * - small mid h; split <;> omega
 have h:=u.uxw x hq ch all sz y hy
 unfold denom at h
 have:=ls y hy
 lia
