import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
noncomputable section
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private lemma l7c(x:L){a b c P Q Z₀ d:EL}
 (l:a≠0)(k:Q≠0)(o:d≠0)(q:ord x a=3)(y:1<=ord x b)
 (r:c=0\/3<=ord x c)(n:ord x Q=7)(s:ord x d=8)
 (f:a*Z₀^2=b*P^2+c*Q^2)(j:P^2+d^2=Q*Z₀):
 P=0\/6<=ord x P:=by
 by_cases e:P=0
 ·exact .inl e
 right
 by_contra! z
 obtain⟨nz,od⟩:=uiJ x (pow_ne_zero 2 e) (pow_ne_zero 2 o)
  (by rw[tI x e,tI x o,s];norm_num;omega)
 rw[j] at nz od
 have g:=right_ne_zero_of_mul nz
 rw[sC x k g,tI x e,n] at od
 have t:b*P^2+c*Q^2≠0:=f ▸ mul_ne_zero l (pow_ne_zero 2 g)
 have p:=uhn x t (u:=1+2*ord x P) (v:=17)
  (by
   by_cases m:b=0
   ·left;rw[m,zero_mul]
   right;rw[sC x m (pow_ne_zero 2 e),tI x e];norm_num;omega)
  (by
   by_cases h:c=0
   ·left;rw[h,zero_mul]
   have w:=r.resolve_left h
   right;rw[sC x h (pow_ne_zero 2 k),tI x k,n];norm_num;omega)
 rw[<-f,sC x l (pow_ne_zero 2 g),tI x g,q] at p
 norm_num at p od
 omega
lemma mmL(data:A.OR B r)(b:aeF A r)
 (i:BinaryIRSProfile.Index)(wb:D.k i=2)(x:L)(g:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (N:ord x (ext (ji (D.gj 2)))=3)
 (U:1<=ord x (ext (ji (D.gj 1))))
 (O:ord x (ext (ji q))=7)
 (F:ord x (ext A.adO)=7):
 let M:=ext (ji jF)
 let V:=ext (Ec s+ji (C (D.y i)))
 let a:=ext (ji (D.gj 2))
 let Q:=ext (ji q)
 let m:=ext R
 let c:=ext (ji (C A.gamma))
 let j:=a*V+(M/Q)*(c*a*m)^2
 j=0\/2<=ord x j:=by
 intro M V a Q m c j
 let y:=C (D.y i)
 let P:=ext (ji (p+q*y))
 let Z₀:=ext (ji (r+q*y^2))
 let d:=D.f1.eval y
 let e:=M*(ext A.adO)
 have G (f:K[X])(fn:f≠0):ext (ji f)≠0:=by
  apply(_root_.map_ne_zero _).mpr
  exact fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa [ji] using h))
 have u:=G _ D.GV
 have qn:Q≠0:=G _ b.qn
 have z:M≠0:=G _ (fun h=>by have t:=Hv.UZ;rw[h,natDegree_zero] at t;omega)
 have S:ext A.adO≠0:=(_root_.map_ne_zero _).mpr data.root_ne
 have jn:e≠0:=mul_ne_zero z S
 have W:ord x e=8:=by
  rw[sC x z S,F,ulo x ⟨i,g⟩];decide
 have T:ext (ji d)=0\/3<=ord x (ext (ji d)):=by
  by_cases I:d=0
  ·left;rw[I,map_zero,map_zero]
  right
  have wa:2*D.k i-1<=d.rootMultiplicity (BinaryIRSProfile.domain i):=
   (le_rootMultiplicity_iff I).mpr (uqS i)
  rw[g,LD,<-eq_rootMultiplicity_map (algebraMap K L).injective]
  omega
 obtain⟨ps,rs⟩:=urZ p q r y b.p2 b.q2 b.r2
 have J:=uAWM (D.gj 2) (D.gj 1) d (p+q*y) q (r+q*y^2) ps b.q2 rs
 rw[add_assoc,CharTwo.add_eq_zero] at J
 have n:=congrArg (fun v:K[X]=>ext (ji v)) J
 simp only[map_add,map_mul,map_pow] at n
 have det:P^2+e^2=Q*Z₀:=by
  have w:=congrArg (fun v:E=>ext v) data.det
  simp only[PE,map_div₀,map_add,map_pow,map_mul] at w
  rw[div_eq_iff (pow_ne_zero 2 z)] at w
  unfold P e Z₀ Q M
  rw[mul_pow,mul_comm _ ((ext A.adO)^2),<-w]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  linear_combination (ext (ji p))^2*CharTwo.two_eq_zero (R:=EL)
 have H:=l7c x (P:=P) (Z₀:=Z₀) u qn jn N U T O W (by simpa only[P,Z₀,Q,map_add,map_mul,map_pow] using n) det
 have l:j=a*P/Q:=by
  unfold j V P
  rw[A.line]
  simp only[map_add,map_mul,map_div₀,map_pow]
  change a*(ext (ji p)/Q+c^2*M*a*m^2/Q+ext (ji y))+
   M/Q*(c*a*m)^2=a*(ext (ji p)+Q*ext (ji y))/Q
  field_simp[qn]
  linear_combination M*(c*a*m)^2*CharTwo.two_eq_zero (R:=EL)
 rw[l]
 by_cases o:P=0
 ·left;rw[o,mul_zero,zero_div]
 right
 rw[Xq x (mul_ne_zero u o) qn,sC x u o,N,O]
 have:=H.resolve_left o
 omega
