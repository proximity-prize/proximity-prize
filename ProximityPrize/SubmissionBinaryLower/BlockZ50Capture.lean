import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionBinaryLower.BlockZ50Interpolation
set_option Elab.async false
set_option linter.all false
section UnitGroupOfReceiverPoleCount6411
set_option autoImplicit false
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 900000
theorem Skv {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ ->L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (ADn:∀ x:L,D.eval x=0 ->U.eval x≠0\/V.eval x≠0)
  (a c:κ ->L[X]) (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z):
  ∃ E:Finset κ,E⊆S/\E.card<=D.natDegree/\
   ∀ z∈S,z∉E ->IsCoprime D (U+C (t z)*V)/\D∣a z:=by
 classical
 let roots:=D.roots.toFinset
 let KG:=roots.image (fun x=> -U.eval x/V.eval x)
 let E:=S.filter fun z=>t z∈KG
 have Doa:E.card<=KG.card:=Finset.card_le_card_of_injOn t
  (fun _ hz=>(Finset.mem_filter.mp hz).2) (Set.injOn_of_injective inj)
 refine ⟨E,Finset.filter_subset _ _,Doa.trans ((Finset.card_image_le).trans
   ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
 intro z hz good
 have WU:IsCoprime D (U+C (t z)*V):=by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
  intro x
  simp only[aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_cases root:D.eval x=0
  .right
   intro zero
   have van:U.eval x+t z*V.eval x=0:=by simpa using zero
   have vn:V.eval x≠0:=by
    intro v
    rw[v,mul_zero,add_zero] at van
    exact (ADn x root).elim (fun u=>u van) (fun n=>n v)
   have bt:t z= -U.eval x/V.eval x:=(eq_div_iff vn).mpr (by linear_combination van)
   apply good
   apply Finset.mem_filter.mpr ⟨hz,?_⟩
   apply Finset.mem_image.mpr
   exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots dn).mpr root),bt.symm⟩
  .exact Or.inl root
 refine ⟨WU,WU.dvd_of_dvd_mul_left ?_⟩
 exact ⟨c z,identity z hz⟩
private theorem Po {L:Type*} [Field L] [IsAlgClosed L]
  (D U V:L[X]) (dn:D≠0):∃ g d u v:L[X],g≠0/\d≠0/\D=g*d/\U=g*u/\V=g*v/\
   ∀ x:L,d.eval x=0 ->u.eval x≠0\/v.eval x≠0:=by
 classical
 obtain ⟨u',v',hu,hv,huv⟩:=extract_gcd U V
 let h:=gcd U V
 obtain ⟨d',h',hd,hh,hdh⟩:=extract_gcd D h
 let g:=gcd D h
 have gn:g≠0:=fun eq=>dn (by simpa [g,eq] using hd)
 have Q4:d'≠0:=fun eq=>dn (by simpa [eq] using hd)
 refine ⟨g,d',h'*u',h'*v',gn,Q4,hd,?_,?_,?_⟩
 .change U=g*(h'*u');rw[<-mul_assoc,<-hh];exact hu
 .change V=g*(h'*v');rw[<-mul_assoc,<-hh];exact hv
 intro x dx
 have LP:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
  ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
 have LR:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
  ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
 simp only[aeval_def,Algebra.algebraMap_self,eval₂_id] at LP LR
 let n:=LP.resolve_left (not_not_intro dx)
 rw[eval_mul,eval_mul]
 exact LR.imp (mul_ne_zero n) (mul_ne_zero n)
theorem Skw {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ ->L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (max:ℕ) (many:D.natDegree<S.card)
  (a c:κ ->L[X]) (an:∀ z∈S,a z≠0) (bound:∀ z∈S,(a z).natDegree<=max)
  (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z):
  ∃ (d u v:L[X]) (E:Finset κ),d≠0/\d.natDegree<=max/\E⊆S/\E.card<=d.natDegree/\
   (∀ z∈S,(u+C (t z)*v)*a z=d*c z)/\(∀ z∈S,z∉E ->IsCoprime d (u+C (t z)*v)/\d∣a z):=by
 classical
 obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩:=Po D U V dn
 have rep (z:κ) (hz:z∈S):(u+C (t z)*v)*a z=d*c z:=by
  have h:=identity z hz
  rw[dd,uu,vv] at h
  apply mul_left_cancel₀ gn
  linear_combination h
 obtain ⟨E,sub,card,good⟩:=Skv S t inj d u v dn' prim a c rep
 have le:d.natDegree<=D.natDegree:=natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ dn
 have alive:∃ z∈S,z∉E:=by
  by_contra! D6x
  have all:S⊆E:=fun _ hz=>D6x _ hz
  have AeP:=Finset.card_le_card all
  omega
 obtain ⟨z,hz,keep⟩:=alive
 exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (an z hz)).trans
  (bound z hz),sub,card,rep,good⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
variable {K:Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000
private lemma Mo (p:K[X]):(p^4).derivative=0:=by
 rw[derivative_pow]
 have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
 have h4:(4:K)=0:=by linear_combination 2*h2
 simp[h4]
private lemma K9 (a c b t N:K[X]) (μ:K) (h:C μ*b^4=(a^3*(N*c)).derivative):
  C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative:=by
 rw[show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,Mo,zero_mul,zero_add,<-h]
 ring
theorem Si4 (a b c u v w x y z N:K[X]) (l m n μ:K) (hn:μ≠0)
  (r0:C μ*x^4=(a^3*(N*u)).derivative)
  (r1:C μ*y^4=(b^3*(N*v)).derivative)
  (r2:C μ*z^4=(c^3*(N*w)).derivative)
  (sec:C (l^4)*u*b*c+C (m^4)*v*c*a+C (n^4)*w*a*b=0):
  C l*x*b*c+C m*y*c*a+C n*z*a*b=0:=by
 have f0:=K9 a u x (b*c) N μ r0
 have f1:=K9 b v y (c*a) N μ r1
 have f2:=K9 c w z (a*b) N μ r2
 have cs (s:K) (h:K[X]):(C s*h).derivative=C s*h.derivative:=by simp
 have df:=congrArg Polynomial.derivative (show
   C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
   C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
   C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
  linear_combination (a*b*c)^3*N*sec)
 simp only[derivative_add,cs,derivative_zero] at df
 rw[<-f0,<-f1,<-f2] at df
 simp only[map_pow] at df
 have frob (p q:K[X]):(p+q)^4=p^4+q^4:=by
  simpa using add_pow_char_pow p q 2 2
 have BUH:C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0:=by
  simp only[frob,mul_pow]
  linear_combination df
 exact (pow_eq_zero_iff (by decide:4≠0)).mp ((mul_eq_zero.mp BUH).resolve_left (C_ne_zero.mpr hn))
theorem Rqv {L:Type*} [Field L] (a b u d:L[X]) (an:a≠0)
  (q:a∣b^2) (WU:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^2∣a:=by
 obtain ⟨g,ag⟩:=div
 have gn:g≠0:=fun hg=>an (by simp[ag,hg])
 have dn:d≠0:=fun hd=>an (by simp[ag,hd])
 have bg:b=g*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(g*u):=by rw[ag];ring
 obtain ⟨k,hk⟩:=q
 have raw:d∣g*u^2:=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ gn
  calc
   g*(g*u^2)=(g*u)^2:=by ring
   _=b^2:=congrArg (fun p:L[X]=>p^2) bg.symm
   _=a*k:=hk
   _=g*(d*k):=by rw[ag];ring
 obtain ⟨l,hg⟩:=(WU.pow_right (n:=2)).dvd_of_dvd_mul_right raw
 exact ⟨l,by rw[ag,hg];ring⟩
theorem Sis (a c b N:K[X]) (μ:K) (hm:μ≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative):a∣b^2:=by
 classical
 have d2:a^2∣(a^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  refine ⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
  ring
 rw[<-h] at d2
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul]
 exact unit.dvd_mul_left.mp d2
theorem Rqu (a b u d c N:K[X]) (μ:K) (hm:μ≠0) (an:a≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative)
  (WU:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^3∣a:=by
 classical
 have sq:=Rqv a b u d an (Sis a c b N μ hm h) WU div rep
 obtain ⟨e,ae⟩:=sq
 have dn:d≠0:=fun hd=>an (by simp[ae,hd])
 have en:e≠0:=fun he=>an (by simp[ae,he])
 have be:b=d*e*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(d*e*u):=by rw[ae];ring
 have ds:(d^6).derivative=0:=by
  rw[derivative_pow]
  have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
  have h6:(6:K)=0:=by linear_combination 3*h2
  simp[h6]
 have MT:C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 dn)
  calc
   d^4*(C μ*(e*u)^4)=C μ*b^4:=by rw[be];ring
   _=(a^3*(N*c)).derivative:=h
   _=d^4*(d^2*(e^3*(N*c)).derivative):=by
    rw[ae,show (d^2*e)^3*(N*c)=d^6*(e^3*(N*c)) by ring,derivative_mul,ds,zero_mul,zero_add]
    ring
 have fac:e^2∣(e^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  exact ⟨C (3:K)*e.derivative*(N*c)+e*(N*c).derivative,by ring⟩
 obtain ⟨k,hk⟩:=fac
 have step:d^2∣C μ*(e^2*(u^2)^2):=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 en)
  calc
   e^2*(C μ*(e^2*(u^2)^2))=C μ*(e*u)^4:=by ring
   _=d^2*(e^3*(N*c)).derivative:=MT
   _=e^2*(d^2*k):=by rw[hk];ring
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 have Ik1:d^2∣(e*(u^2))^2:=by
  rw[mul_pow];exact unit.dvd_mul_left.mp step
 have du:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp Ik1
 obtain ⟨l,el⟩:=(WU.pow_right (n:=2)).dvd_of_dvd_mul_right du
 exact ⟨l,by rw[ae,el];ring⟩
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl ubY ucb ujV
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private theorem M9 (a b:K):(a+b)^4=a^4+b^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <-pow_mul,<-pow_mul]
private theorem L5 (l:K) (c a b:K[X]) (hc:c.natDegree<=4622976)
  (ha:a.natDegree<=428676) (hb:b.natDegree<=428676):(C l*c*a*b).natDegree<=5480328:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b)
 have u:=natDegree_mul_le (p:=C l*c) (q:=a)
 have v:=natDegree_C_mul_le l c
 omega
private theorem Nt (A B XP a b c:K[X]) (l m n:K)
  (MDR:A.natDegree<=4622976) (Hrf:B.natDegree<=4622976) (Hrg:XP.natDegree<=4622976)
  (Hri:a.natDegree<=428676) (Hrj:b.natDegree<=428676) (Ln:c.natDegree<=428676)
  (T:Finset I) (many:5480328<3*T.card)
  (AGx:∀ i∈T,∃ y₀ AQK ATB:K,
   (X-C (BinaryIRSProfile.domain i))^3∣A+a*C y₀/\
   (X-C (BinaryIRSProfile.domain i))^3∣B+b*C AQK/\
   (X-C (BinaryIRSProfile.domain i))^3∣XP+c*C ATB/\l*y₀+m*AQK+n*ATB=0):
  C l*A*b*c+C m*B*c*a+C n*XP*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*XP*a*b
 have deg:Q.natDegree<=5480328:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (L5 l A b c MDR Hrj Ln) (L5 m B c a Hrf Ln Hri)))
    (L5 n XP a b Hrg Hri Hrj))
 have van (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3∣Q:=by
  obtain ⟨u,v,w,du,dv,dw,zero⟩:=AGx i hi
  have z:=congrArg (fun k:K=>(C k:K[X])) zero
  simp only[map_add,map_mul,map_zero] at z
  have total:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have oY:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(XP+c*C w)*(C n*a*b)=Q:=by
   dsimp[Q]
   linear_combination a*b*c*z
  rwa [oY] at total
 by_contra KG
 change Q≠0 at KG
 have h:=utE T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q KG (fun _=>3) van
 have DZW:T.card*3<=Q.natDegree:=by simpa using h
 omega
private theorem L7 (D:Mt) (hi:D.Mg<=5671550):
  (D.gj 0).natDegree<=4622976/\(D.gj 2).natDegree<=428676:=by
 have c:=D.uh3 0
 have a:=D.uh3 2
 change (D.gj 0).natDegree<=D.Mg+1-1048575 at c
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at a
 omega
private theorem FlB {A:Type*} [DecidableEq A] (T:Finset A) (k:A->ℕ):
  (T.filter fun i=>2<=k i).card=(T.filter fun i=>k i=2).card+(T.filter fun i=>3<=k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=>k i=2)
  (t:=T.filter fun i=>3<=k i)]
 .apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 .apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
private theorem Kj {D:Mt} (mid:D.gj 1=0) (i:I) (hi:2<=D.k i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=u2U D mid i
 rw[add_comm,<-map_pow] at h
 exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans h
theorem SfN {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {AF7 AeX Am4:K} {lN P₁ P₂:K[X]} {AmG BXT A8U:Finset I}
  (APg:yK f AF7 lN AmG) (AHl:yK f AeX P₁ BXT) (AHT:yK f Am4 P₂ A8U)
  (low:A0F APg) (Axq:ujF.Geometry f)
  (clean:DO9 f AF7) (mid:APg.D.gj 1=0):
  C ((AeX^q)^4-(Am4^q)^4)*APg.D.gj 0*AHl.D.gj 2*AHT.D.gj 2+
  C ((Am4^q)^4-(AF7^q)^4)*AHl.D.gj 0*AHT.D.gj 2*APg.D.gj 2+
  C ((AF7^q)^4-(AeX^q)^4)*AHT.D.gj 0*APg.D.gj 2*AHl.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=>2<=APg.D.k i
 have card:T.card=APg.D.n2+APg.D.n3:=by
  unfold T Mt.n2 Mt.n3
  exact FlB Finset.univ APg.D.k
 have Sk:=(G3O APg ⟨low.BJ1,low.EqN,low.Ajd⟩ Axq).2
 have Sk:APg.D.Mg+1-5*1048575+2*(APg.D.n0+APg.D.n1)<531403:=by unfold wY at Sk;omega
 have part:=APg.D.BMA
 change APg.D.n0+APg.D.n1+APg.D.n2+APg.D.n3=2097152 at part
 have lo:=APg.D.ARc
 change 5242875<=APg.D.Mg+1 at lo
 have many:5480328<3*T.card:=by omega
 have hz:=APg.generic_middle_zero clean mid
 have m₁:AHl.D.gj 1=0:=by rw[AHl.middle_specialization,hz,Polynomial.map_zero]
 have m₂:AHT.D.gj 1=0:=by rw[AHT.middle_specialization,hz,Polynomial.map_zero]
 have dh:APg.D.Mg<=5671550:=by have:=low.EqN;omega
 have AVr:=L7 APg.D dh
 have Kw:f.WF<=5671550:=APg.weight ▸ dh
 have AZK:=L7 AHl.D (AHl.weight.trans_le Kw)
 have Ahd:=L7 AHT.D (AHT.weight.trans_le Kw)
 apply Nt _ _ _ _ _ _ _ _ _ AVr.1 AZK.1 Ahd.1 AVr.2 AZK.2 Ahd.2 T many
 intro i hi
 have h₀:2<=APg.D.k i:=(Finset.mem_filter.mp hi).2
 have ACX:2<=AHl.D.k i:=by rw[AHl.orders,<-APg.orders];exact h₀
 have AM1:2<=AHT.D.k i:=by rw[AHT.orders,<-APg.orders];exact h₀
 refine ⟨(APg.D.y i)^4,(AHl.D.y i)^4,(AHT.D.y i)^4,Kj mid i h₀,
  Kj m₁ i ACX,Kj m₂ i AM1,?_⟩
 rw[APg.Atw,AHl.Atw,AHT.Atw]
 simp only[M9,mul_pow]
 ring
end
section
open ucP udk uee ubY.Mt
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private theorem MP (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
 ring
theorem SfO (D:Mt) (mid:D.gj 1=0)
  (κ:K[X]) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 LY=κ*LY.derivative)
  (kill:op (D.gj 2) κ (LY*D.gj 0)=0):∃ B:K[X],
  C (LY.coeff 1)*B^4=((D.gj 2)^3*(LY*D.gj 0)).derivative/\
  (∀ i:I,1<=D.k i->B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i)/\
  4*B.natDegree<=3*(D.gj 2).natDegree+LY.natDegree+(D.gj 0).natDegree:=by
 obtain ⟨md,μn,_⟩:=ue4
 let a:=D.gj 2
 let c:=D.gj 0
 let Q:=a^3*(LY*c)
 have flat:L κ Q=0:=by change L κ (a^3*(LY*c))=0;rw[MP,show op a κ (LY*c)=0 from kill,mul_zero]
 obtain ⟨A,B,parts⟩:=Jqk Q LY κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
 have der:=congrArg Polynomial.derivative parts
 simp only[derivative_add,derivative_mul,ufG,md,zero_add,mul_zero,add_zero] at der
 refine ⟨B,der.symm,?_,?_⟩
 .intro i hi
  let x:=BinaryIRSProfile.domain i
  have dv:=u2U D mid i
  have vd:=(pow_dvd_pow (X-C x) (by omega:1<=2*D.k i-1)).trans dv
  rw[pow_one] at vd
  have zero:=dvd_iff_isRoot.mp vd
  have FmB:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have mz:LY.eval x=0:=ujw i
  have val:=congrArg (fun p:K[X]=>p.eval x) der
  simp only[Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
   mul_zero,add_zero,zero_add] at val
  apply (iterateFrobenius_inj K 2 2)
  change (B.eval x)^4=(a.eval x*D.y i)^4
  rw[mul_pow]
  apply mul_left_cancel₀ μn
  have cz:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination FmB-CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw[cz] at val
  linear_combination -val
 .have bd:=natDegree_derivative_le Q
  have qd:=natDegree_mul_le (p:=a^3) (q:=LY*c)
  have cd:=natDegree_mul_le (p:=LY) (q:=c)
  have eq:=congrArg natDegree der
  rw[natDegree_C_mul μn,natDegree_pow] at eq
  rw[natDegree_pow] at qd
  change 4*B.natDegree<=3*a.natDegree+LY.natDegree+c.natDegree
  change Q.natDegree<=3*a.natDegree+(LY*c).natDegree at qd
  omega
end
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open ucP udk uee
open ProximityPrize.SubmissionBinaryLower.uwa
private theorem MN {A:Type*} [DecidableEq A] (T:Finset A) (k:A->ℕ):
  (T.filter fun i=>2<=k i).card=(T.filter fun i=>k i=2).card+(T.filter fun i=>3<=k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=>k i=2)
  (t:=T.filter fun i=>3<=k i)]
 .apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 .apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
theorem Si3 {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z AF7:K} {p p₀:K[X]} {A AmG:Finset I} (APg:yK f AF7 p₀ AmG)
  (low:A0F APg) (Axq:ujF.Geometry f)
  (clean:DO9 f AF7) (mid:APg.D.gj 1=0) (d:yK f z p A):
  ∃ b:K[X],C (LY.coeff 1)*b^4=((d.D.gj 2)^3*(LY*d.D.gj 0)).derivative/\
   (∀ i:I,1<=d.D.k i→b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i)/\
   4*b.natDegree<=3*(d.D.gj 2).natDegree+LY.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw[d.middle_specialization,APg.generic_middle_zero clean mid,Polynomial.map_zero]
 have cc:((Finset.univ:Finset I).filter fun i=>2<=d.D.k i).card=APg.D.n2+APg.D.n3:=by
  rw[d.orders,<-APg.orders]
  unfold Mt.n2 Mt.n3
  exact MN _ _
 have Sk:=(G3O APg ⟨low.BJ1,low.EqN,low.Ajd⟩ Axq).2
 have Sk:APg.D.Mg+1-5*1048575+2*(APg.D.n0+APg.D.n1)<531403:=by unfold wY at Sk;omega
 have part:=APg.D.BMA
 change APg.D.n0+APg.D.n1+APg.D.n2+APg.D.n3=2097152 at part
 have wf:d.D.Mg=APg.D.Mg:=d.weight.trans APg.weight.symm
 have AVb:=d.D.ARc
 change 5242875<=d.D.Mg+1 at AVb
 have load:2*(d.D.Mg+1-5*wY)+2097152+(d.D.Mg+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<=d.D.k i).card:=by
  rw[cc];change 2*(d.D.Mg+1-5*1048575)+2097152+(d.D.Mg+1-1048575)<_;omega
 obtain ⟨k,mh,kill⟩:=SSp d.D m load
 obtain ⟨κ,kd,krel⟩:=u7l
 obtain ⟨md,μn,_⟩:=ue4
 have der:LY.derivative≠0:=by rw[md];exact C_ne_zero.mpr μn
 have eq:k=κ:=mul_right_cancel₀ der (mh.symm.trans krel)
 exact SfO d.D m k (by rw[eq];exact kd) mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T:Type*} [Field F] [Field T]
theorem RtN (ι:F→+*T) (A:F[X][X]) (g:T[X]) (s:Finset F)
  (short:∀ n:ℕ,(A.coeff n).natDegree<s.card)
  (good:∀ z∈s,g∣(A.map (evalRingHom z)).map ι) (t:F):
  g∣(A.map (evalRingHom t)).map ι:=by
 classical
 have interp (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
 have e:(A.map (evalRingHom t)).map ι=
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n
  have h:=congrArg (fun p:F[X]=>ι (p.eval t)) (interp n)
  simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
  simpa only [mul_comm] using h
 rw[e]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (good z hz) _
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl ubY ucb ujV
open ucK ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uADb
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)
end
section
open uck ucq ucF udR uf8
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.uADb
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
theorem SHS {F L:Type*} [Field F] [Field L]
  (ι:F→+*L) (A:F[X][X]) (g:L[X]) (s:Finset F)
  (short:∀ i:ℕ,(A.coeff i).natDegree<s.card)
  (good:∀ z∈s,g∣(A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X])∣A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X])
 let w (z:F):=(Lagrange.basis s id z).map ι
 have identity:A.map (Polynomial.mapRingHom ι)=∑ z∈s,C (w z)*B z:=by
  apply Polynomial.ext
  intro i
  have h:=congrArg (Polynomial.map ι)
   (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short i)))
  simp only[Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
   B,w,Polynomial.coe_evalRingHom]
  simpa only [mul_comm] using h
 rw[identity]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C:L→+*L[X])) (good z hz)) _
theorem SO5 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (a d r:R[X]) (x:R) (m:ℕ) (odd:m%2=1)
  (ar:a=(X-C x)^m*r) (rx:r.eval x≠0)
  (relation:d*a.derivative=d.derivative*a):d.eval x=0:=by
 have n:m=m-1+1:=by omega
 let t:R[X]:=X-C x
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have tz:t.eval x=0:=by simp[t]
 have tn:t≠0:=X_sub_C_ne_zero x
 have cast:(m:R[X])=1:=by rw[CharP.cast_eq_mod _ 2,odd,Nat.cast_one]
 change a=t^m*r at ar
 have fact:t^m=t^(m-1)*t:=by rw[<-pow_succ];congr 1
 have da:a.derivative=t^(m-1)*(r+t*r.derivative):=by
  rw[ar,derivative_mul,derivative_pow,dt,mul_one,map_natCast,cast,one_mul,fact]
  ring
 rw[da,ar,fact] at relation
 have short:d*(r+t*r.derivative)=d.derivative*(t*r):=by
  apply mul_left_cancel₀ (pow_ne_zero (m-1) tn)
  linear_combination relation
 have e:=congrArg (Polynomial.eval x) short
 simp only[eval_mul,eval_add,tz,zero_mul,add_zero,mul_zero] at e
 exact (mul_eq_zero.mp e).resolve_right rx
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open udD ucZ ubl ubY ucb ujV
open ucP ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L:Type*} [Field L] [CharP L 2]
private theorem L9 (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
theorem M3O (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1)
  (m:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  d.eval x=0/\4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have cn:c≠0:=fun hz=>cx (by simp[hz])
 have Nn:N≠0:=fun hz=>hx (by simp[hz])
 let Q:=a^3*(N*c)
 have Qn:Q≠0:=mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
 have od:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only[Q]
  rw[rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),L9 _ _ an,
   rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
 obtain ⟨neq,Hrn⟩:=(u4G x Q Qn).1 (by rw[od];omega)
 have bn:b≠0:=fun hz=>neq (by rw[<-m,hz,zero_pow (by decide),mul_zero])
 have un:u≠0:=by
  intro hz
  rw[hz,zero_mul] at rep
  exact mul_ne_zero dn bn rep.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m
 change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
   rootMultiplicity_C,zero_add,L9 _ _ bn,Hrn,od] at h
 have count:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
 constructor
 .by_contra none
  rw[rootMultiplicity_eq_zero none] at count
  omega
 .omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end UnitGroupOfReceiverPoleCount6411
section UnitGroupOfZeroMiddleHybridDebt6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open ueK (yY)
open ucg (count)
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def BhR {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):Fin 6:=
 if f.k i=0 then 0 else if f.k i=1 then (if yY f i then 2 else 1) else
  if f.k i=2 then (if yY f i then 4 else 3) else 5
noncomputable def Ibp {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (c:Fin 6):=
 Finset.univ.filter fun i=>BhR f i=c
noncomputable def CLp {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (c:Fin 6):=
 (Ibp f c).card
def DmY:Fin 6->ℕ:=![0,1,1,2,2,3]
def Bud (p:Yf):Fin 6->ℕ:=![0,p.r,p.u,p.b,p.v,0]
def DDw (p:Yf):Fin 6->ℕ:=
 ![p.base+4*p.Aap,p.base+2*p.Aap+p.r,p.base+2*p.Aap+p.u,
   p.base+p.b,p.base+p.v,p.base+p.b+p.Ov]
theorem F9R {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q) (i:I)
  (Kw:f.k i<=3):
  DmY (BhR f i)=f.k i/\Bud p (BhR f i)=ATl p f i/\
   DDw p (BhR f i)=ABd p f i:=by
 interval_cases v:f.k i<;>by_cases e:yY f i<;>
  norm_num[BhR,DmY,Bud,DDw,ABd,ATl,v,e,add_assoc]
private theorem MM {J M:Type} [Fintype J] [Semiring M] (Eqx:J->Fin 6) (g:Fin 6->M):
  (∑ i,g (Eqx i))=∑ c,((Finset.univ.filter fun i=>Eqx i=c).card:M)*g c:=by
 classical
 have h:=(Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ Eqx g).symm
 simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h
theorem HTw {M:Type} [Semiring M] {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (g:Fin 6->M):(∑ i,g (BhR f i))=∑ c,(CLp f c:M)*g c:=
 MM (BhR f) g
theorem IA1 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (Kw:∀ i,f.k i<=3):
  CLp f 0=count f.k 0/\
  CLp f 1=(uqb.FDr f).card/\
  CLp f 2=(uld.BW8 f).card/\
  CLp f 3=(udj.regular f).card/\
  CLp f 4=ucu.VF f/\
  CLp f 5=count f.k 3:=by
 classical
 let C7i:Finset I:=Finset.univ.filter (fun i=>f.k i=2/\yY f i)
 have Mr:C7i.card=ucu.VF f:=by
  let two:=Finset.univ.filter (fun i:I=>f.k i=2)
  have eq:=Finset.card_filter_add_card_filter_not (s:=two) (yY f)
  have a:two.filter (yY f)=C7i:=by simp only[two,C7i,Finset.filter_filter]
  have b:two.filter (fun i=>¬yY f i)=udj.regular f:=by
   simp only[two,udj.regular,Finset.filter_filter]
  rw[a,b] at eq
  unfold ucu.VF count
  change C7i.card=two.card-(udj.regular f).card
  omega
 have p (i:I) (c:Fin 6):
   BhR f i=c↔
    ![f.k i=0,f.k i=1/\¬yY f i,f.k i=1/\yY f i,
     f.k i=2/\¬yY f i,f.k i=2/\yY f i,f.k i=3] c:=by
  have h:=Kw i
  fin_cases c<;>interval_cases k:f.k i<;>by_cases ex:yY f i<;>
   simp[BhR,k,ex]
 have eq (c:Fin 6):
   Ibp f c=![Finset.univ.filter (fun i=>f.k i=0),
    uqb.FDr f,uld.BW8 f,udj.regular f,C7i,
    Finset.univ.filter (fun i=>f.k i=3)] c:=by
  fin_cases c<;>
   (simp only[Ibp,uqb.FDr,uld.BW8,
    udj.regular,C7i,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    apply Finset.filter_congr
    intro i _
    exact p i _)
 unfold CLp count
 simp only[eq]
 exact ⟨rfl,rfl,rfl,rfl,Mr,rfl⟩
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open ueS udC uda
open udH (udb)
open ueK (yY)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def C53 (p:Yf) (q H:ℕ) (c:Fin 6):ℤ:=
 let m:=DDw p c
 let a:=m-DmY c
 let T:ℤ:=q*p.AAq
 (Qc m p.s:ℤ)*(T+1)-q*Sv m p.s-
  ((Qc a (p.s-1):ℤ)*(T-H+1)-q*Sv a (p.s-1))
def CCh (p:Yf) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=1\/c=3 then
  Fintype.card (ubo.ARz
   (DDw p c-(if c=1 then p.s else 0)) p.s (Bud p c) p.J q (q*p.AAq+p.s*H))
 else 0
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl udD ucZ ubY ubY.Mt
open ucP ujV uea uby
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
private theorem LI (p q:K[X]) (x:L) (a:(p.map jK).eval x=0) (b:(q.map jK).eval x=0):
  ((EuclideanDomain.gcd p q).map jK).eval x=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 simp[a,b]
def u9X (D:Mt) (r:ℕ):Prop:=
 ∃ B:Finset L,
  B.card<=D.Mg-wY+1-FGi D/\
  (Px (D.gj 2)).natDegree<=r+D.n0+(uui D).card+
    ucu.sK D+D.n3+B.card/\
  ∀ x∈B,(∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\
   ((D.gj 2).map jK).eval x=0/\((D.gj 0).map jK).eval x=0
theorem STv (D:Mt) (mid:D.gj 1=0):
  ∃ E:Finset L,
   u9X D E.card/\
   ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1/\
     (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 let a:=(D.gj 2).map jK
 let c:=(D.gj 0).map jK
 let U:=a.roots.toFinset
 let O:=U.filter fun x=>a.rootMultiplicity x%2=1
 let node:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let dom:=(Finset.univ:Finset I).map node
 let AJK:=(O \ dom).filter fun x=>c.eval x≠0
 let Bad:=(O \ dom).filter fun x=>c.eval x=0
 let K8:=Finset.univ.filter fun i:I=>(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 let K6:=Finset.univ.filter fun i:I=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let K5:=Finset.univ.filter fun i:I=>D.k i=0
 let L6:=Finset.univ.filter fun i:I=>3<=D.k i
 have an:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc
 have RK:(Px (D.gj 2)).natDegree=O.card:=by
  have h:=unq jK (D.gj 2) D.ucc U (Finset.Subset.refl _)
  have e (x:L):a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0):=by split_ifs<;>omega
  change (Px (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
  rw[h]
  calc
   _=∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0:=Finset.sum_congr rfl (fun x _=>e x)
   _=_:=by rw[<-Finset.sum_filter];simp[O]
 have away (x:L) (hx:x∉dom) (i:I):jK (BinaryIRSProfile.domain i)≠x:=
  fun eq=>hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
 have MZ:Bad.card<=D.Mg-wY+1-FGi D:=by
  apply SCx
  .intro x hx;exact away _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  .intro x hx
   obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
   have hO:=Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
   have ax:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
   apply LI _ _ _ ax
   apply LI _ _ _ _ cx
   simp[mid]
 have Qv:K8.card<=D.n0+(uui D).card+ucu.sK D+D.n3:=by
  have GqD:K8⊆K5∪uui D∪K6∪L6:=by
   intro i hi
   have az:=(Finset.mem_filter.mp hi).2
   by_cases k0:D.k i=0
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
   by_cases k3:3<=D.k i
   .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
   have AQS:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0:=
    (F9u i (by omega) (by omega)).mpr ⟨az,by simp[mid]⟩
   by_cases k1:D.k i=1
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,AQS⟩)))
   exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,AQS⟩))
  have h₀:=Finset.card_le_card GqD
  have ACX:=Finset.card_union_le (K5∪uui D∪K6) L6
  have AM1:=Finset.card_union_le (K5∪uui D) K6
  have BNz:=Finset.card_union_le K5 (uui D)
  have AeD:D.n0=K5.card:=by unfold Mt.n0;congr 1
  have Af5:ucu.sK D=K6.card:=by unfold ucu.sK;congr 1
  have BgM:D.n3=L6.card:=by unfold Mt.n3;congr 1
  rw[AeD,Af5,BgM]
  omega
 have cov:O⊆AJK∪Bad∪K8.map node:=by
  intro x hx
  by_cases inside:x∈dom
  .obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp inside
   have odd:=(Finset.mem_filter.mp hx).2
   have root:(a.eval (node i))=0:=(rootMultiplicity_pos an).mp (by omega)
   change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
   rw[eval_map_apply] at root
   have az:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=(jK).injective (by simpa using root)
   exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩,rfl⟩)
  .have ff:=Finset.mem_sdiff.mpr ⟨hx,inside⟩
   by_cases cc:c.eval x=0
   .exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
 have n:=Finset.card_le_card cov
 have h:=Finset.card_union_le (AJK∪Bad) (K8.map node)
 rw[Finset.card_map] at h
 have h':=Finset.card_union_le AJK Bad
 refine ⟨AJK,⟨Bad,MZ,by omega,?_⟩,?_⟩
 .intro x hx
  obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
  obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp mm
  have odd:=(Finset.mem_filter.mp ho).2
  exact ⟨away x hd,(rootMultiplicity_pos an).mp (by omega),cx⟩
 intro x hx
 obtain ⟨hh,hc⟩:=Finset.mem_filter.mp hx
 obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp hh
 exact ⟨(Finset.mem_filter.mp ho).2,away x hd,hc⟩
end
section
open udD ucZ ubl ubY ucb ujV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open ucP udk uee
open ProximityPrize.SubmissionBinaryLower.uwa
private lemma Pn (q:ℕ) (hq:q=1\/q=2):Function.Injective (fun z:K=>z^q):=by
 rcases hq with rfl|rfl
 .intro z w h;simpa using h
 .exact frobenius_inj K 2
theorem SSz {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  (hq:q=1\/q=2) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,yK f z (P z) (Az z)) {AF7 AeX:K} (h₀:AF7∈S) (ACX:AeX∈S)
  (sep:AF7≠AeX) (low:A0F (native AF7 h₀))
  (Axq:ujF.Geometry f) (clean:DO9 f AF7)
  (mid:(native AF7 h₀).D.gj 1=0) (ZU:2*(f.WF-5242874)<S.card):
  ∃ (recv:↥S->K[X]) (d u v:L[X]) (E:Finset (↥S)),d≠0/\3*d.natDegree<=f.WF-5242874/\E.card<=d.natDegree/\
   (∀ (z:↥S) (i:I),1<=(native z.val z.property).D.k i ->
     (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i)/\
   (∀ z:↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
     d*(recv z).map jK)/\
   (∀ z:↥S,C (jK (LY.coeff 1))*((recv z).map jK)^4=
     ((((native z.val z.property).D.gj 2).map jK)^3*(LY.map jK*((native z.val z.property).D.gj 0).map jK)).derivative)/\
   (∀ z:↥S,z∉E->IsCoprime d (u+C (jK (z.val^q))*v))/\
   (∀ z:↥S,z∉E→d^3∣((native z.val z.property).D.gj 2).map jK):=by
 classical
 let Gzh (z:↥S):=Si3 (native AF7 h₀) low Axq clean mid (native z.val z.property)
 let recv (z:↥S):=(Gzh z).choose
 have recid (z:↥S):C (LY.coeff 1)*(recv z)^4=
   (((native z.val z.property).D.gj 2)^3*(LY*(native z.val z.property).D.gj 0)).derivative:=
  (Gzh z).choose_spec.1
 let t (z:K):=z^q
 let a (z:↥S):=(native z.val z.property).D.gj 2
 let c (z:↥S):=recv z
 let z0:↥S:=⟨AF7,h₀⟩
 let z1:↥S:=⟨AeX,ACX⟩
 let D:=C (t AeX-t AF7)*a z0*a z1
 let U:=C (t AeX)*c z0*a z1-C (t AF7)*c z1*a z0
 let V:=c z1*a z0-c z0*a z1
 let am (z:↥S):=(a z).map jK
 let cm (z:↥S):=(c z).map jK
 let tm (z:↥S):=jK (t z.val)
 have ti:Function.Injective t:=Pn q hq
 have Q9:Function.Injective tm:=by
  intro z w h
  exact Subtype.ext (ti ((jK).injective h))
 have neq:t AeX-t AF7≠0:=sub_ne_zero.mpr (fun h=>sep (ti h).symm)
 have anz (z:↥S):a z≠0:=(native z.val z.property).D.ucc
 have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):am z≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (anz z)
 have D1s (z:↥S):(a z).natDegree<=f.WF-5242874:=by
  have h:=(native z.val z.property).D.uh3 2
  change (a z).natDegree<=(native z.val z.property).D.Mg+1-5242875 at h
  rw[(native z.val z.property).weight] at h
  have exactSub (n:ℕ):n+1-5242875=n-5242874:=by omega
  exact (exactSub f.WF) ▸ h
 have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):(am z).natDegree<=f.WF-5242874:=
  natDegree_map_le.trans (D1s z)
 have dn:D≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr neq) (anz z0)) (anz z1)
 have size:(D.map jK).natDegree<(Finset.univ:Finset (↥S)).card:=by
  have h:=natDegree_mul_le (p:=C (t AeX-t AF7)*a z0) (q:=a z1)
  have h':=natDegree_C_mul_le (t AeX-t AF7) (a z0)
  have hb:=D1s z0
  have hc:=D1s z1
  rw[Finset.card_univ,Fintype.card_coe]
  apply lt_of_le_of_lt natDegree_map_le
  dsimp only[D]
  omega
 have ids (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):
   (U.map jK+C (tm z)*V.map jK)*am z=D.map jK*cm z:=by
  have Ajo:=SfN (native AF7 h₀) (native AeX ACX) (native z.val z.property)
   low Axq clean mid
  have four (x y:K):(x-y)^4=x^4-y^4:=by
   simpa using sub_pow_char_pow x y 2
  have mu:LY.coeff 1≠0:=ue4.2.1
  have raw:=Si4 (a z0) (a z1) (a z) _ _ _ _ _ _ LY
   (t AeX-t z.val) (t z.val-t AF7) (t AF7-t AeX) (LY.coeff 1) mu
   (recid z0) (recid z1) (recid z) (by simpa only [four,t] using Ajo)
  change C (t AeX-t z.val)*c z0*a z1*a z+C (t z.val-t AF7)*c z1*a z*a z0+
   C (t AF7-t AeX)*c z*a z0*a z1=0 at raw
  simp only[map_sub] at raw
  have rr:(U+C (t z.val)*V)*a z=D*c z:=by
   dsimp only[D,U,V]
   rw[map_sub]
   linear_combination raw
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,am,cm,tm] using
   congrArg (Polynomial.map jK) rr
 obtain ⟨d,u,v,E,dn',Kw,_,ZJ,rep,good⟩:=Skw Finset.univ tm Q9
  (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
  (f.WF-5242874) size am cm an bound ids
 have midata (z:↥S):C (jK (LY.coeff 1))*(cm z)^4=
   ((am z)^3*(LY.map jK*((native z.val z.property).D.gj 0).map jK)).derivative:=by
  have hm:=congrArg (fun p:K[X]=>p.map jK) (recid z)
  simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,<-derivative_map] at hm
  exact hm
 have sq (z:↥S) (hz:z∉E):d^3∣am z:=
  Rqu (am z) (cm z) (u+C (tm z)*v) d _ _ (jK (LY.coeff 1))
   ((_root_.map_ne_zero jK).mpr ue4.2.1) (an z (Finset.mem_univ z)) (midata z)
   (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
   (rep z (Finset.mem_univ z))
 have AMp:∃ z:↥S,z∉E:=by
  by_contra! D6x
  have h:(Finset.univ:Finset (↥S))⊆E:=fun z _=>D6x z
  have cnt:=Finset.card_le_card h
  rw[Finset.card_univ,Fintype.card_coe] at cnt
  omega
 obtain ⟨z,hz⟩:=AMp
 have LC:=natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
 rw[natDegree_pow] at LC
 refine ⟨recv,d,u,v,E,dn',LC.trans (bound z (Finset.mem_univ z)),ZJ,?_,?_,midata,(fun z nz=>(good z (Finset.mem_univ _) nz).1),sq⟩
 .intro label;exact (Gzh label).choose_spec.2.1
 .intro label;exact rep label (Finset.mem_univ _)
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L:Type*} [Field L] [CharP L 2]
private lemma L8 (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
private theorem PR (x:L) (p:L[X]) (dn:p.derivative≠0):
  p.rootMultiplicity x<=p.derivative.rootMultiplicity x+1:=by
 have pn:p≠0:=fun eq=>dn (by simp[eq])
 by_cases h:p.rootMultiplicity x%2=1
 .have d:=(u4G x p pn).1 h;omega
 .have d:=(u4G x p pn).2 (by omega)
  have e:=(le_rootMultiplicity_iff dn).mpr d
  omega
theorem SHT (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (dx:d.eval x=0) (WU:IsCoprime d u)
  (der:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  4*d.rootMultiplicity x<=a.rootMultiplicity x+1:=by
 have ux:u.eval x≠0:=by
  intro v
  obtain ⟨r,s,h⟩:=WU
  have e:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,dx,v,mul_zero,zero_add] at e
  exact zero_ne_one e
 have un:u≠0:=fun z=>ux (by simp[z])
 have bn:b≠0:=by
  intro z
  apply mul_ne_zero un an
  rw[rep,z,mul_zero]
 have cd:C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)
 have Qd:(a^3*(N*c)).derivative≠0:=der ▸ cd
 have Qn:a^3*(N*c)≠0:=fun hz=>Qd (by rw[hz,derivative_zero])
 have dh:=PR x _ Qd
 have e:=congrArg (Polynomial.rootMultiplicity x) der
 rw[rootMultiplicity_mul cd,rootMultiplicity_C,zero_add,L8 _ _ bn] at e
 rw[rootMultiplicity_mul Qn,L8 _ _ an] at dh
 have re:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_eq_zero ux,zero_add,
  rootMultiplicity_mul (mul_ne_zero dn bn)] at re
 omega
theorem RiR (a c N b d u a' c' b' u':L[X]) (μ x:L)
  (hn:μ≠0) (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1) (der:C μ*b^4=(a^3*(N*c)).derivative)
  (rep:u*a=d*b) (an':a'≠0) (WU:IsCoprime d u')
  (N2:C μ*b'^4=(a'^3*(N*c')).derivative) (N6:u'*a'=d*b'):
  (X-C x)^a.rootMultiplicity x∣a':=by
 obtain ⟨dx,eq⟩:=M3O a c N b d u μ x hn an dn hx cx odd der rep
 have bo:b≠0:=by
  intro bz
  rw[bz,rootMultiplicity_zero] at eq
  omega
 have un:u≠0:=by
  intro uz
  rw[uz,zero_mul] at rep
  exact mul_ne_zero dn bo rep.symm
 have eq':=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bo)] at eq'
 have p:=SHT a' c' N b' d u' μ x hn an' dn dx WU N2 N6
 apply (le_rootMultiplicity_iff an').mp
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.uwa
open udR
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
theorem SSm (ι:F→+*L) (a d:F[X][X]) (red:IsReduced a d)
  (G:Finset F) (short:∀ i:ℕ,(a.coeff i).natDegree<G.card) (z:F) (x:L)
  (an:((a.map (evalRingHom z)).map ι)≠0)
  (m:ℕ) (em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
  (odd:m%2=1) (en:2<=m)
  (free:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι):
  ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0/\
  ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0/\
  ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0:=by
 let j:=Polynomial.mapRingHom ι
 let y:L[X]:=C x
 let t:L[X][X]:=X-C y
 have cdiv:=SHS ι a ((X-C x)^m) G short free
 have ex:t^m∣a.map j:=by simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using cdiv
 obtain ⟨r,ar⟩:=ex
 have sp:(a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
 have rx:r.eval y≠0:=by
  intro nz
  have dv:=dvd_iff_isRoot.mpr nz
  change t∣r at dv
  have gr:t^(m+1)∣a.map j:=by obtain ⟨u,ur⟩:=dv;exact ⟨u,by rw[ar,ur,pow_succ];ring⟩
  have Q6:=_root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
  have Q7:(X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι:=by
   rw[<-sp]
   simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using Q6
  have e:=(le_rootMultiplicity_iff an).mpr Q7
  omega
 obtain ⟨g,_,ag,ad⟩:=red.2.2
 have rel:d*a.derivative=d.derivative*a:=by rw[ad,ag];ring
 have mapped:=congrArg (Polynomial.map j) rel
 simp only[Polynomial.map_mul,<-derivative_map] at mapped
 have e:(d.map j).eval y=0:=SO5 (a.map j) (d.map j) r y m odd ar rx mapped
 have ty:t.eval y=0:=by simp[t]
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have az:(a.map j).eval y=0:=by rw[ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
 refine ⟨az,?_,e⟩
 change (a.derivative.map j).eval y=0
 rw[<-derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
  eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]
end ProximityPrize.SubmissionBinaryLower.uwa
namespace ProximityPrize.SubmissionBinaryLower.uADb
open ucq ubi ubw ucF udR
open uf8 uck ucz
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
noncomputable def F9l (e:K→+*L) (x:L):K[X][X]→+*L[X][X]:=
  (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))
end ProximityPrize.SubmissionBinaryLower.uADb
namespace ProximityPrize.SubmissionBinaryLower.uda
open ubi ubw ucq umc
section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
noncomputable def u4j (e:K→+*L):
  Nd (Polynomial K)→+*Nd (Polynomial L):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))
theorem SCz (e:K→+*L) (rho:K[X]) (hr:rho.Monic)
  (roots:Finset L) (split:rho.map e=∏ a∈roots,(X-C a)) (b:ℕ)
  (Q:Nd (Polynomial K))
  (div:∀ a∈roots,AQS a^(2*b)∣u4j e Q):
  umZ (rho^(2*b))∣Q:=by
 classical
 let χ:K[X]→+*L[X]:=Polynomial.mapRingHom e
 have comm:χ.comp C=C.comp e:=by ext u;simp[χ]
 have pp:umZ ((rho.map e)^(2*b))=A1h (Function.Embedding.refl L) roots b:=by
  rw[split,<-Finset.prod_pow]
  simp[umZ,A1h,AQS]
 have mapped:umZ ((rho.map e)^(2*b))∣u4j e Q:=by
  rw[pp]
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ h
   have hu:IsUnit (i-j):=(sub_ne_zero.mpr h).isUnit
   have Q8:IsUnit (C i-C j):=by rw[<-map_sub];exact hu.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub Q8).map C).pow
  .exact div
 change C (((rho.map e)^(2*b)).map C)∣Q.map (Polynomial.mapRingHom χ) at mapped
 change C ((rho^(2*b)).map C)∣Q
 rw[C_dvd_iff_dvd_coeff] at mapped ⊢
 intro j
 apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((hr.pow _).map C)).mp
 have h:=mapped j
 rw[coeff_map] at h
 have e1:(((rho^(2*b)).map C).map χ)=(((rho.map e)^(2*b)).map C):=by
  rw[Polynomial.map_map,comm,<-Polynomial.map_map,Polynomial.map_pow]
 rw[e1]
 exact h
end
section
open uck ucz ucV
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
theorem Mx3 (e:K→+*L) (p:Polynomial (Polynomial K))
  (x:L) (n l:ℕ):
  (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l)=
   (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[Polynomial.map_add,map_add,coeff_add,hp,hq]
 | monomial j a=>
  induction a using Polynomial.induction_on' with
  | add a b ha hb=>simp only[map_add,Polynomial.map_add,coeff_add,ha,hb]
  | monomial i c=>
   simp only[Polynomial.map_monomial,
    Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
    taylor_coeff,hasseDeriv_monomial,eval_monomial]
   by_cases h:i=l
   .subst l
    simp only[ite_true,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
   .simp only[h,Ne.symm h,ite_false,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]
theorem Mx2 (e:K→+*L) (Q:Nd (Polynomial K))
  (x:L) (j n l:ℕ):
  ((((uiq x 0 (u4j e Q)).coeff j).coeff n).coeff l)=
   (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n:=by
 simpa [uiq,u4j,taylor_apply,coeff_map] using
  Mx3 e (Q.coeff j) x n l
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl uby ucP ujV ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
theorem SSo (a b:K[X]) (an:a≠0):
  ∃ ρ:K[X],ρ.Monic/\(∀ x:L,((ρ.map jK).rootMultiplicity x<=1))/\
  (∀ x:L,(ρ.map jK).eval x=0↔(a.map jK).rootMultiplicity x%2=1/\(b.map jK).eval x≠0):=by
 classical
 let t:=Px a
 let g:=EuclideanDomain.gcd t b
 have tn:t≠0:=(uta a an).1
 have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨r,tr⟩:=gd
 have gn:g≠0:=fun z=>tn (by simp[tr,z])
 have rn:r≠0:=fun z=>tn (by simp[tr,z])
 let c:=r.leadingCoeff⁻¹
 have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr rn)
 let ρ:=C c*r
 have mon:ρ.Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr rn))
 have jn (p:K[X]) (n:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have ord (x:L):(g.map jK).rootMultiplicity x+(r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2:=by
  have e:=congrArg (fun v:K[X]=>(v.map jK).rootMultiplicity x) tr
  simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (jn g gn) (jn r rn))] at e
  exact e.symm.trans (JqW jK a an x)
 have cc:(jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
 have ordr (x:L):(ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x:=by
  simp only[ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (jn r rn)),
   rootMultiplicity_C,zero_add]
 refine ⟨ρ,mon,(fun x=>by rw[ordr];have p:=ord x;omega),?_⟩
 intro x
 change (ρ.map jK).IsRoot x↔_
 rw[<-rootMultiplicity_pos (jn ρ mon.ne_zero),ordr]
 have eq:=ord x
 constructor
 .intro rpos
  have gr:(g.map jK).eval x≠0:=fun z=>by have q:=(rootMultiplicity_pos (jn g gn)).mpr z;omega
  have rt:(t.map jK).eval x=0:=by
   rw[tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (jn r rn)).mp rpos,mul_zero]
  refine ⟨by omega,?_⟩
  intro bx
  apply gr
  dsimp only[g]
  rw[EuclideanDomain.gcd_eq_gcd_ab]
  simp[rt,bx]
 .rintro ⟨h,bx⟩
  have gx:(g.map jK).eval x≠0:=by
   intro z
   obtain ⟨l,v⟩:=gb
   apply bx
   rw[v,Polynomial.map_mul,eval_mul,z,zero_mul]
  rw[rootMultiplicity_eq_zero gx] at eq
  omega
private theorem Nr {F:Type*} [Field F] [IsAlgClosed F] (r a:F[X])
  (rn:r≠0) (an:a≠0) (simple:∀ x:F,r.rootMultiplicity x<=1)
  (imp:∀ x:F,r.eval x=0→a.eval x=0):r.natDegree<=a.natDegree:=by
 classical
 let R:=r.roots.toFinset
 let A:=a.roots.toFinset
 have sub:R⊆A:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx))))
 have low:=ujo r R (Finset.Subset.refl R)
 have hj:∑ x∈R,r.rootMultiplicity x<=∑ x∈R,a.rootMultiplicity x:=by
  apply Finset.sum_le_sum
  intro x hx
  have e:=(rootMultiplicity_pos an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx)))
  exact (simple x).trans e
 have all:=ujo a A (Finset.Subset.refl A)
 have compare:∑ x∈R,a.rootMultiplicity x<=∑ x∈A,a.rootMultiplicity x:=
  Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
 omega
theorem SRi (D:Mt) (mid:D.gj 1=0):
  ∃ ρ:K[X],ρ.Monic/\ρ.natDegree<=(D.gj 2).natDegree/\(∀ x:L,(ρ.map jK).rootMultiplicity x<=1)/\
   u9X D ρ.natDegree/\
   ∀ x:L,(ρ.map jK).eval x=0->((D.gj 2).map jK).rootMultiplicity x%2=1/\
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 obtain ⟨E,count,AwS⟩:=STv D mid
 obtain ⟨ρ,mon,simple,eq⟩:=SSo (D.gj 2) (LY*D.gj 0) D.ucc
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have an:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc
 have bound:ρ.natDegree<=(D.gj 2).natDegree:=by
  have bd:=Nr (ρ.map jK) ((D.gj 2).map jK) rn an simple (by
   intro x hx
   have o:=((eq x).mp hx).1
   exact (rootMultiplicity_pos an).mp (by omega))
  simpa only [natDegree_map] using bd
 have sub:E⊆(ρ.map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨o,X4,c⟩:=AwS x hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots rn).mpr
  apply (eq x).mpr
  refine ⟨o,?_⟩
  rw[Polynomial.map_mul,eval_mul]
  apply mul_ne_zero _ c
  unfold LY
  rw[Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (X4 i))
 have le:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
 rw[natDegree_map] at le
 obtain ⟨B,budget,tax,common⟩:=count
 refine ⟨ρ,mon,bound,simple,⟨B,budget,by omega,common⟩,?_⟩
 intro x hx
 obtain ⟨o,n⟩:=(eq x).mp hx
 rw[Polynomial.map_mul,eval_mul] at n
 refine ⟨o,?_,right_ne_zero_of_mul n⟩
 rintro i rfl
 have e:=ucP.ujw i
 apply left_ne_zero_of_mul n
 rw[eval_map_apply,e,map_zero]
end
section
open ubl udD ucZ ubY ucb ujV
open ukA (uep)
open ubi ubw udR uby ucK ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
theorem M5U (p:K[X][X]) (z:K) (x:L):
  ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z)=
  ((p.map (evalRingHom z)).map jK).eval x:=by
 have sp:(p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
   (p.map (evalRingHom z)).map jK:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
 rw[<-sp]
 have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
 simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm
theorem yK.uAch {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {p:K[X]} {A:Finset I} (h:yK f z p A):
  h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z):=by
 have ev:h.D.f1.coeff 0=h.D.gj 0:=by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.ukh 0
 have eq:h.D.f1=(ZG f.F z).coeff 1:=by
  rw[<-h.AV0]
  unfold ubY.Mt.f1
  rfl
 rw[<-ev,eq]
 simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem Jpi {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  (hq:q=1\/q=2) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,yK f z (P z) (Az z)) {AF7 AeX:K} (h₀:AF7∈S) (ACX:AeX∈S)
  (sep:AF7≠AeX) (low:A0F (native AF7 h₀))
  (Axq:ujF.Geometry f) (clean:DO9 f AF7)
  (mid:(native AF7 h₀).D.gj 1=0) (ZU:2*(f.WF-5242874)<S.card)
  (many:UT q f.F+(f.WF-5242874)/3<S.card)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d):
  let D:=(native AF7 h₀).D
  ∃ ρ:K[X],ρ.Monic/\ρ.natDegree<=(D.gj 2).natDegree/\
   (∀ x:L,(ρ.map jK).rootMultiplicity x<=1)/\
   u9X D ρ.natDegree/\
   ∀ x:L,(ρ.map jK).eval x=0 ->
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0/\
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0/\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0/\
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0/\
    (d.map (Polynomial.mapRingHom jK)).eval (C x)=0:=by
 classical
 let n₀:=native AF7 h₀
 let a:=(f.F.coeff 1).coeff 4
 obtain ⟨ρ,mon,bounded,simple,count,good⟩:=SRi n₀.D mid
 obtain ⟨recv,g,u,v,E,gn,Kw,ZJ,_,rep,der,WU,_⟩:=
  SSz hq S P Az native h₀ ACX sep low Axq clean mid ZU
 let z0:↥S:=⟨AF7,h₀⟩
 let G:Finset K:=((Finset.univ:Finset (↥S)) \ E).image Subtype.val
 have Mx:G.card=S.card-E.card:=by
  rw[show G=((Finset.univ:Finset (↥S)) \ E).image Subtype.val from rfl,
   Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_univ,Fintype.card_coe]
 have vK:UT q f.F<G.card:=by rw[Mx];omega
 have μn:jK (LY.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have anz (z:↥S):((native z.val z.property).D.gj 2).map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (native z.val z.property).D.ucc
 refine ⟨ρ,mon,bounded,simple,count,?_⟩
 intro x hx
 obtain ⟨odd,away,cx⟩:=good x hx
 have nx:(LY.map jK).eval x≠0:=u0m x away
 let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
 have two:2<=m:=by
  have key:=(M3O _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd (der z0) (rep z0)).2
  change 4*_+1=3*m at key
  omega
 have fixed (z':K) (hz:z'∈G):(X-C x)^m∣(a.map (evalRingHom z')).map jK:=by
  obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz
  subst z'
  have hh:s∉E:=(Finset.mem_sdiff.mp hs).2
  dsimp only[a]
  rw[<-(native s.val s.property).leading_specialization]
  exact RiR _ _ _ _ _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd
   (der z0) (rep z0) (anz s) (WU s hh) (der s) (rep s)
 have spec:n₀.D.gj 2=a.map (evalRingHom AF7):=n₀.leading_specialization
 have em:((a.map (evalRingHom AF7)).map jK).rootMultiplicity x=m:=by rw[<-spec]
 have un:((a.map (evalRingHom AF7)).map jK)≠0:=by rw[<-spec];exact anz z0
 have van:=SSm jK a d red G (fun i=>(IA3 f.F q _ 1 4 i le_rfl).trans_lt vK)
  AF7 x un m em odd two fixed
 have nz:((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0:=by
  intro z
  have eq:=M5U ((f.F.coeff 1).coeff 0) AF7 x
  rw[z,eval_zero,<-yK.uAch n₀] at eq
  exact cx eq.symm
 exact ⟨away,cx,nz,van⟩
end
section
open ubl ukA ubi ubw ucZ ubY
open ucb ujV udR ucK ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
theorem Jpj {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I) (native:∀ z∈S,yK f z (P z) (Az z))
  (AF7:K) {p₀:K[X]} {AmG:Finset I} (base:yK f AF7 p₀ AmG)
  (mid:(f.F.coeff 1).coeff 2=0)
  (r:K[X]) (mon:r.Monic)
  (roots:∀ x:L,(r.map jK).eval x=0->((base.D.gj 0).map jK).eval x≠0/\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0):
  ∃ KG:Finset K,KG.card<=r.natDegree*UT q f.F/\
   ∀ z∈S,z∉KG->IsCoprime r (((ZG f.F z).coeff 1).eval (P z)):=by
 classical
 let c:=(f.F.coeff 1).coeff 0
 let a:=(f.F.coeff 1).coeff 4
 let E:=(r.map jK).roots.toFinset
 let zeroSeeds (x:L):=S.filter fun z=>((c.map (evalRingHom z)).map jK).eval x=0
 have rn:(r.map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have root (x:L) (hx:x∈E):(r.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 have cnt (x:L) (hx:x∈E):(zeroSeeds x).card<=UT q f.F:=by
  by_contra! ZU
  have short (n:ℕ):(c.coeff n).natDegree<(zeroSeeds x).card:=
   (IA3 f.F q _ 1 0 n le_rfl).trans_lt ZU
  have ev (z:K) (hz:z∈zeroSeeds x):X-C x∣(c.map (evalRingHom z)).map jK:=
   dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
  have div:=RtN jK c (X-C x) (zeroSeeds x) short ev AF7
  apply (roots x (root x hx)).1
  rw[yK.uAch base]
  exact dvd_iff_isRoot.mp div
 let KG:=E.biUnion zeroSeeds
 have X7:KG.card<=r.natDegree*UT q f.F:=by
  have n:=Finset.card_biUnion_le (s:=E) (t:=zeroSeeds)
  have le:=Finset.sum_le_sum cnt
  have rc:E.card<=r.natDegree:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[natDegree_map]))
  exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (UT q f.F) rc))
 refine ⟨KG,X7,?_⟩
 intro z hz good
 let nz:=native z hz
 have FV3:nz.D.gj 1=0:=by rw[nz.middle_specialization,mid,Polynomial.map_zero]
 apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
 intro x
 simp only[aeval_def,eval₂_eq_eval_map]
 by_cases hx:(r.map jK).eval x=0
 .right
  have Q3:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx)
  have cc:((c.map (evalRingHom z)).map jK).eval x≠0:=by
   intro zz
   exact good (Finset.mem_biUnion.mpr ⟨x,Q3,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
  have ax:((nz.D.gj 2).map jK).eval x=0:=by
   rw[nz.leading_specialization,<-M5U,(roots x hx).2,eval_zero]
  have eq:nz.D.f1=(ZG f.F z).coeff 1:=by
   rw[<-nz.AV0]
   unfold Mt.f1
   rfl
  rw[<-eq,ICs nz.D FV3,eval_add,eval_mul,eval_C,eval_C,
   Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
   yK.uAch nz]
  exact cc
 .exact Or.inl hx
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz ubo
open umc up3 ujb udC
open ukL ueF ucZ
open ucF udR uda ueP uby uf8
open ucb ubQ ubY ujV
open uADb ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
section ExteriorTestsSlope2
variable {AS7:Type} [Field AS7] [CharP AS7 2]
variable {w W s q T:ℕ}
abbrev uwS (b J s Kw deg:ℕ):=
 Σ h:Fin b,Fin (J+3*s+2*h.val+1) × Fin (Kw+1) × Fin deg
noncomputable def u0J (F:Wa (Polynomial AS7)) (rho:AS7[X]) (b J Kw:ℕ):
  Ajn AS7 w W s q T→ₗ[AS7] (uwS b J s Kw rho.natDegree->AS7):=
 LinearMap.pi fun ⟨h,j,l,i⟩=>
  (lcoeff AS7 i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2*h.val)).comp
   (((lcoeff (Polynomial AS7) l.val).restrictScalars AS7).comp (Polynomial.Bivariate.swap.toLinearMap.comp
    (((lcoeff (Polynomial (Polynomial AS7)) j.val).restrictScalars AS7).comp (SR6 F))))))
theorem SCs (F:Wa (Polynomial AS7)) (rho:AS7[X]) (hm:rho.Monic)
  (b J Kw:ℕ) (u:Ajn AS7 w W s q T) (hu:u0J F rho b J Kw u=0)
  {h j l:ℕ} (hh:h<b) (hj:j<=J+3*s+2*h) (hl:l<=Kw):
  rho∣hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l):=by
 by_cases one:rho=1
 .rw[one];exact one_dvd _
 apply (modByMonic_eq_zero_iff_dvd hm).mp
 ext i
 rw[coeff_zero]
 by_cases hi:i<rho.natDegree
 .exact congrFun hu ⟨⟨h,hh⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨l,by omega⟩,⟨i,hi⟩⟩
 .exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))
theorem SCu {L₀:Type*} [Field L₀] (e:AS7→+*L₀)
  (F:Wa (Polynomial AS7)) (rho:AS7[X]) (hm:rho.Monic) (b J Kw:ℕ)
  (u:Ajn AS7 w W s q T) (hu:u0J F rho b J Kw u=0)
  {h j l:ℕ} (hh:h<b) (hj:j<=J+3*s+2*h) (hl:l<=Kw)
  {x:L₀} (hx:(rho.map e).eval x=0):
  (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0:=by
 obtain ⟨v,hv⟩:=SCs F rho hm b J Kw u hu hh hj hl
 rw[taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,hx,zero_mul]
theorem Jmw (b J s Kw deg:ℕ):
  Fintype.card (uwS b J s Kw deg)=
  (∑ h:Fin b,(J+3*s+2*h.val+1))*(Kw+1)*deg:=by
 simp only[uwS,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 simp only[Finset.sum_mul,Nat.mul_assoc]
private theorem P5 {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,Polynomial.map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem SCt {L₀:Type} [Field L₀] [CharP L₀ 2] {H:ℕ}
  (e:AS7→+*L₀) (F:Wa (Polynomial AS7)) (rho:AS7[X]) (hr:rho.Monic)
  (b J:ℕ) (u:Ajn AS7 w W s q T) (hw:0<w) (height:ucK.UT q F<=H)
  (hu:u0J F rho b J (T+s*H) u=0) {x:L₀} (hx:(rho.map e).eval x=0)
  {h j:ℕ} (hh:h<b) (hj:j<=J+3*s+2*h):
  ((uiq x 0 (u4j e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0:=by
 ext l
 rw[coeff_zero,Mx2]
 by_cases good:l<=T+s*H
 .exact SCu e F rho hr b J (T+s*H) u hu hh hj good hx
 .have hz:(Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0:=by
   ext a
   rw[coeff_zero,P5]
   by_contra ne
   have z:=ubo.uv9 F (source q T u) q H T s height
    (unI hw u).2.2.2 a j l ne
   simp only[zero_mul,zero_add,one_mul] at z
   omega
  rw[hz,Polynomial.map_zero,map_zero,coeff_zero]
end ExteriorTestsSlope2
section TightJetCap1
private def K2 {R:Type*} [CommRing R] (p:R[X][X]) (n:ℕ):Prop:=
 ∀ (i j:ℕ),n+i<j->(p.coeff j).coeff i=0
private theorem P6 {R:Type*} [CommRing R] {p q:R[X][X]} {n:ℕ}
  (hp:K2 p n) (hq:K2 q n):K2 (p+q) n:=by
 intro i j e;simp only[coeff_add,hp i j e,hq i j e,zero_add]
private theorem K3 {R:Type*} [CommRing R] {p q:R[X][X]} {m n:ℕ}
  (hp:K2 p m) (hq:K2 q n):K2 (p*q) (m+n):=by
 intro i j e
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro ab hab
 have eq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hab
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro xy hxy
 have eq':=Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
 by_cases h:m+xy.1<ab.1
 .rw[hp _ _ h,zero_mul]
 .rw[hq _ _ (by omega),mul_zero]
private theorem K7 {R:Type*} [CommRing R] {p:R[X][X]} {n:ℕ}
  (hp:K2 p n) (k:ℕ):K2 (p^k) (k*n):=by
 induction k with
 | zero=>
  intro i j hj
  have pos:j≠0:=by omega
  have e:(1:R[X][X]).coeff j=0:=coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
  rw[pow_zero,e,coeff_zero]
 | succ k ih=>rw[pow_succ,Nat.succ_mul];exact K3 ih hp
private theorem Ls {R:Type*} [CommRing R] {p:R[X][X]} {m n:ℕ}
  (hp:K2 p m) (h:m<=n):K2 p n:=by
 intro i j e;exact hp _ _ (by omega)
private theorem Lq {R:Type*} [CommRing R] (p:R[X]):K2 (C p:R[X][X]) 0:=by
 intro i j h
 have e:j≠0:=by omega
 simp[coeff_C,e]
private theorem LL {R:Type*} [CommRing R]:K2 (X:R[X][X]) 1:=by
 intro i j h
 have e:j≠1:=by omega
 simp[coeff_X,Ne.symm e]
private theorem Lw {R ι:Type*} [CommRing R] (s:Finset ι) (p:ι->R[X][X]) (n:ℕ)
  (h:∀ a∈s,K2 (p a) n):K2 (∑ a∈s,p a) n:=by
 intro i j b
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero (fun a ha=>h a ha i j b)
private theorem P7 {R:Type*} [CommRing R] (A A1p lin:R[X][X]) (c:R[X])
  (J s d e k:ℕ) (free:K2 A 4) (slope:K2 A1p 2) (BBx:K2 lin 3)
  (A5B:e=d-J) (ABY:d<=J+s) (kr:k+e<=s) (kn:k+e<=d):
  K2 (C c*lin^e*A^k*A1p^(s-e-k)*(X:R[X][X])^(d-e-k)) (J+3*s):=by
 have h:=K3 (K3 (K3 (K3 (Lq c) (K7 BBx e))
  (K7 free k)) (K7 slope (s-e-k))) (K7 LL (d-e-k))
 apply Ls h
 simp only[zero_add,Nat.mul_one]
 omega
private theorem M8 {R:Type*} [CommRing R] (F G H:R[X]) (n m:ℕ)
  (hn:G.natDegree<=n) (hm:H.natDegree<=m) (hf:F.natDegree<=1):
  resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m:=by
 let g:=G.natDegree
 let h:=H.natDegree
 have nr:n=g+(n-g):=by dsimp only[g];omega
 have mr:m=h+(m-h):=by dsimp only[h];omega
 have lhs:n+m=(g+h)+((n-g)+(m-h)):=by dsimp only[g,h];omega
 have mul:=resultant_mul_right F G H 1 hf
 rw[lhs,resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,mul]
 rw[nr,resultant_add_right_deg _ _ _ _ _ (by rfl:G.natDegree<=g)]
 rw[mr,resultant_add_right_deg _ _ _ _ _ (by rfl:H.natDegree<=h)]
 simp only[<-nr,<-mr,pow_add]
 ring
private theorem Pe {R:Type*} [CommRing R] (F H:R[X]) (n:ℕ)
  (hH:H.natDegree<=1) (hf:F.natDegree<=1):
  resultant F (H^n) 1 n=(resultant F H 1 1)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,M8 F (H^n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
   ih,pow_succ]
private theorem Nz {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ) (h:Homogeneous d G):
  G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k):=by
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro j
 by_cases e:j=d-k
 .subst j;simp
 .rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]
private theorem O0 {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ)
  (h:Homogeneous d G) (dk:d<k):G.coeff k=0:=by
 apply Polynomial.ext
 intro j
 rw[h _ _ (by omega),coeff_zero]
private theorem P8 {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B)
  (G:R[X][X]) (d:ℕ) (h:Homogeneous d G):Homogeneous d (G.map (Polynomial.mapRingHom φ)):=by
 intro k j e
 simp only[coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]
private theorem Pq {R:Type*} [CommRing R] [CharP R 2] (F:R[X][X][X])
  (a b:R[X]):resultant F (BAs a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1:=by
 rw[unr]
 simp[Finset.sum_range_succ,BAs,coeff_mul_X,add_comm]
private theorem P9 {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B) (a b:R):
  (BAs a b).map (Polynomial.mapRingHom φ)=BAs (φ a) (φ b):=by
 simp only[BAs,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom]
private theorem Py {R:Type*} [CommRing R] [CharP R 2]
  (F G:R[X][X][X]) (a b:R[X]) (J s d e:ℕ)
  (linear:F.natDegree<=1) (EMq:G.natDegree<=s-e) (HZ3:Homogeneous (d-e) G)
  (ee:e=d-J) (es:e<=s) (ds:d<=J+s)
  (free:K2 (F.coeff 0) 4) (slope:K2 (F.coeff 1) 2)
  (BBx:K2 (C a*F.coeff 0+C b*X*F.coeff 1) 3):
  K2 (resultant F (BAs a b^e*G) 1 s) (J+3*s):=by
 classical
 let lin:=BAs a b
 have BgV:lin.natDegree<=1:=by
  dsimp only[lin,BAs]
  apply (natDegree_add_le _ _).trans
  apply max_le
  .exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  .rw[natDegree_C];decide
 have lp:(lin^e).natDegree<=e:=(natDegree_pow_le_of_le e BgV).trans (by simp)
 change K2 (resultant F (lin^e*G) 1 s) _
 have h:=M8 F (lin^e) G e (s-e) lp EMq linear
 rw[Nat.add_sub_of_le es] at h
 rw[h,Pe F lin e BgV linear,show resultant F lin 1 1=_ from Pq F a b,
  unr,Finset.mul_sum]
 apply Lw
 intro k hk
 have ks:k<=s-e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 by_cases dk:k<=d-e
 .rw[Nz G _ _ HZ3]
  have ej:=P7 (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
   ((G.coeff k).coeff (d-e-k)) J s d e k free slope BBx ee ds (by omega) (by omega)
  convert ej using 1<;>ring
 .rw[O0 G _ _ HZ3 (by omega),zero_mul,zero_mul,mul_zero]
  intro i j _;simp
private theorem PL {R F:Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
  (φ:F[X][X]→+*R[X]) (f:R[X][X][X]) (a:F[X][X]) (w W s q T J:ℕ) (hw:0<w)
  (u:AJh w W s q T J a.natDegree (AND a)->F)
  (linear:f.natDegree<=1) (free:K2 (f.coeff 0) 4) (slope:K2 (f.coeff 1) 2)
  (BBx:K2 (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 3):
  K2 (resultant f ((CcY a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s):=by
 classical
 let Ds:=DPo w W s q T J a.natDegree (AND a)
 let r:Ds->ℕ:=fun d=>MG J d.val.val
 let B (d:Ds):=(CWQ a w W s q T J u d).map (Polynomial.mapRingHom φ)
 let H (d:Ds):=BAs (φ a) (φ a.derivative)^(r d)*B d
 have term (d:Ds):K2 (resultant f (H d) 1 s) (J+3*s):=by
  obtain ⟨_,sl,_,_⟩:=unI hw
   (udR.extend w (W-tax w a.natDegree J d.val.val) (s-MG J d.val.val) q
    (T-MG J d.val.val*(q+AND a)) (d.val.val-MG J d.val.val) (fun i=>u ⟨d,i⟩))
  have gr:=Mwz hw (fun i=>u ⟨d,i⟩)
  change Homogeneous (d.val.val-r d) (CWQ a w W s q T J u d) at gr
  change (CWQ a w W s q T J u d).natDegree<=s-r d at sl
  have rr:=d.property.2.1
  change r d<=s at rr
  exact Py f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
   (natDegree_map_le.trans sl) (P8 φ _ _ gr) rfl rr
   (by dsimp only[r,MG] at rr;omega) free slope BBx
 have gs:(CcY a w W s q T J u).map (Polynomial.mapRingHom φ)=∑ d:Ds,H d:=by
  change (∑ d:Ds,BAs a a.derivative^(r d)*CWQ a w W s q T J u d).map _=_
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,P9,H,B]
 rw[gs]
 have Mc:resultant f (∑ d:Ds,H d) 1 s=∑ d:Ds,resultant f (H d) 1 s:=by
  simp only[unr,finsetSum_coeff,Finset.sum_mul]
  rw[Finset.sum_comm]
 rw[Mc]
 exact Lw _ _ _ (fun d _=>term d)
private theorem Lx (e:K→+*L) (x:L) (p:K[X][X]):
  (F9l e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 0=_
 rw[taylor_coeff_zero,Polynomial.coe_mapRingHom]
private theorem N8 (e:K→+*L) (x:L) (p:K[X][X]):
  (F9l e x p).coeff 1=(p.derivative.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 1=_
 rw[taylor_coeff,hasseDeriv_one,Polynomial.coe_mapRingHom,derivative_map]
private theorem Q1 (F:Wa (Polynomial K)) (lin:F.natDegree<=1)
  (inv:ADM F=0):(F.coeff 1).coeff 1=0/\(F.coeff 1).coeff 3=0:=by
 have d:=(MwB F lin inv).1
 have eq0:=congrArg (fun p:Nd (Polynomial K)=>p.coeff 0) d
 have eq2:=congrArg (fun p:Nd (Polynomial K)=>p.coeff 2) d
 simp only[coeff_derivative,coeff_zero] at eq0 eq2
 constructor
 .simpa using eq0
 .have cast:((2:ℕ):K[X][X])+1=1:=by rw[Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
  rw[cast,mul_one] at eq2
  exact eq2
theorem Sxx (e:K→+*L) (x:L) (F:Wa (Polynomial K))
  (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
  (lin:F.natDegree<=1) (inv:ADM F=0) (f0:(F.coeff 0).natDegree<=5)
  (f1:(F.coeff 1).natDegree<=4) (mid:(F.coeff 1).coeff 2=0)
  (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0/\
      (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0/\
      (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
  (w W s q T J:ℕ) (hw:1<w) (u:Ajn K w W s q T)
  (Kw:(BAr (A3Q d) (source q T u)).natDegree<=J):
  K2 ((resultant F (source q T u) 1 s).map (F9l e x)) (J+3*s):=by
 let φ:=F9l e x
 let f:=F.map (Polynomial.mapRingHom φ)
 have Fcoef0 (k n:ℕ):((f.coeff k).coeff n).coeff 0=
   ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,Lx]
 have Fcoef1 (k n:ℕ):((f.coeff k).coeff n).coeff 1=
   ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,N8]
 have top (k:ℕ):(f.coeff k).natDegree<=(F.coeff k).natDegree:=by
  change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree<=_
  simp only[coeff_map,Polynomial.coe_mapRingHom]
  exact natDegree_map_le
 obtain ⟨one,three⟩:=Q1 F lin inv
 have fa (j:ℕ) (small:4<j):((f.coeff 0).coeff j).coeff 0=0:=by
  by_cases h:5<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)),coeff_zero]
  .have z:j=5:=by omega
   rw[z,Fcoef0,MwC F lin inv]
   exact van.2.1
 have fb0 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 0=0:=by
  by_cases h:4<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  .rw[Fcoef0]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   .simp[one]
   .simp[mid]
   .simp[three]
   .exact van.1
 have fb1 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 1=0:=by
  by_cases h:4<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  .rw[Fcoef1]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   .simp[one]
   .simp[mid]
   .simp[three]
   .exact van.2.1
 have I6o:K2 (f.coeff 0) 4:=by
  intro i j hj
  cases i with
  | zero=>exact fa j (by omega)
  | succ i'=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),coeff_zero]
 have Ex5:K2 (f.coeff 1) 2:=by
  intro i j hj
  match i with
  | 0=>exact fb0 j (by omega)
  | 1=>exact fb1 j (by omega)
  | i'+2=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))),coeff_zero]
 have GpS:(φ d).coeff 0=0:=(Lx e x d).trans van.2.2
 have Md:K2 (C (φ d)*f.coeff 0+C (φ d.derivative)*X*f.coeff 1) 3:=by
  apply P6
  .intro i j hj
   rw[coeff_C_mul]
   match i with
   | 0=>rw[mul_coeff_zero,GpS,zero_mul]
   | 1=>
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_succ]
    simp only[Finset.Nat.antidiagonal_zero,Finset.sum_singleton,GpS,zero_mul,zero_add,fa j (by omega),mul_zero]
   | i'+2=>
    rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),mul_zero,coeff_zero]
  .exact Ls (K3 (K3 (Lq (φ d.derivative)) LL) Ex5) (by decide)
 obtain ⟨ci,cs,cw,ct⟩:=unI (show 0<w by omega) u
 obtain ⟨v,ve⟩:=M1O red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct Kw
 have bound:=PL φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) I6o Ex5 Md
 rw[ve] at bound
 have eq:=resultant_map_map (R:=Nd (Polynomial K)) (S:=Nd (Polynomial L))
  F (source q T u) 1 s (Polynomial.mapRingHom (F9l e x))
 exact (congrArg (fun p:L[X][X][X]=>K2 p (J+3*s)) eq).mp bound
end TightJetCap1
section DescentAndCapture
private theorem O2 (r:K[X]) (mon:r.Monic)
  (simple:∀ x:L,(r.map jK).rootMultiplicity x<=1):
  r.map jK=∏ x∈(r.map jK).roots.toFinset,(X-C x):=by
 classical
 let p:=r.map jK
 have nd:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
  intro x
  rw[count_roots];exact simple x)
 change p=(p.roots.toFinset.val.map (fun x:L=>X-C x)).prod
 rw[Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
 exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)
private theorem Q0 (x:L) (Q:Nd (Polynomial K)) (n j:ℕ):
  ((uiq x 0 (u4j jK Q)).coeff j).coeff n=
  ((Q.map (F9l jK x)).coeff j).coeff n:=by
 apply Polynomial.ext
 intro l
 rw[Mx2]
 rw[coeff_map]
 change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
 exact (Mx3 jK (Q.coeff j) x n l).symm
theorem Jph {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (mid:(f.F.coeff 1).coeff 2=0)
  (W s T J depthE:ℕ)
  (ρ:K[X]) (mon:ρ.Monic) (simple:∀ x:L,(ρ.map jK).rootMultiplicity x<=1)
  (root:∀ x:L,(ρ.map jK).eval x=0 ->
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0/\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0/\
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0/\
    (den.map (Polynomial.mapRingHom jK)).eval (C x)=0)
  (u:Ajn K wY W s q T)
  (Kw:(BAr (A3Q den) (source q T u)).natDegree<=J)
  (Acf:u0J f.F ρ depthE J (T+s*UT q f.F) u=0):
  umZ (ρ^(2*depthE))∣resultant f.F (source q T u) 1 s:=by
 classical
 let G:=source q T u
 let Q:=resultant f.F G 1 s
 let e:=Polynomial.mapRingHom jK
 let FL:=DaF e f.F
 let K4:=DaF e G
 have ci:=unI (wY:=wY) (by decide) u
 have lin:FL.natDegree<=1:=by
  dsimp only[FL,DaF,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans f.slope.le
 have dg:K4.natDegree<=s:=by
  dsimp only[K4,DaF,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans ci.2.1
 have N4:ADM FL=0:=by rw[<-MrT,f.invariant,map_zero]
 have N5:ADM K4=0:=by
  change ADM (DaF e G)=0
  rw[<-MrT,show ADM G=0 from ci.1,map_zero]
 have equiv:resultant FL K4 1 s=u4j jK Q:=by
  exact resultant_map_map (R:=Nd (Polynomial K)) (S:=Nd (Polynomial L)) f.F G 1 s
   (u4j jK)
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 apply SCz jK ρ mon (ρ.map jK).roots.toFinset
  (O2 ρ mon simple) depthE
 intro x hx
 have z:(ρ.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 obtain ⟨un,van⟩:=root x z
 have regular:¬C ((X:L[X][X])-C (C x))∣FL.coeff 1:=by
  intro hyp
  rw[C_dvd_iff_dvd_coeff] at hyp
  have div:=hyp 0
  have zz:=dvd_iff_isRoot.mp div
  apply un
  change ((FL.coeff 1).coeff 0).eval (C x)=0 at zz
  simpa only [FL,DaF,Polynomial.coe_mapRingHom,coeff_map,e] using zz
 have high:=Sxx jK x f.F den red f.slope.le f.invariant (f.degree 0) f.Uu.le mid van
  wY W s q T J (by decide) u Kw
 let QL:=resultant FL K4 1 s
 rw[<-equiv]
 apply ut1.ICJ FL K4 x 0 depthE s QL.natDegree 0 lin dg N4 N5 regular
 .change QL.natDegree<=QL.natDegree+4*s;omega
 .intro i j h;omega
 .intro i hi j _ _
  rw[equiv]
  by_cases low:j<=J+3*s+2*i
  .exact SCt jK f.F ρ mon depthE J u (by decide) le_rfl Acf z hi low
  .rw[Q0]
   exact high (2*i) j (by omega)
end DescentAndCapture
end ProximityPrize.SubmissionBinaryLower.uzs
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open udC ueF
open uda ucb
open udR ucF uby
open ubx (Tg udz)
open ueK (yY)
open udj (regular three)
open udD (VJ)
open uzs
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uoj
end
end UnitGroupOfZeroMiddleHybridDebt6407
section UnitBlockZ50Capture
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open ueS udC uda
open udH (udb)
open ueK (yY)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def usa (s J T H depth d:ℕ):ℤ:=
 ∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))
def unv (p:Yf) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=2 then usa p.s (p.J+p.s) (q*p.AAq) H p.u 4 else
 if c=4 then usa p.s (p.J+p.s) (q*p.AAq) H p.v 1 else 0
def uxv (p:Yf) (q H:ℕ) (n:Fin 6->ℕ):ℤ:=
 ∑ c,(n c:ℤ)*(C53 p q H c+CCh p q H c+unv p q H c)
theorem S15 (s J T H depth d:ℕ) (hT:H<=T) (hJ:d<=J):
  (∑ i:Fin depth,(((ugH s J T H i.val).card:ℤ)-(ugN s J T H d i.val).card))<=
   usa s J T H depth d:=by
 unfold usa
 rw[<-Fin.sum_univ_eq_sum_range]
 apply Finset.sum_le_sum
 intro i _
 unfold ugH ugN
 rw[BMC,BMC]
 have h:H<=T+i.val*H:=hT.trans (Nat.le_add_right ..)
 have j:d<=J+5*i.val:=hJ.trans (Nat.le_add_right ..)
 push_cast [Nat.cast_sub h,Nat.cast_sub j]
 have nn:0<=((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
 nlinarith only[nn]
private theorem M5 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (Kw:f.k i<=3):
  i∈AZg f↔BhR f i=1\/BhR f i=3:=by
 interval_cases k:f.k i<;>by_cases ex:yY f i<;>simp[AZg,BhR,k,ex]
private theorem N9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (Kw:f.k i<=3):
  i∈DY6 f↔BhR f i=2\/BhR f i=4:=by
 interval_cases k:f.k i<;>by_cases ex:yY f i<;>simp[DY6,BhR,k,ex]
private theorem NL {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I)
  (Kw:f.k i<=3) (ex:i∈DY6 f):
  (BhR f i=2/\CLs f i=4)\/(BhR f i=4/\CLs f i=1):=by
 have h:=(Finset.mem_filter.mp ex).2
 rcases h.1 with one|two
 .exact Or.inl ⟨by simp[BhR,one,h.2],by simp[CLs,one]⟩
 .exact Or.inr ⟨by simp[BhR,two,h.2],by simp[CLs,two]⟩
private theorem N7 {J:Type*} [Fintype J] (a b:J->ℕ):
  ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
 simp only[Nat.cast_sum,Finset.sum_sub_distrib]
theorem Jpg {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q)
  (Kw:∀ i,f.k i<=3) (H:ℕ) (hT:H<=q*p.AAq) (Mp:4<=p.J+p.s)
  (N0:∀ i,q*(p.s+2*ABd p f i)<=q*p.AAq+1)
  (N1:∀ i,q*(p.s-1+2*(ABd p f i-f.k i))<=q*p.AAq-H+1):
  let T:=q*p.AAq
  let R:=↥(AZg f)
  let E:=↥(DY6 f)
  ((∑ i,Fintype.card (sS (ABd p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (sS (ABd p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
   (∑ r:R,Fintype.card (ubo.ARz (DZQ p f r.val) p.s (ATl p f r.val) p.J q
    (T+p.s*H)):ℕ)+
   Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=>ATl p f e.val))-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=>ATl p f e.val) (fun e=>CLs f e.val))<=
   uxv p q H (CLp f):=by
 classical
 let T:=q*p.AAq
 let AIv:=AZg f
 let AS6:=DY6 f
 let R:=↥AIv
 let E:=↥AS6
 have pFee (i:I):
   (Fintype.card (sS (ABd p f i) p.s q T):ℤ)-
    Fintype.card (sS (ABd p f i-f.k i) (p.s-1) q (T-H))=C53 p q H (BhR f i):=by
  have A:=udb (ABd p f i) p.s q T (N0 i)
  have B:=udb (ABd p f i-f.k i) (p.s-1) q (T-H) (N1 i)
  obtain ⟨k,_,pri⟩:=F9R p f i (Kw i)
  unfold C53
  rw[k,pri]
  dsimp only[T] at A B ⊢
  zify [hT] at A B
  omega
 have rFee (i:I) (hi:i∈AIv):
   (Fintype.card (ubo.ARz (DZQ p f i) p.s (ATl p f i) p.J q (T+p.s*H)):ℤ)=
    CCh p q H (BhR f i):=by
  have selection:=(M5 f i (Kw i)).mp hi
  obtain ⟨o,m,pri⟩:=F9R p f i (Kw i)
  unfold CCh DZQ
  rw[ite_eq_left selection,m,pri,<-o]
  rcases selection with eq|eq<;>simp[eq,DmY,T]
 have rZero (i:I) (hi:i∉AIv):CCh p q H (BhR f i)=0:=by
  exact ite_eq_right (fun h=>hi ((M5 f i (Kw i)).mpr h))
 have eFee (i:I) (hi:i∈AS6):
   usa p.s (p.J+p.s) T H (ATl p f i) (CLs f i)=unv p q H (BhR f i):=by
  obtain ⟨_,m,_⟩:=F9R p f i (Kw i)
  rcases NL f i (Kw i) hi with ⟨a,b⟩|⟨a,b⟩<;>
   rw[<-m,a,b]<;>simp[unv,Bud,T]
 have eZero (i:I) (hi:i∉AS6):unv p q H (BhR f i)=0:=by
  have off:¬(BhR f i=2\/BhR f i=4):=
   fun h=>hi ((N9 f i (Kw i)).mpr h)
  simp[unv,(not_or.mp off).1,(not_or.mp off).2]
 have Lg:((∑ r:R,Fintype.card (ubo.ARz (DZQ p f r.val) p.s (ATl p f r.val) p.J q
    (T+p.s*H)):ℕ):ℤ)=∑ i,CCh p q H (BhR f i):=by
  simp only[Nat.cast_sum]
  rw[Finset.sum_coe_sort AIv
   (fun r:I=>(Fintype.card (ubo.ARz (DZQ p f r) p.s (ATl p f r) p.J q
    (T+p.s*H)):ℤ))]
  calc
   _=∑ i∈AIv,CCh p q H (BhR f i):=Finset.sum_congr rfl rFee
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>rZero i hi)
 have Lo:(Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=>ATl p f e.val)):ℤ)-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=>ATl p f e.val) (fun e=>CLs f e.val))<=
    ∑ i,unv p q H (BhR f i):=by
  simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
   <-Finset.sum_sub_distrib]
  calc
   _<=∑ i:E,unv p q H (BhR f i.val):=by
    apply Finset.sum_le_sum
    intro i _
    apply (S15 p.s (p.J+p.s) T H _ _ hT
     ((show CLs f i.val<=4 by unfold CLs;split_ifs<;>decide).trans Mp)).trans
    rw[eFee i.val i.property]
   _=∑ i∈AS6,unv p q H (BhR f i):=
    Finset.sum_coe_sort AS6 (fun i:I=>unv p q H (BhR f i))
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>eZero i hi)
 have pEq:((∑ i,Fintype.card (sS (ABd p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (sS (ABd p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
   ∑ i,C53 p q H (BhR f i):=by
  rw[N7]
  exact Finset.sum_congr rfl (fun i _=>pFee i)
 dsimp only
 dsimp only[T] at pEq Lg Lo
 rw[pEq,Lg]
 unfold uxv
 rw[<-HTw f (fun c=>C53 p q H c+CCh p q H c+unv p q H c)]
 simp only[Finset.sum_add_distrib]
 linarith only[Lo]
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz ubo
open umc up3 ujb udC
open ukL ueF ucZ
open ucF udR uda ueP uby uf8
open ucb ubQ ubY ujV
open uADb ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
private theorem On {AS7:Type} [Field AS7] [CharP AS7 2] (n:ℕ) (h:n<=5):
  Bounds ((X:AEG AS7)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial AS7)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG AS7))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem M8B {AS7:Type} [Field AS7] [CharP AS7 2]
  {AhU R E:Type*} [Fintype AhU] [DecidableEq AhU] [Fintype R] [Fintype E]
  {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:AhU ↪ AS7) (y:AhU->AS7[X]) (reg:R->AhU) (ex:E->AhU)
  (AZg:Finset AhU) (depth:ℕ)
  (k m b:AhU->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->AS7[X]) (F:Wa (Polynomial AS7))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:AS7[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L₀:E->AEG AS7) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L₀ i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L₀ i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=(X:AEG AS7)^(er r)*L₀ r)
  (rho:AS7[X]) (pn:rho≠0) (away:∀ i,rho.eval (x i)≠0) (depthE yL:ℕ)
  (Yw:W=yL+2*depthE*rho.natDegree)
  (FEm:∀ u:Ajn AS7 w W s q T,(BAr (A3Q d) (source q T u)).natDegree<=J ->
   u0J F rho depthE J (T+s*H) u=0 ->
   umZ (rho^(2*depthE))∣resultant F (source q T u) 1 s)
  (lY:∀j,yN (F.coeff 1) (x (ex j))=0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ARz (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (uwS depthE J s (T+s*H) rho.natDegree)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':Nd (Polynomial AS7)) (AkO:Finset AS7),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=yL+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z ∉ AkO,∀ (P:AS7[X]) (AGy:Finset AhU),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    IsCoprime rho (((ZG F z).coeff 1).eval P) ->
    yL<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,RA,proper,Bkh,ABd,rtests,etests⟩:=
  SMf hw hs hH hJB x y hy k m reg ex br (fun r=>m (reg r)) be
   fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun i=>(X:AEG AS7)^er i) L₀ db hd A6n
   (fun i=>On (er i) (er5 i)) hL lY (u0J F rho depthE J (T+s*H)) AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=AS7[X][X]) (F:=FractionRing AS7[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 exact RpC hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord AsU AsA u v rho pn away (2*depthE) yL Yw
  (FEm u Bkh RA) proper bound ABd rtests L₀ BTn etests
end ProximityPrize.SubmissionBinaryLower.uzs
end
end UnitBlockZ50Capture
