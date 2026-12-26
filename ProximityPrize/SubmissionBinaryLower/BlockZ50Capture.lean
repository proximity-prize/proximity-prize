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
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option maxHeartbeats 900000
theorem seed_pencil_generic_denominator6411 {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ → L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (primitive:∀ x:L,D.eval x=0 → U.eval x≠0∨V.eval x≠0)
  (a c:κ → L[X]) (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ E:Finset κ,E⊆S∧E.card≤ D.natDegree ∧
   ∀ z∈S,z∉E → IsCoprime D (U+C (t z)*V)∧D∣a z:=by
 classical
 let roots:=D.roots.toFinset
 let bad:=roots.image (fun x => -U.eval x/V.eval x)
 let E:=S.filter fun z => t z∈bad
 have ecard:E.card≤ bad.card:=Finset.card_le_card_of_injOn t
  (fun _ hz => (Finset.mem_filter.mp hz).2) (Set.injOn_of_injective inj)
 refine ⟨E,Finset.filter_subset _ _,ecard.trans ((Finset.card_image_le).trans
   ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
 intro z hz good
 have cop:IsCoprime D (U+C (t z)*V):=by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
  intro x
  simp only[aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_cases root:D.eval x=0
  ·right
   intro zero
   have van:U.eval x+t z*V.eval x=0:=by simpa using zero
   have vn:V.eval x≠0:=by
    intro v
    rw[v,mul_zero,add_zero] at van
    exact (primitive x root).elim (fun u => u van) (fun n => n v)
   have bt:t z= -U.eval x/V.eval x:=(eq_div_iff vn).mpr (by linear_combination van)
   apply good
   apply Finset.mem_filter.mpr ⟨hz,?_⟩
   apply Finset.mem_image.mpr
   exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots dn).mpr root),bt.symm⟩
  ·exact Or.inl root
 refine ⟨cop,cop.dvd_of_dvd_mul_left ?_⟩
 exact ⟨c z,identity z hz⟩
private theorem remove_common_factors {L:Type*} [Field L] [IsAlgClosed L]
  (D U V:L[X]) (dn:D≠0):∃ g d u v:L[X],g≠0∧d≠0∧D=g*d∧U=g*u∧V=g*v ∧
   ∀ x:L,d.eval x=0 → u.eval x≠0∨v.eval x≠0:=by
 classical
 obtain ⟨u',v',hu,hv,huv⟩:=extract_gcd U V
 let h:=gcd U V
 obtain ⟨d',h',hd,hh,hdh⟩:=extract_gcd D h
 let g:=gcd D h
 have gn:g≠0:=fun eq => dn (by simpa [g,eq] using hd)
 have d'n:d'≠0:=fun eq => dn (by simpa [eq] using hd)
 refine ⟨g,d',h'*u',h'*v',gn,d'n,hd,?_,?_,?_⟩
 ·change U=g*(h'*u'); rw[←mul_assoc,←hh]; exact hu
 ·change V=g*(h'*v'); rw[←mul_assoc,←hh]; exact hv
 intro x dx
 have elim1:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
  ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
 have elim2:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
  ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
 simp only[aeval_def,Algebra.algebraMap_self,eval₂_id] at elim1 elim2
 let n:=elim1.resolve_left (not_not_intro dx)
 rw[eval_mul,eval_mul]
 exact elim2.imp (mul_ne_zero n) (mul_ne_zero n)
theorem seed_pencil_primitive_cap6411 {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ] (S:Finset κ) (t:κ → L) (inj:Function.Injective t)
  (D U V:L[X]) (dn:D≠0) (max:ℕ) (many:D.natDegree< S.card)
  (a c:κ → L[X]) (an:∀ z∈S,a z≠0) (bound:∀ z∈S,(a z).natDegree≤ max)
  (identity:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ (d u v:L[X]) (E:Finset κ),d≠0∧d.natDegree≤ max∧E⊆S∧E.card≤ d.natDegree ∧
   (∀ z∈S,(u+C (t z)*v)*a z=d*c z)∧(∀ z∈S,z∉E → IsCoprime d (u+C (t z)*v)∧d∣a z):=by
 classical
 obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩:=remove_common_factors D U V dn
 have rep (z:κ) (hz:z∈S):(u+C (t z)*v)*a z=d*c z:=by
  have h:=identity z hz
  rw[dd,uu,vv] at h
  apply mul_left_cancel₀ gn
  linear_combination h
 obtain ⟨E,sub,card,good⟩:=seed_pencil_generic_denominator6411 S t inj d u v dn' prim a c rep
 have le:d.natDegree≤ D.natDegree:=natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ dn
 have alive:∃ z∈S,z∉E:=by
  by_contra! dead
  have all:S⊆E:=fun _ hz => dead _ hz
  have hcard:=Finset.card_le_card all
  omega
 obtain ⟨z,hz,keep⟩:=alive
 exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (an z hz)).trans
  (bound z hz),sub,card,rep,good⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
variable {K:Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000
private lemma dFrob4 (p:K[X]):(p^4).derivative=0:=by
 rw[derivative_pow]
 have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
 have h4:(4:K)=0:=by linear_combination 2*h2
 simp[h4]
private lemma expandReceiver (a c b t N:K[X]) (μ:K) (h:C μ*b^4=(a^3*(N*c)).derivative) :
  C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative:=by
 rw[show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,dFrob4,zero_mul,zero_add,←h]
 ring
theorem receiver_secant (a b c u v w x y z N:K[X]) (l m n μ:K) (hn:μ≠0)
  (r0:C μ*x^4=(a^3*(N*u)).derivative)
  (r1:C μ*y^4=(b^3*(N*v)).derivative)
  (r2:C μ*z^4=(c^3*(N*w)).derivative)
  (sec:C (l^4)*u*b*c+C (m^4)*v*c*a+C (n^4)*w*a*b=0) :
  C l*x*b*c+C m*y*c*a+C n*z*a*b=0:=by
 have f0:=expandReceiver a u x (b*c) N μ r0
 have f1:=expandReceiver b v y (c*a) N μ r1
 have f2:=expandReceiver c w z (a*b) N μ r2
 have cs (s:K) (h:K[X]):(C s*h).derivative=C s*h.derivative:=by simp
 have df:=congrArg Polynomial.derivative (show
   C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
   C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
   C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
  linear_combination (a*b*c)^3*N*sec)
 simp only[derivative_add,cs,derivative_zero] at df
 rw[←f0,←f1,←f2] at df
 simp only[map_pow] at df
 have frob (p q:K[X]):(p+q)^4=p^4+q^4:=by
  simpa using add_pow_char_pow p q 2 2
 have hpow:C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0:=by
  simp only[frob,mul_pow]
  linear_combination df
 exact (pow_eq_zero_iff (by decide:4≠0)).mp ((mul_eq_zero.mp hpow).resolve_left (C_ne_zero.mpr hn))
theorem coprime_den_square {L:Type*} [Field L] (a b u d:L[X]) (an:a≠0)
  (q:a∣b^2) (cop:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^2∣a:=by
 obtain ⟨g,ag⟩:=div
 have gn:g≠0:=fun hg => an (by simp[ag,hg])
 have dn:d≠0:=fun hd => an (by simp[ag,hd])
 have bg:b=g*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(g*u):=by rw[ag]; ring
 obtain ⟨k,hk⟩:=q
 have raw:d∣g*u^2:=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ gn
  calc
   g*(g*u^2)=(g*u)^2:=by ring
   _=b^2:=congrArg (fun p:L[X] => p^2) bg.symm
   _=a*k:=hk
   _=g*(d*k):=by rw[ag]; ring
 obtain ⟨l,hg⟩:=(cop.pow_right (n:=2)).dvd_of_dvd_mul_right raw
 exact ⟨l,by rw[ag,hg]; ring⟩
theorem raw_den_dvd_receiver_square (a c b N:K[X]) (μ:K) (hm:μ≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative):a∣b^2:=by
 classical
 have d2:a^2∣(a^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  refine ⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
  ring
 rw[←h] at d2
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[←pow_mul]
 exact unit.dvd_mul_left.mp d2
theorem coprime_den_cube (a b u d c N:K[X]) (μ:K) (hm:μ≠0) (an:a≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative)
  (cop:IsCoprime d u) (div:d∣a) (rep:u*a=d*b):d^3∣a:=by
 classical
 have sq:=coprime_den_square a b u d an (raw_den_dvd_receiver_square a c b N μ hm h) cop div rep
 obtain ⟨e,ae⟩:=sq
 have dn:d≠0:=fun hd => an (by simp[ae,hd])
 have en:e≠0:=fun he => an (by simp[ae,he])
 have be:b=d*e*u:=by
  apply mul_left_cancel₀ dn
  calc
   d*b=u*a:=rep.symm
   _=d*(d*e*u):=by rw[ae]; ring
 have ds:(d^6).derivative=0:=by
  rw[derivative_pow]
  have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
  have h6:(6:K)=0:=by linear_combination 3*h2
  simp[h6]
 have extracted:C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 dn)
  calc
   d^4*(C μ*(e*u)^4)=C μ*b^4:=by rw[be]; ring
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
   _=d^2*(e^3*(N*c)).derivative:=extracted
   _=e^2*(d^2*k):=by rw[hk]; ring
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
 have divide:d^2∣(e*(u^2))^2:=by
  rw[mul_pow]; exact unit.dvd_mul_left.mp step
 have du:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp divide
 obtain ⟨l,el⟩:=(cop.pow_right (n:=2)).dvd_of_dvd_mul_right du
 exact ⟨l,by rw[ae,el]; ring⟩
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private theorem fourth_add (a b:K):(a+b)^4=a^4+b^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
private theorem term_bound (l:K) (c a b:K[X]) (hc:c.natDegree≤4607926)
  (ha:a.natDegree≤413626) (hb:b.natDegree≤413626):(C l*c*a*b).natDegree≤5435178:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b)
 have u:=natDegree_mul_le (p:=C l*c) (q:=a)
 have v:=natDegree_C_mul_le l c
 omega
private theorem determinant_zero (A B C₀ a b c:K[X]) (l m n:K)
  (degA:A.natDegree≤4607926) (degB:B.natDegree≤4607926) (degC:C₀.natDegree≤4607926)
  (dega:a.natDegree≤413626) (degb:b.natDegree≤413626) (degc:c.natDegree≤413626)
  (T:Finset I) (many:5435178<3*T.card)
  (atSite:∀ i∈T,∃ y₀ y₁ y₂:K,
   (X-C (BinaryIRSProfile.domain i))^3∣A+a*C y₀ ∧
   (X-C (BinaryIRSProfile.domain i))^3∣B+b*C y₁ ∧
   (X-C (BinaryIRSProfile.domain i))^3∣C₀+c*C y₂∧l*y₀+m*y₁+n*y₂=0):
  C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*C₀*a*b
 have deg:Q.natDegree≤5435178:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (term_bound l A b c degA degb degc) (term_bound m B c a degB degc dega)))
    (term_bound n C₀ a b degC dega degb))
 have van (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3∣Q:=by
  obtain ⟨u,v,w,du,dv,dw,zero⟩:=atSite i hi
  have z:=congrArg (fun k:K=> (C k:K[X])) zero
  simp only[map_add,map_mul,map_zero] at z
  have total:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have same:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q:=by
   dsimp[Q]
   linear_combination a*b*c*z
  rwa [same] at total
 by_contra bad
 change Q≠0 at bad
 have h:=sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q bad (fun _=> 3) van
 have exactCount:T.card*3≤ Q.natDegree:=by simpa using h
 omega
private theorem source_degrees (D:KerD45Data) (hi:D.W_F≤5656500):
  (D.gj 0).natDegree≤4607926∧(D.gj 2).natDegree≤413626:=by
 have c:=D.natDegree_gj_le 0
 have a:=D.natDegree_gj_le 2
 change (D.gj 0).natDegree≤ D.W_F+1-1048575 at c
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at a
 omega
private theorem high_count {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw[←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
private theorem local_cube {D:KerD45Data} (mid:D.gj 1=0) (i:I) (hi:2≤ D.k i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=native_receiver_power D mid i
 rw[add_comm,←map_pow] at h
 exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans h
theorem zero_middle_seed_secant6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z₀ z₁ z₂:K} {P₀ P₁ P₂:K[X]} {A₀ A₁ A₂:Finset I}
  (d₀:NativeAt f z₀ P₀ A₀) (d₁:NativeAt f z₁ P₁ A₁) (d₂:NativeAt f z₂ P₂ A₂)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0):
  C ((z₁^q)^4-(z₂^q)^4)*d₀.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
  C ((z₂^q)^4-(z₀^q)^4)*d₁.D.gj 0*d₂.D.gj 2*d₀.D.gj 2+
  C ((z₀^q)^4-(z₁^q)^4)*d₂.D.gj 0*d₀.D.gj 2*d₁.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=> 2≤ d₀.D.k i
 have card:T.card=d₀.D.n2+d₀.D.n3:=by
  unfold T KerD45Data.n2 KerD45Data.n3
  exact high_count Finset.univ d₀.D.k
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 have plane:d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<514541:=by unfold wY at plane;omega
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have lo:=d₀.D.hWF_lo
 change 5242875≤ d₀.D.W_F+1 at lo
 have many:5435178<3*T.card:=by omega
 have hz:=d₀.generic_middle_zero clean mid
 have m₁:d₁.D.gj 1=0:=by rw[d₁.middle_specialization,hz,Polynomial.map_zero]
 have m₂:d₂.D.gj 1=0:=by rw[d₂.middle_specialization,hz,Polynomial.map_zero]
 have dh:d₀.D.W_F≤5656500:=by have:=low.degreeHi;omega
 have b₀:=source_degrees d₀.D dh
 have cap:f.WF≤5656500:=d₀.weight ▸ dh
 have b₁:=source_degrees d₁.D (d₁.weight.trans_le cap)
 have b₂:=source_degrees d₂.D (d₂.weight.trans_le cap)
 apply determinant_zero _ _ _ _ _ _ _ _ _ b₀.1 b₁.1 b₂.1 b₀.2 b₁.2 b₂.2 T many
 intro i hi
 have h₀:2≤ d₀.D.k i:=(Finset.mem_filter.mp hi).2
 have h₁:2≤ d₁.D.k i:=by rw[d₁.orders,←d₀.orders];exact h₀
 have h₂:2≤ d₂.D.k i:=by rw[d₂.orders,←d₀.orders];exact h₀
 refine ⟨(d₀.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube mid i h₀,
  local_cube m₁ i h₁,local_cube m₂ i h₂,?_⟩
 rw[d₀.received,d₁.received,d₂.received]
 simp only[fourth_add,mul_pow]
 ring
end
section
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private theorem cube_flat (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
 ring
theorem zero_middle_unshifted_receiver6411 (D:KerD45Data) (mid:D.gj 1=0)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (kill:op (D.gj 2) κ (Ndom*D.gj 0)=0): ∃ B:K[X],
  C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative ∧
  (∀ i:I,1≤ D.k i→B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) ∧
  4*B.natDegree≤3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree:=by
 obtain ⟨md,μn,_⟩:=locator_structure
 let a:=D.gj 2
 let c:=D.gj 0
 let Q:=a^3*(Ndom*c)
 have flat:L κ Q=0:=by change L κ (a^3*(Ndom*c))=0;rw[cube_flat,show op a κ (Ndom*c)=0 from kill,mul_zero]
 obtain ⟨A,B,parts⟩:=polynomial_fourth_components Q Ndom κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
 have der:=congrArg Polynomial.derivative parts
 simp only[derivative_add,derivative_mul,derivative_fourth,md,zero_add,mul_zero,add_zero] at der
 refine ⟨B,der.symm,?_,?_⟩
 ·intro i hi
  let x:=BinaryIRSProfile.domain i
  have dv:=native_receiver_power D mid i
  have vd:=(pow_dvd_pow (X-C x) (by omega:1≤2*D.k i-1)).trans dv
  rw[pow_one] at vd
  have zero:=dvd_iff_isRoot.mp vd
  have receiver:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have mz:Ndom.eval x=0:=locator_root i
  have val:=congrArg (fun p:K[X]=> p.eval x) der
  simp only[Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
   mul_zero,add_zero,zero_add] at val
  apply (iterateFrobenius_inj K 2 2)
  change (B.eval x)^4=(a.eval x*D.y i)^4
  rw[mul_pow]
  apply mul_left_cancel₀ μn
  have cz:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination receiver-CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw[cz] at val
  linear_combination -val
 ·have bd:=natDegree_derivative_le Q
  have qd:=natDegree_mul_le (p:=a^3) (q:=Ndom*c)
  have cd:=natDegree_mul_le (p:=Ndom) (q:=c)
  have eq:=congrArg natDegree der
  rw[natDegree_C_mul μn,natDegree_pow] at eq
  rw[natDegree_pow] at qd
  change 4*B.natDegree≤3*a.natDegree+Ndom.natDegree+c.natDegree
  change Q.natDegree≤3*a.natDegree+(Ndom*c).natDegree at qd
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
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
private theorem countHigh {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw[←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
theorem receiver_at_seed {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z z₀:K} {p p₀:K[X]} {A A₀:Finset I} (d₀:NativeAt f z₀ p₀ A₀)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0) (d:NativeAt f z p A):
  ∃ b:K[X],C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative ∧
   (∀ i:I,1≤ d.D.k i→b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) ∧
   4*b.natDegree≤3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw[d.middle_specialization,d₀.generic_middle_zero clean mid,Polynomial.map_zero]
 have cc:((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card=d₀.D.n2+d₀.D.n3:=by
  rw[d.orders,←d₀.orders]
  unfold KerD45Data.n2 KerD45Data.n3
  exact countHigh _ _
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 have plane:d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<514541:=by unfold wY at plane;omega
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have wf:d.D.W_F=d₀.D.W_F:=d.weight.trans d₀.weight.symm
 have hmin:=d.D.hWF_lo
 change 5242875≤ d.D.W_F+1 at hmin
 have load:2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card:=by
  rw[cc];change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_;omega
 obtain ⟨k,mh,kill⟩:=native_operator_zero d.D m load
 obtain ⟨κ,kd,krel⟩:=locator_operator_coefficient
 obtain ⟨md,μn,_⟩:=locator_structure
 have der:Ndom.derivative≠0:=by rw[md];exact C_ne_zero.mpr μn
 have eq:k=κ:=mul_right_cancel₀ der (mh.symm.trans krel)
 exact zero_middle_unshifted_receiver6411 d.D m k (by rw[eq];exact kd) mh kill
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T:Type*} [Field F] [Field T]
theorem divisor_interpolate (ι:F →+* T) (A:F[X][X]) (g:T[X]) (s:Finset F)
  (short: ∀ n:ℕ,(A.coeff n).natDegree< s.card)
  (good: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι) (t:F):
  g∣(A.map (evalRingHom t)).map ι:=by
 classical
 have interp (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
 have e:(A.map (evalRingHom t)).map ι =
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n
  have h:=congrArg (fun p:F[X]=> ι (p.eval t)) (interp n)
  simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
  simpa only [mul_comm] using h
 rw[e]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (good z hz) _
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6402MixedDegree ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)
end
section
open B6402SeedCoordinates B6401ResLineOrd B6407HomogeneousShear B6407GradedShear B6402QuotientSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
theorem generic_divisor_interpolate6411 {F L:Type*} [Field F] [Field L]
  (ι:F→+*L) (A:F[X][X]) (g:L[X]) (s:Finset F)
  (short: ∀ i:ℕ,(A.coeff i).natDegree< s.card)
  (good: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X])∣A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X])
 let w (z:F):=(Lagrange.basis s id z).map ι
 have identity:A.map (Polynomial.mapRingHom ι) = ∑ z∈s,C (w z)*B z:=by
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
theorem log_relation_at_odd6411 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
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
 have fact:t^m=t^(m-1)*t:=by rw[←pow_succ];congr 1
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
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
private theorem ordPower (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
theorem receiver_odd_exterior_pole (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1)
  (m:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  d.eval x=0∧4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have cn:c≠0:=fun hz=> cx (by simp[hz])
 have Nn:N≠0:=fun hz=> hx (by simp[hz])
 let Q:=a^3*(N*c)
 have Qn:Q≠0:=mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
 have od:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only[Q]
  rw[rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),ordPower _ _ an,
   rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
 obtain ⟨neq,dord⟩:=(derivative_local_orders x Q Qn).1 (by rw[od];omega)
 have bn:b≠0:=fun hz=> neq (by rw[←m,hz,zero_pow (by decide),mul_zero])
 have un:u≠0:=by
  intro hz
  rw[hz,zero_mul] at rep
  exact mul_ne_zero dn bn rep.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m
 change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
   rootMultiplicity_C,zero_add,ordPower _ _ bn,dord,od] at h
 have count:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
 constructor
 ·by_contra none
  rw[rootMultiplicity_eq_zero none] at count
  omega
 ·omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
end UnitGroupOfReceiverPoleCount6411

section UnitGroupOfZeroMiddleHybridDebt6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def pointClass {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Fin 6:=
 if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
  if f.k i=2 then (if exceptional f i then 4 else 3) else 5
noncomputable def classSites {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (c:Fin 6):=
 Finset.univ.filter fun i=> pointClass f i=c
noncomputable def classCount {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (c:Fin 6):=
 (classSites f c).card
def classOrder:Fin 6→ℕ:= ![0,1,1,2,2,3]
def classMiss (p:Plan):Fin 6→ℕ:= ![0,p.r,p.u,p.b,p.v,0]
def classPrimary (p:Plan):Fin 6→ℕ:=
 ![p.base+4*p.tilt,p.base+2*p.tilt+p.r,p.base+2*p.tilt+p.u,
   p.base+p.b,p.base+p.v,p.base+p.b+p.boost]
theorem classify_site {u₀ u₁:I→ K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I)
  (cap:f.k i≤3):
  classOrder (pointClass f i)=f.k i∧classMiss p (pointClass f i)=missed p f i ∧
   classPrimary p (pointClass f i)=primary p f i:=by
 interval_cases v:f.k i<;>by_cases e:exceptional f i <;>
  norm_num[pointClass,classOrder,classMiss,classPrimary,primary,missed,v,e,add_assoc]
private theorem sum_fibers {J M:Type} [Fintype J] [Semiring M] (classes:J→ Fin 6) (g:Fin 6→ M):
  (∑ i,g (classes i))=∑ c,((Finset.univ.filter fun i=> classes i=c).card:M)*g c:=by
 classical
 have h:=(Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ classes g).symm
 simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h
theorem sum_class {M:Type} [Semiring M] {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (g:Fin 6→ M):(∑ i,g (pointClass f i))=∑ c,(classCount f c:M)*g c:=
 sum_fibers (pointClass f) g
theorem class_counts {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (cap: ∀ i,f.k i≤3):
  classCount f 0=count f.k 0 ∧
  classCount f 1=(B6407LowTangent.regularOnes f).card ∧
  classCount f 2=(B6407BetaMarked.finiteOnes f).card ∧
  classCount f 3=(B6407MixedTotal.regular f).card ∧
  classCount f 4=B6407H16Total.exceptionalCount f ∧
  classCount f 5=count f.k 3:=by
 classical
 let E₂:Finset I:=Finset.univ.filter (fun i=> f.k i=2∧exceptional f i)
 have ex₂:E₂.card=B6407H16Total.exceptionalCount f:=by
  let two:=Finset.univ.filter (fun i:I=> f.k i=2)
  have eq:=Finset.card_filter_add_card_filter_not (s:=two) (exceptional f)
  have a:two.filter (exceptional f)=E₂:=by simp only[two,E₂,Finset.filter_filter]
  have b:two.filter (fun i=> ¬exceptional f i)=B6407MixedTotal.regular f:=by
   simp only[two,B6407MixedTotal.regular,Finset.filter_filter]
  rw[a,b] at eq
  unfold B6407H16Total.exceptionalCount count
  change E₂.card=two.card-(B6407MixedTotal.regular f).card
  omega
 have p (i:I) (c:Fin 6):
   pointClass f i=c ↔
    ![f.k i=0,f.k i=1∧¬exceptional f i,f.k i=1∧exceptional f i,
     f.k i=2∧¬exceptional f i,f.k i=2∧exceptional f i,f.k i=3] c:=by
  have h:=cap i
  fin_cases c<;>interval_cases k:f.k i<;>by_cases ex:exceptional f i <;>
   simp[pointClass,k,ex]
 have eq (c:Fin 6):
   classSites f c=![Finset.univ.filter (fun i=> f.k i=0),
    B6407LowTangent.regularOnes f,B6407BetaMarked.finiteOnes f,B6407MixedTotal.regular f,E₂,
    Finset.univ.filter (fun i=> f.k i=3)] c:=by
  fin_cases c <;>
   (simp only[classSites,B6407LowTangent.regularOnes,B6407BetaMarked.finiteOnes,
    B6407MixedTotal.regular,E₂,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    apply Finset.filter_congr
    intro i _
    exact p i _)
 unfold classCount count
 simp only[eq]
 exact ⟨rfl,rfl,rfl,rfl,ex₂,rfl⟩
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def primaryDebt (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 let m:=classPrimary p c
 let a:=m-classOrder c
 let T:ℤ:=q*p.seed
 (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
  ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*localMoment a (p.s-1))
def regularDebt (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=1∨c=3 then
  Fintype.card (B6402RegularSystem.Tests
   (classPrimary p c-(if c=1 then p.s else 0)) p.s (classMiss p c) p.J (q*p.seed+p.s*H))
 else 0
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407ZeroMiddle B6407P0Profile B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
private theorem mapsGCD (p q:K[X]) (x:L) (a:(p.map jK).eval x=0) (b:(q.map jK).eval x=0):
  ((EuclideanDomain.gcd p q).map jK).eval x=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 simp[a,b]
def ExteriorLoss6430 (D:KerD45Data) (r:ℕ):Prop:=
 ∃ B:Finset L,
  B.card≤ D.W_F-wY+1-fitLoad D ∧
  (denominator (D.gj 2)).natDegree≤ r+D.n0+(nativeFiniteOneSites D).card+
    B6407H16Total.nativeExceptional D+D.n3+B.card ∧
  ∀ x∈B,(∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map jK).eval x=0∧((D.gj 0).map jK).eval x=0
theorem odd_exterior_supply6411 (D:KerD45Data) (mid:D.gj 1=0):
  ∃ E:Finset L,
   ExteriorLoss6430 D E.card ∧
   ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
     (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0:=by
 classical
 let a:=(D.gj 2).map jK
 let c:=(D.gj 0).map jK
 let U:=a.roots.toFinset
 let O:=U.filter fun x=> a.rootMultiplicity x%2=1
 let node:I ↪ L:=⟨fun i=> jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let dom:=(Finset.univ:Finset I).map node
 let Good:=(O \ dom).filter fun x=> c.eval x≠0
 let Bad:=(O \ dom).filter fun x=> c.eval x=0
 let Occ:=Finset.univ.filter fun i:I=> (D.gj 2).eval (BinaryIRSProfile.domain i)=0
 let Sites₂:=Finset.univ.filter fun i:I=>D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let Sites₀:=Finset.univ.filter fun i:I=>D.k i=0
 let Sites₃:=Finset.univ.filter fun i:I=>3≤ D.k i
 have an:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
 have oCard:(denominator (D.gj 2)).natDegree=O.card:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero U (Finset.Subset.refl _)
  have e (x:L):a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0):=by split_ifs<;>omega
  change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
  rw[h]
  calc
   _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0:=Finset.sum_congr rfl (fun x _=> e x)
   _=_:=by rw[←Finset.sum_filter];simp[O]
 have away (x:L) (hx:x∉dom) (i:I):jK (BinaryIRSProfile.domain i)≠x:=
  fun eq=> hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
 have badPrice:Bad.card≤ D.W_F-wY+1-fitLoad D:=by
  apply exterior_content_card_le
  ·intro x hx;exact away _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  ·intro x hx
   obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
   have hO:=Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
   have ax:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
   apply mapsGCD _ _ _ ax
   apply mapsGCD _ _ _ _ cx
   simp[mid]
 have occBound:Occ.card≤ D.n0+(nativeFiniteOneSites D).card+B6407H16Total.nativeExceptional D+D.n3:=by
  have ineq:Occ⊆Sites₀∪nativeFiniteOneSites D∪Sites₂∪Sites₃:=by
   intro i hi
   have az:=(Finset.mem_filter.mp hi).2
   by_cases k0:D.k i=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
   by_cases k3:3≤ D.k i
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
   have fibre:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0:=
    (slope_fibre_zero_iff_of_positive i (by omega) (by omega)).mpr ⟨az,by simp[mid]⟩
   by_cases k1:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,fibre⟩)))
   exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,fibre⟩))
  have h₀:=Finset.card_le_card ineq
  have h₁:=Finset.card_union_le (Sites₀∪nativeFiniteOneSites D∪Sites₂) Sites₃
  have h₂:=Finset.card_union_le (Sites₀∪nativeFiniteOneSites D) Sites₂
  have h₃:=Finset.card_union_le Sites₀ (nativeFiniteOneSites D)
  have e₀:D.n0=Sites₀.card:=by unfold KerD45Data.n0;congr 1
  have e₂:B6407H16Total.nativeExceptional D=Sites₂.card:=by unfold B6407H16Total.nativeExceptional;congr 1
  have e₃:D.n3=Sites₃.card:=by unfold KerD45Data.n3;congr 1
  rw[e₀,e₂,e₃]
  omega
 have cov:O⊆Good∪Bad∪Occ.map node:=by
  intro x hx
  by_cases inside:x∈dom
  ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp inside
   have odd:=(Finset.mem_filter.mp hx).2
   have root:(a.eval (node i))=0:=(rootMultiplicity_pos an).mp (by omega)
   change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
   rw[eval_map_apply] at root
   have az:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=(jK).injective (by simpa using root)
   exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩,rfl⟩)
  ·have ff:=Finset.mem_sdiff.mpr ⟨hx,inside⟩
   by_cases cc:c.eval x=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
 have n:=Finset.card_le_card cov
 have h:=Finset.card_union_le (Good∪Bad) (Occ.map node)
 rw[Finset.card_map] at h
 have h':=Finset.card_union_le Good Bad
 refine ⟨Good,⟨Bad,badPrice,by omega,?_⟩,?_⟩
 ·intro x hx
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
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
private lemma q_injective (q:ℕ) (hq:q=1∨q=2):Function.Injective (fun z:K=> z^q):=by
 rcases hq with rfl|rfl
 ·intro z w h;simpa using h
 ·exact frobenius_inj K 2
theorem native_receiver_pencil_full6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (hq:q=1∨q=2) (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁:K} (h₀:z₀∈S) (h₁:z₁∈S)
  (sep:z₀≠z₁) (low:LowRepresentative (native z₀ h₀))
  (geom:B6407SmallGateOrdinary.Geometry f) (clean:MiddleStable f z₀)
  (mid:(native z₀ h₀).D.gj 1=0) (large:2*(f.WF-5242874)< S.card):
  ∃ (recv: ↥S→K[X]) (d u v:L[X]) (E:Finset (↥S)),d≠0∧3*d.natDegree≤ f.WF-5242874∧E.card≤ d.natDegree ∧
   (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
     (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
   (∀ z: ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
     d*(recv z).map jK) ∧
   (∀ z: ↥S,C (jK (Ndom.coeff 1))*((recv z).map jK)^4 =
     ((((native z.val z.property).D.gj 2).map jK)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative) ∧
   (∀ z: ↥S,z∉E→IsCoprime d (u+C (jK (z.val^q))*v)) ∧
   (∀ z: ↥S,z∉E→d^3∣((native z.val z.property).D.gj 2).map jK):=by
 classical
 let make (z:↥S):=receiver_at_seed (native z₀ h₀) low geom clean mid (native z.val z.property)
 let recv (z:↥S):=(make z).choose
 have recid (z:↥S):C (Ndom.coeff 1)*(recv z)^4 =
   (((native z.val z.property).D.gj 2)^3*(Ndom*(native z.val z.property).D.gj 0)).derivative:=
  (make z).choose_spec.1
 let t (z:K):=z^q
 let a (z:↥S):=(native z.val z.property).D.gj 2
 let c (z:↥S):=recv z
 let z0: ↥S:=⟨z₀,h₀⟩
 let z1: ↥S:=⟨z₁,h₁⟩
 let D:=C (t z₁-t z₀)*a z0*a z1
 let U:=C (t z₁)*c z0*a z1-C (t z₀)*c z1*a z0
 let V:=c z1*a z0-c z0*a z1
 let am (z:↥S):=(a z).map jK
 let cm (z:↥S):=(c z).map jK
 let tm (z:↥S):=jK (t z.val)
 have ti:Function.Injective t:=q_injective q hq
 have tmj:Function.Injective tm:=by
  intro z w h
  exact Subtype.ext (ti ((jK).injective h))
 have neq:t z₁-t z₀≠0:=sub_ne_zero.mpr (fun h=> sep (ti h).symm)
 have anz (z:↥S):a z≠0:=(native z.val z.property).D.g2_ne_zero
 have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):am z≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (anz z)
 have bound0 (z:↥S):(a z).natDegree≤ f.WF-5242874:=by
  have h:=(native z.val z.property).D.natDegree_gj_le 2
  change (a z).natDegree≤(native z.val z.property).D.W_F+1-5242875 at h
  rw[(native z.val z.property).weight] at h
  have exactSub (n:ℕ):n+1-5242875=n-5242874:=by omega
  exact (exactSub f.WF) ▸ h
 have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):(am z).natDegree≤ f.WF-5242874:=
  natDegree_map_le.trans (bound0 z)
 have dn:D≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr neq) (anz z0)) (anz z1)
 have size:(D.map jK).natDegree<(Finset.univ:Finset (↥S)).card:=by
  have h:=natDegree_mul_le (p:=C (t z₁-t z₀)*a z0) (q:=a z1)
  have h':=natDegree_C_mul_le (t z₁-t z₀) (a z0)
  have hb:=bound0 z0
  have hc:=bound0 z1
  rw[Finset.card_univ,Fintype.card_coe]
  apply lt_of_le_of_lt natDegree_map_le
  dsimp only[D]
  omega
 have ids (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):
   (U.map jK+C (tm z)*V.map jK)*am z=D.map jK*cm z:=by
  have quart:=zero_middle_seed_secant6411 (native z₀ h₀) (native z₁ h₁) (native z.val z.property)
   low geom clean mid
  have four (x y:K):(x-y)^4=x^4-y^4:=by
   simpa using sub_pow_char_pow x y 2
  have mu:Ndom.coeff 1≠0:=locator_structure.2.1
  have raw:=receiver_secant (a z0) (a z1) (a z) _ _ _ _ _ _ Ndom
   (t z₁-t z.val) (t z.val-t z₀) (t z₀-t z₁) (Ndom.coeff 1) mu
   (recid z0) (recid z1) (recid z) (by simpa only [four,t] using quart)
  change C (t z₁-t z.val)*c z0*a z1*a z+C (t z.val-t z₀)*c z1*a z*a z0 +
   C (t z₀-t z₁)*c z*a z0*a z1=0 at raw
  simp only[map_sub] at raw
  have rr:(U+C (t z.val)*V)*a z=D*c z:=by
   dsimp only[D,U,V]
   rw[map_sub]
   linear_combination raw
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,am,cm,tm] using
   congrArg (Polynomial.map jK) rr
 obtain ⟨d,u,v,E,dn',cap,_,exc,rep,good⟩:=seed_pencil_primitive_cap6411 Finset.univ tm tmj
  (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
  (f.WF-5242874) size am cm an bound ids
 have midata (z:↥S):C (jK (Ndom.coeff 1))*(cm z)^4 =
   ((am z)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative:=by
  have hm:=congrArg (fun p:K[X]=> p.map jK) (recid z)
  simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,←derivative_map] at hm
  exact hm
 have sq (z:↥S) (hz:z∉E):d^3∣am z:=
  coprime_den_cube (am z) (cm z) (u+C (tm z)*v) d _ _ (jK (Ndom.coeff 1))
   ((_root_.map_ne_zero jK).mpr locator_structure.2.1) (an z (Finset.mem_univ z)) (midata z)
   (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
   (rep z (Finset.mem_univ z))
 have live: ∃ z: ↥S,z∉E:=by
  by_contra! dead
  have h:(Finset.univ:Finset (↥S))⊆E:=fun z _=> dead z
  have cnt:=Finset.card_le_card h
  rw[Finset.card_univ,Fintype.card_coe] at cnt
  omega
 obtain ⟨z,hz⟩:=live
 have boundSq:=natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
 rw[natDegree_pow] at boundSq
 refine ⟨recv,d,u,v,E,dn',boundSq.trans (bound z (Finset.mem_univ z)),exc,?_,?_,midata,(fun z nz=> (good z (Finset.mem_univ _) nz).1),sq⟩
 ·intro label;exact (make label).choose_spec.2.1
 ·intro label;exact rep label (Finset.mem_univ _)
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L:Type*} [Field L] [CharP L 2]
private lemma mul_orders (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
private theorem order_derivative (x:L) (p:L[X]) (dn:p.derivative≠0):
  p.rootMultiplicity x≤ p.derivative.rootMultiplicity x+1:=by
 have pn:p≠0:=fun eq=> dn (by simp[eq])
 by_cases h:p.rootMultiplicity x%2=1
 ·have d:=(derivative_local_orders x p pn).1 h;omega
 ·have d:=(derivative_local_orders x p pn).2 (by omega)
  have e:=(le_rootMultiplicity_iff dn).mpr d
  omega
theorem generic_pole_order6411 (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (dx:d.eval x=0) (cop:IsCoprime d u)
  (der:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  4*d.rootMultiplicity x≤ a.rootMultiplicity x+1:=by
 have ux:u.eval x≠0:=by
  intro v
  obtain ⟨r,s,h⟩:=cop
  have e:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,dx,v,mul_zero,zero_add] at e
  exact zero_ne_one e
 have un:u≠0:=fun z=> ux (by simp[z])
 have bn:b≠0:=by
  intro z
  apply mul_ne_zero un an
  rw[rep,z,mul_zero]
 have cd:C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)
 have Qd:(a^3*(N*c)).derivative≠0:=der ▸ cd
 have Qn:a^3*(N*c)≠0:=fun hz=> Qd (by rw[hz,derivative_zero])
 have dh:=order_derivative x _ Qd
 have e:=congrArg (Polynomial.rootMultiplicity x) der
 rw[rootMultiplicity_mul cd,rootMultiplicity_C,zero_add,mul_orders _ _ bn] at e
 rw[rootMultiplicity_mul Qn,mul_orders _ _ an] at dh
 have re:=congrArg (Polynomial.rootMultiplicity x) rep
 rw[rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_eq_zero ux,zero_add,
  rootMultiplicity_mul (mul_ne_zero dn bn)] at re
 omega
theorem anchor_pole_persists6411 (a c N b d u a' c' b' u':L[X]) (μ x:L)
  (hn:μ≠0) (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1) (der:C μ*b^4=(a^3*(N*c)).derivative)
  (rep:u*a=d*b) (an':a'≠0) (cop:IsCoprime d u')
  (der':C μ*b'^4=(a'^3*(N*c')).derivative) (rep':u'*a'=d*b'):
  (X-C x)^a.rootMultiplicity x∣a':=by
 obtain ⟨dx,eq⟩:=receiver_odd_exterior_pole a c N b d u μ x hn an dn hx cx odd der rep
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
 have p:=generic_pole_order6411 a' c' N b' d u' μ x hn an' dn dx cop der' rep'
 apply (le_rootMultiplicity_iff an').mp
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open B6407GradedShear
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
theorem native_odd_fixed_jet6411 (ι:F→+*L) (a d:F[X][X]) (red:IsReduced a d)
  (G:Finset F) (short:∀ i:ℕ,(a.coeff i).natDegree< G.card) (z:F) (x:L)
  (an:((a.map (evalRingHom z)).map ι)≠0)
  (m:ℕ) (em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
  (odd:m%2=1) (en:2≤ m)
  (free:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι):
  ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
  ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
  ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0:=by
 let j:=Polynomial.mapRingHom ι
 let y:L[X]:=C x
 let t:L[X][X]:=X-C y
 have cdiv:=generic_divisor_interpolate6411 ι a ((X-C x)^m) G short free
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
  have gr':=_root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
  have gsp:(X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι:=by
   rw[←sp]
   simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using gr'
  have e:=(le_rootMultiplicity_iff an).mpr gsp
  omega
 obtain ⟨g,_,ag,ad⟩:=red.2.2
 have rel:d*a.derivative=d.derivative*a:=by rw[ad,ag];ring
 have mapped:=congrArg (Polynomial.map j) rel
 simp only[Polynomial.map_mul,←derivative_map] at mapped
 have e:(d.map j).eval y=0:=log_relation_at_odd6411 (a.map j) (d.map j) r y m odd ar rx mapped
 have ty:t.eval y=0:=by simp[t]
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have az:(a.map j).eval y=0:=by rw[ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
 refine ⟨az,?_,e⟩
 change (a.derivative.map j).eval y=0
 rw[←derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
  eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
noncomputable def exteriorChart6411 (e:K→+*L) (x:L):K[X][X]→+*L[X][X]:=
  (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
noncomputable def liftExterior6411 (e:K→+*L):
  BiPoly (Polynomial K) →+* BiPoly (Polynomial L):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))
theorem exterior_divisor_descends6411 (e:K→+*L) (rho:K[X]) (hr:rho.Monic)
  (roots:Finset L) (split:rho.map e=∏ a∈roots,(X-C a)) (b:ℕ)
  (Q:BiPoly (Polynomial K))
  (div: ∀ a∈roots,fibre a^(2*b)∣liftExterior6411 e Q):
  spatialEmbed6411 (rho^(2*b))∣Q:=by
 classical
 let χ:K[X]→+*L[X]:=Polynomial.mapRingHom e
 have comm:χ.comp C=C.comp e:=by ext u;simp[χ]
 have pp:spatialEmbed6411 ((rho.map e)^(2*b))=locator (Function.Embedding.refl L) roots b:=by
  rw[split,←Finset.prod_pow]
  simp[spatialEmbed6411,locator,fibre]
 have mapped:spatialEmbed6411 ((rho.map e)^(2*b))∣liftExterior6411 e Q:=by
  rw[pp]
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ h
   have hu:IsUnit (i-j):=(sub_ne_zero.mpr h).isUnit
   have huu:IsUnit (C i-C j):=by rw[←map_sub];exact hu.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub huu).map C).pow
  ·exact div
 change C (((rho.map e)^(2*b)).map C)∣Q.map (Polynomial.mapRingHom χ) at mapped
 change C ((rho^(2*b)).map C)∣Q
 rw[C_dvd_iff_dvd_coeff] at mapped ⊢
 intro j
 apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((hr.pow _).map C)).mp
 have h:=mapped j
 rw[coeff_map] at h
 have e1:(((rho^(2*b)).map C).map χ)=(((rho.map e)^(2*b)).map C):=by
  rw[Polynomial.map_map,comm,←Polynomial.map_map,Polynomial.map_pow]
 rw[e1]
 exact h
end
section
open B6402SeedCoordinates B6402PrimarySystem P64LineOrder
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
theorem exterior_shift_seed6411 (e:K→+*L) (p:Polynomial (Polynomial K))
  (x:L) (n l:ℕ):
  (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp only[Polynomial.map_add,map_add,coeff_add,hp,hq]
 | monomial j a=>
  induction a using Polynomial.induction_on' with
  | add a b ha hb=> simp only[map_add,Polynomial.map_add,coeff_add,ha,hb]
  | monomial i c=>
   simp only[Polynomial.map_monomial,
    Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
    taylor_coeff,hasseDeriv_monomial,eval_monomial]
   by_cases h:i=l
   ·subst l
    simp only[ite_true,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
   ·simp only[h,Ne.symm h,ite_false,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]
theorem exterior_shift_coord6411 (e:K→+*L) (Q:BiPoly (Polynomial K))
  (x:L) (j n l:ℕ):
  ((((lineShiftHom x 0 (liftExterior6411 e Q)).coeff j).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n:=by
 simpa [lineShiftHom,liftExterior6411,taylor_apply,coeff_map] using
  exterior_shift_seed6411 e (Q.coeff j) x n l
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401Params B6407ScaledShearPullback B6407ExteriorNative B6407ZeroMiddle B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
theorem native_odd_root_polynomial6411 (a b:K[X]) (an:a≠0):
  ∃ ρ:K[X],ρ.Monic∧(∀ x:L,((ρ.map jK).rootMultiplicity x≤1)) ∧
  (∀ x:L,(ρ.map jK).eval x=0↔(a.map jK).rootMultiplicity x%2=1∧(b.map jK).eval x≠0):=by
 classical
 let t:=denominator a
 let g:=EuclideanDomain.gcd t b
 have tn:t≠0:=(denominator_nonzero_and_relation a an).1
 have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨r,tr⟩:=gd
 have gn:g≠0:=fun z=> tn (by simp[tr,z])
 have rn:r≠0:=fun z=> tn (by simp[tr,z])
 let c:=r.leadingCoeff⁻¹
 have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr rn)
 let ρ:=C c*r
 have mon:ρ.Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr rn))
 have jn (p:K[X]) (n:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have ord (x:L):(g.map jK).rootMultiplicity x+(r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2:=by
  have e:=congrArg (fun v:K[X]=> (v.map jK).rootMultiplicity x) tr
  simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (jn g gn) (jn r rn))] at e
  exact e.symm.trans (reduced_leading_root_order jK a an x)
 have cc:(jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
 have ordr (x:L):(ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x:=by
  simp only[ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (jn r rn)),
   rootMultiplicity_C,zero_add]
 refine ⟨ρ,mon,(fun x=> by rw[ordr];have p:=ord x;omega),?_⟩
 intro x
 change (ρ.map jK).IsRoot x↔_
 rw[←rootMultiplicity_pos (jn ρ mon.ne_zero),ordr]
 have eq:=ord x
 constructor
 ·intro rpos
  have gr:(g.map jK).eval x≠0:=fun z=> by have q:=(rootMultiplicity_pos (jn g gn)).mpr z;omega
  have rt:(t.map jK).eval x=0:=by
   rw[tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (jn r rn)).mp rpos,mul_zero]
  refine ⟨by omega,?_⟩
  intro bx
  apply gr
  dsimp only[g]
  rw[EuclideanDomain.gcd_eq_gcd_ab]
  simp[rt,bx]
 ·rintro ⟨h,bx⟩
  have gx:(g.map jK).eval x≠0:=by
   intro z
   obtain ⟨l,v⟩:=gb
   apply bx
   rw[v,Polynomial.map_mul,eval_mul,z,zero_mul]
  rw[rootMultiplicity_eq_zero gx] at eq
  omega
private theorem deg_simple_of_subset {F:Type*} [Field F] [IsAlgClosed F] (r a:F[X])
  (rn:r≠0) (an:a≠0) (simple:∀ x:F,r.rootMultiplicity x≤1)
  (imp:∀ x:F,r.eval x=0→a.eval x=0):r.natDegree≤ a.natDegree:=by
 classical
 let R:=r.roots.toFinset
 let A:=a.roots.toFinset
 have sub:R⊆A:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx))))
 have low:=sum_multiplicities_eq_degree r R (Finset.Subset.refl R)
 have hj: ∑ x∈R,r.rootMultiplicity x ≤ ∑ x∈R,a.rootMultiplicity x:=by
  apply Finset.sum_le_sum
  intro x hx
  have e:=(rootMultiplicity_pos an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx)))
  exact (simple x).trans e
 have all:=sum_multiplicities_eq_degree a A (Finset.Subset.refl A)
 have compare: ∑ x∈R,a.rootMultiplicity x ≤ ∑ x∈A,a.rootMultiplicity x:=
  Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
 omega
theorem native_exterior_rho6411 (D:KerD45Data) (mid:D.gj 1=0):
  ∃ ρ:K[X],ρ.Monic∧ρ.natDegree≤(D.gj 2).natDegree∧(∀ x:L,(ρ.map jK).rootMultiplicity x≤1) ∧
   ExteriorLoss6430 D ρ.natDegree ∧
   ∀ x:L,(ρ.map jK).eval x=0→((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0:=by
 classical
 obtain ⟨E,count,each⟩:=odd_exterior_supply6411 D mid
 obtain ⟨ρ,mon,simple,eq⟩:=native_odd_root_polynomial6411 (D.gj 2) (Ndom*D.gj 0) D.g2_ne_zero
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have an:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
 have bound:ρ.natDegree≤(D.gj 2).natDegree:=by
  have bd:=deg_simple_of_subset (ρ.map jK) ((D.gj 2).map jK) rn an simple (by
   intro x hx
   have o:=((eq x).mp hx).1
   exact (rootMultiplicity_pos an).mp (by omega))
  simpa only [natDegree_map] using bd
 have sub:E⊆(ρ.map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨o,far,c⟩:=each x hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots rn).mpr
  apply (eq x).mpr
  refine ⟨o,?_⟩
  rw[Polynomial.map_mul,eval_mul]
  apply mul_ne_zero _ c
  unfold Ndom
  rw[Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (far i))
 have le:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
 rw[natDegree_map] at le
 obtain ⟨B,budget,tax,common⟩:=count
 refine ⟨ρ,mon,bound,simple,⟨B,budget,by omega,common⟩,?_⟩
 intro x hx
 obtain ⟨o,n⟩:=(eq x).mp hx
 rw[Polynomial.map_mul,eval_mul] at n
 refine ⟨o,?_,right_ne_zero_of_mul n⟩
 rintro i rfl
 have e:=B6407ExteriorNative.locator_root i
 apply left_ne_zero_of_mul n
 rw[eval_map_apply,e,map_zero]
end
section
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6401ListAndMCA (evalZBiPoly)
open B6401ContactKerD B6401QuotInterp B6407GradedShear B6407ScaledShearPullback B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
theorem spatial_eval_seed6411 (p:K[X][X]) (z:K) (x:L):
  ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
  ((p.map (evalRingHom z)).map jK).eval x:=by
 have sp:(p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
   (p.map (evalRingHom z)).map jK:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
 rw[←sp]
 have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
 simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm
theorem NativeAt.constant_specialization6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {p:K[X]} {A:Finset I} (h:NativeAt f z p A):
  h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z):=by
 have ev:h.D.f1.coeff 0=h.D.gj 0:=by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.f1_coeff_even 0
 have eq:h.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←h.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←ev,eq]
 simp only[evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem native_exterior_family6430 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (hq:q=1∨q=2) (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁:K} (h₀:z₀∈S) (h₁:z₁∈S)
  (sep:z₀≠z₁) (low:LowRepresentative (native z₀ h₀))
  (geom:B6407SmallGateOrdinary.Geometry f) (clean:MiddleStable f z₀)
  (mid:(native z₀ h₀).D.gj 1=0) (large:2*(f.WF-5242874)< S.card)
  (many:mixed q f.F+(f.WF-5242874)/3<S.card)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d):
  let D:=(native z₀ h₀).D
  ∃ ρ:K[X],ρ.Monic∧ρ.natDegree≤(D.gj 2).natDegree ∧
   (∀ x:L,(ρ.map jK).rootMultiplicity x≤1) ∧
   ExteriorLoss6430 D ρ.natDegree ∧
   ∀ x:L,(ρ.map jK).eval x=0 →
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧((D.gj 0).map jK).eval x≠0 ∧
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
    (d.map (Polynomial.mapRingHom jK)).eval (C x)=0:=by
 classical
 let n₀:=native z₀ h₀
 let a:=(f.F.coeff 1).coeff 4
 obtain ⟨ρ,mon,bounded,simple,count,good⟩:=native_exterior_rho6411 n₀.D mid
 obtain ⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,cop,_⟩:=
  native_receiver_pencil_full6411 hq S P Az native h₀ h₁ sep low geom clean mid large
 let z0: ↥S:=⟨z₀,h₀⟩
 let G:Finset K:=((Finset.univ:Finset (↥S)) \ E).image Subtype.val
 have gcard:G.card=S.card-E.card:=by
  rw[show G=((Finset.univ:Finset (↥S)) \ E).image Subtype.val from rfl,
   Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_univ,Fintype.card_coe]
 have room:mixed q f.F< G.card:=by rw[gcard];omega
 have μn:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr locator_structure.2.1
 have anz (z:↥S):((native z.val z.property).D.gj 2).map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (native z.val z.property).D.g2_ne_zero
 refine ⟨ρ,mon,bounded,simple,count,?_⟩
 intro x hx
 obtain ⟨odd,away,cx⟩:=good x hx
 have nx:(Ndom.map jK).eval x≠0:=map_locator_at x away
 let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
 have two:2≤ m:=by
  have key:=(receiver_odd_exterior_pole _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd (der z0) (rep z0)).2
  change 4*_+1=3*m at key
  omega
 have fixed (z':K) (hz:z'∈G):(X-C x)^m∣(a.map (evalRingHom z')).map jK:=by
  obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz
  subst z'
  have hh:s∉E:=(Finset.mem_sdiff.mp hs).2
  dsimp only[a]
  rw[←(native s.val s.property).leading_specialization]
  exact anchor_pole_persists6411 _ _ _ _ _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd
   (der z0) (rep z0) (anz s) (cop s hh) (der s) (rep s)
 have spec:n₀.D.gj 2=a.map (evalRingHom z₀):=n₀.leading_specialization
 have em:((a.map (evalRingHom z₀)).map jK).rootMultiplicity x=m:=by rw[←spec]
 have un:((a.map (evalRingHom z₀)).map jK)≠0:=by rw[←spec];exact anz z0
 have van:=native_odd_fixed_jet6411 jK a d red G (fun i=>(coefficient_mixed_height f.F q _ 1 4 i le_rfl).trans_lt room)
  z₀ x un m em odd two fixed
 have nz:((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0:=by
  intro z
  have eq:=spatial_eval_seed6411 ((f.F.coeff 1).coeff 0) z₀ x
  rw[z,eval_zero,←NativeAt.constant_specialization6411 n₀] at eq
  exact cx eq.symm
 exact ⟨away,cx,nz,van⟩
end
section
open B6401Params B6401ListAndMCA B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407NativeLabelAssembly B6407ZeroMiddle B6407GradedShear B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
theorem native_exterior_units6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I) (native:∀ z∈S,NativeAt f z (P z) (Az z))
  (z₀:K) {p₀:K[X]} {A₀:Finset I} (base:NativeAt f z₀ p₀ A₀)
  (mid:(f.F.coeff 1).coeff 2=0)
  (r:K[X]) (mon:r.Monic)
  (roots:∀ x:L,(r.map jK).eval x=0→((base.D.gj 0).map jK).eval x≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0):
  ∃ bad:Finset K,bad.card≤ r.natDegree*mixed q f.F ∧
   ∀ z∈S,z∉bad→IsCoprime r (((evalZContact f.F z).coeff 1).eval (P z)):=by
 classical
 let c:=(f.F.coeff 1).coeff 0
 let a:=(f.F.coeff 1).coeff 4
 let E:=(r.map jK).roots.toFinset
 let zeroSeeds (x:L):=S.filter fun z=> ((c.map (evalRingHom z)).map jK).eval x=0
 have rn:(r.map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have root (x:L) (hx:x∈E):(r.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 have cnt (x:L) (hx:x∈E):(zeroSeeds x).card≤ mixed q f.F:=by
  by_contra! large
  have short (n:ℕ):(c.coeff n).natDegree<(zeroSeeds x).card:=
   (coefficient_mixed_height f.F q _ 1 0 n le_rfl).trans_lt large
  have ev (z:K) (hz:z∈zeroSeeds x):X-C x∣(c.map (evalRingHom z)).map jK:=
   dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
  have div:=divisor_interpolate jK c (X-C x) (zeroSeeds x) short ev z₀
  apply (roots x (root x hx)).1
  rw[NativeAt.constant_specialization6411 base]
  exact dvd_iff_isRoot.mp div
 let bad:=E.biUnion zeroSeeds
 have price:bad.card≤ r.natDegree*mixed q f.F:=by
  have n:=Finset.card_biUnion_le (s:=E) (t:=zeroSeeds)
  have le:=Finset.sum_le_sum cnt
  have rc:E.card≤ r.natDegree:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[natDegree_map]))
  exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) rc))
 refine ⟨bad,price,?_⟩
 intro z hz good
 let nz:=native z hz
 have mid':nz.D.gj 1=0:=by rw[nz.middle_specialization,mid,Polynomial.map_zero]
 apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
 intro x
 simp only[aeval_def,eval₂_eq_eval_map]
 by_cases hx:(r.map jK).eval x=0
 ·right
  have xmem:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx)
  have cc:((c.map (evalRingHom z)).map jK).eval x≠0:=by
   intro zz
   exact good (Finset.mem_biUnion.mpr ⟨x,xmem,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
  have ax:((nz.D.gj 2).map jK).eval x=0:=by
   rw[nz.leading_specialization,←spatial_eval_seed6411,(roots x hx).2,eval_zero]
  have eq:nz.D.f1=(evalZContact f.F z).coeff 1:=by
   rw[←nz.contact]
   unfold KerD45Data.f1
   rfl
  rw[←eq,native_zero_middle_slope nz.D mid',eval_add,eval_mul,eval_C,eval_C,
   Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
   NativeAt.constant_specialization6411 nz]
  exact cc
 ·exact Or.inl hx
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
/-! ### `JetCap1` Exterior Structural Breaker (`64.19+`):
Proves `JetCap1 p n` (`n + i < j → (p.coeff j).coeff i = 0`) for the graded shear resultant
at exterior common roots of `((F.coeff 1).coeff 4)` and its derivative, cutting the imposed
exterior test slope in half again from `4*h` (`JetCap2`) to `2*h` (`j ≤ J + 3*s + 2*h`)
with the exact same intercept `J + 3*s`. -/
namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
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
variable {K₀:Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T:ℕ}
abbrev ExteriorTests2 (b J s cap deg:ℕ):=
 Σ h:Fin b,Fin (J+3*s+2*h.val+1) × Fin (cap+1) × Fin deg
noncomputable def exteriorTests2 (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (b J cap:ℕ):
  Global K₀ w W s q T →ₗ[K₀] (ExteriorTests2 b J s cap rho.natDegree→K₀):=
 LinearMap.pi fun ⟨h,j,l,i⟩=>
  (lcoeff K₀ i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2*h.val)).comp
   (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
    (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (nativeResMap6411 F))))))
theorem exteriorTests2_dvd (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hm:rho.Monic)
  (b J cap:ℕ) (u:Global K₀ w W s q T) (hu:exteriorTests2 F rho b J cap u=0)
  {h j l:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h) (hl:l≤ cap):
  rho∣hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l):=by
 by_cases one:rho=1
 ·rw[one];exact one_dvd _
 apply (modByMonic_eq_zero_iff_dvd hm).mp
 ext i
 rw[coeff_zero]
 by_cases hi:i < rho.natDegree
 ·exact congrFun hu ⟨⟨h,hh⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨l,by omega⟩,⟨i,hi⟩⟩
 ·exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))
theorem exteriorTests2_root {L₀:Type*} [Field L₀] (e:K₀ →+* L₀)
  (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hm:rho.Monic) (b J cap:ℕ)
  (u:Global K₀ w W s q T) (hu:exteriorTests2 F rho b J cap u=0)
  {h j l:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h) (hl:l≤ cap)
  {x:L₀} (hx:(rho.map e).eval x=0):
  (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0:=by
 obtain ⟨v,hv⟩:=exteriorTests2_dvd F rho hm b J cap u hu hh hj hl
 rw[taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,hx,zero_mul]
theorem exteriorTests2_card (b J s cap deg:ℕ):
  Fintype.card (ExteriorTests2 b J s cap deg) =
  (∑ h:Fin b,(J+3*s+2*h.val+1))*(cap+1)*deg:=by
 simp only[ExteriorTests2,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 simp only[Finset.sum_mul,Nat.mul_assoc]
private theorem exterior_swap_coeff2 {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,Polynomial.map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem exteriorTests2_low {L₀:Type} [Field L₀] [CharP L₀ 2] {H:ℕ}
  (e:K₀ →+* L₀) (F:ContactPoly (Polynomial K₀)) (rho:K₀[X]) (hr:rho.Monic)
  (b J:ℕ) (u:Global K₀ w W s q T) (hw:0<w) (height:B6402MixedDegree.mixed q F≤ H)
  (hu:exteriorTests2 F rho b J (T+s*H) u=0) {x:L₀} (hx:(rho.map e).eval x=0)
  {h j:ℕ} (hh:h<b) (hj:j≤ J+3*s+2*h):
  ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0:=by
 ext l
 rw[coeff_zero,exterior_shift_coord6411]
 by_cases good:l≤ T+s*H
 ·exact exteriorTests2_root e F rho hr b J (T+s*H) u hu hh hj good hx
 ·have hz:(Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0:=by
   ext a
   rw[coeff_zero,exterior_swap_coeff2]
   by_contra ne
   have z:=B6402RegularSystem.resultant_weight F (source q T u) q H T s height
    (source_bounds hw u).2.2.2 a j l ne
   simp only[zero_mul,zero_add,one_mul] at z
   omega
  rw[hz,Polynomial.map_zero,map_zero,coeff_zero]
end ExteriorTestsSlope2
section TightJetCap1
private def JetCap1 {R:Type*} [CommRing R] (p:R[X][X]) (n:ℕ):Prop:=
 ∀ (i j:ℕ),n+i<j→(p.coeff j).coeff i=0
private theorem jet1_add {R:Type*} [CommRing R] {p q:R[X][X]} {n:ℕ}
  (hp:JetCap1 p n) (hq:JetCap1 q n):JetCap1 (p+q) n:=by
 intro i j e;simp only[coeff_add,hp i j e,hq i j e,zero_add]
private theorem jet1_mul {R:Type*} [CommRing R] {p q:R[X][X]} {m n:ℕ}
  (hp:JetCap1 p m) (hq:JetCap1 q n):JetCap1 (p*q) (m+n):=by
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
 ·rw[hp _ _ h,zero_mul]
 ·rw[hq _ _ (by omega),mul_zero]
private theorem jet1_pow {R:Type*} [CommRing R] {p:R[X][X]} {n:ℕ}
  (hp:JetCap1 p n) (k:ℕ):JetCap1 (p^k) (k*n):=by
 induction k with
 | zero=>
  intro i j hj
  have pos:j≠0:=by omega
  have e:(1:R[X][X]).coeff j=0:=coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
  rw[pow_zero,e,coeff_zero]
 | succ k ih=> rw[pow_succ,Nat.succ_mul];exact jet1_mul ih hp
private theorem jet1_mono {R:Type*} [CommRing R] {p:R[X][X]} {m n:ℕ}
  (hp:JetCap1 p m) (h:m≤ n):JetCap1 p n:=by
 intro i j e;exact hp _ _ (by omega)
private theorem jet1_constant {R:Type*} [CommRing R] (p:R[X]):JetCap1 (C p:R[X][X]) 0:=by
 intro i j h
 have e:j≠0:=by omega
 simp[coeff_C,e]
private theorem jet1_Y {R:Type*} [CommRing R]:JetCap1 (X:R[X][X]) 1:=by
 intro i j h
 have e:j≠1:=by omega
 simp[coeff_X,Ne.symm e]
private theorem jet1_sum {R ι:Type*} [CommRing R] (s:Finset ι) (p:ι→R[X][X]) (n:ℕ)
  (h: ∀ a∈s,JetCap1 (p a) n):JetCap1 (∑ a∈s,p a) n:=by
 intro i j b
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero (fun a ha=> h a ha i j b)
private theorem jet1_scored_block {R:Type*} [CommRing R] (A B₁ lin:R[X][X]) (c:R[X])
  (J s d e k:ℕ) (free:JetCap1 A 4) (slope:JetCap1 B₁ 2) (shear:JetCap1 lin 3)
  (edge:e=d-J) (grade:d≤ J+s) (kr:k+e≤ s) (kn:k+e≤ d):
  JetCap1 (C c*lin^e*A^k*B₁^(s-e-k)*(X:R[X][X])^(d-e-k)) (J+3*s):=by
 have h:=jet1_mul (jet1_mul (jet1_mul (jet1_mul (jet1_constant c) (jet1_pow shear e))
  (jet1_pow free k)) (jet1_pow slope (s-e-k))) (jet1_pow jet1_Y (d-e-k))
 apply jet1_mono h
 simp only[zero_add,Nat.mul_one]
 omega
private theorem padded_mul1 {R:Type*} [CommRing R] (F G H:R[X]) (n m:ℕ)
  (hn:G.natDegree≤ n) (hm:H.natDegree≤ m) (hf:F.natDegree≤1):
  resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m:=by
 let g:=G.natDegree
 let h:=H.natDegree
 have nr:n=g+(n-g):=by dsimp only[g];omega
 have mr:m=h+(m-h):=by dsimp only[h];omega
 have lhs:n+m=(g+h)+((n-g)+(m-h)):=by dsimp only[g,h];omega
 have mul:=resultant_mul_right F G H 1 hf
 rw[lhs,resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,mul]
 rw[nr,resultant_add_right_deg _ _ _ _ _ (by rfl:G.natDegree≤ g)]
 rw[mr,resultant_add_right_deg _ _ _ _ _ (by rfl:H.natDegree≤ h)]
 simp only[← nr,← mr,pow_add]
 ring
private theorem padded_pow1 {R:Type*} [CommRing R] (F H:R[X]) (n:ℕ)
  (hH:H.natDegree≤1) (hf:F.natDegree≤1):
  resultant F (H^n) 1 n=(resultant F H 1 1)^n:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,padded_mul1 F (H^n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
   ih,pow_succ]
private theorem diagonal_coeff1 {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ) (h:Homogeneous d G):
  G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k):=by
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro j
 by_cases e:j=d-k
 ·subst j;simp
 ·rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]
private theorem diagonal_vanish1 {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ)
  (h:Homogeneous d G) (dk:d<k):G.coeff k=0:=by
 apply Polynomial.ext
 intro j
 rw[h _ _ (by omega),coeff_zero]
private theorem mapped_homogeneous1 {R B:Type*} [CommRing R] [CommRing B] (φ:R →+* B)
  (G:R[X][X]) (d:ℕ) (h:Homogeneous d G):Homogeneous d (G.map (Polynomial.mapRingHom φ)):=by
 intro k j e
 simp only[coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]
private theorem res_mapped_shear1 {R:Type*} [CommRing R] [CharP R 2] (F:R[X][X][X])
  (a b:R[X]):resultant F (nativeLinear a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1:=by
 rw[resultant_deg1_char2]
 simp[Finset.sum_range_succ,nativeLinear,coeff_mul_X,add_comm]
private theorem mapped_line1 {R B:Type*} [CommRing R] [CommRing B] (φ:R →+* B) (a b:R):
  (nativeLinear a b).map (Polynomial.mapRingHom φ)=nativeLinear (φ a) (φ b):=by
 simp only[nativeLinear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom]
private theorem resolved_graded_jets1 {R:Type*} [CommRing R] [CharP R 2]
  (F G:R[X][X][X]) (a b:R[X]) (J s d e:ℕ)
  (linear:F.natDegree≤1) (gdeg:G.natDegree≤ s-e) (graded:Homogeneous (d-e) G)
  (ee:e=d-J) (es:e≤ s) (ds:d≤ J+s)
  (free:JetCap1 (F.coeff 0) 4) (slope:JetCap1 (F.coeff 1) 2)
  (shear:JetCap1 (C a*F.coeff 0+C b*X*F.coeff 1) 3):
  JetCap1 (resultant F (nativeLinear a b^e*G) 1 s) (J+3*s):=by
 classical
 let lin:=nativeLinear a b
 have ldeg:lin.natDegree≤1:=by
  dsimp only[lin,nativeLinear]
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  ·rw[natDegree_C];decide
 have lp:(lin^e).natDegree≤ e:=(natDegree_pow_le_of_le e ldeg).trans (by simp)
 change JetCap1 (resultant F (lin^e*G) 1 s) _
 have h:=padded_mul1 F (lin^e) G e (s-e) lp gdeg linear
 rw[Nat.add_sub_of_le es] at h
 rw[h,padded_pow1 F lin e ldeg linear,show resultant F lin 1 1=_ from res_mapped_shear1 F a b,
  resultant_deg1_char2,Finset.mul_sum]
 apply jet1_sum
 intro k hk
 have ks:k≤ s-e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 by_cases dk:k≤ d-e
 ·rw[diagonal_coeff1 G _ _ graded]
  have ej:=jet1_scored_block (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
   ((G.coeff k).coeff (d-e-k)) J s d e k free slope shear ee ds (by omega) (by omega)
  convert ej using 1<;>ring
 ·rw[diagonal_vanish1 G _ _ graded (by omega),zero_mul,zero_mul,mul_zero]
  intro i j _;simp
private theorem native_graded_jet1_cap {R F:Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
  (φ:F[X][X] →+* R[X]) (f:R[X][X][X]) (a:F[X][X]) (w W s q T J:ℕ) (hw:0<w)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→F)
  (linear:f.natDegree≤1) (free:JetCap1 (f.coeff 0) 4) (slope:JetCap1 (f.coeff 1) 2)
  (shear:JetCap1 (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 3):
  JetCap1 (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s):=by
 classical
 let Ds:=Grades w W s q T J a.natDegree (seedDegree a)
 let r:Ds→ℕ:=fun d=> cut J d.val.val
 let B (d:Ds):=(gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
 let H (d:Ds):=nativeLinear (φ a) (φ a.derivative)^(r d)*B d
 have term (d:Ds):JetCap1 (resultant f (H d) 1 s) (J+3*s):=by
  obtain ⟨_,sl,_,_⟩:=source_bounds hw
   (B6407GradedShear.extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i=> u ⟨d,i⟩))
  have gr:=diagonal_source hw (fun i=> u ⟨d,i⟩)
  change Homogeneous (d.val.val-r d) (gradedSlice a w W s q T J u d) at gr
  change (gradedSlice a w W s q T J u d).natDegree≤ s-r d at sl
  have rr:=d.property.2.1
  change r d≤ s at rr
  exact resolved_graded_jets1 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
   (natDegree_map_le.trans sl) (mapped_homogeneous1 φ _ _ gr) rfl rr
   (by dsimp only[r,cut] at rr;omega) free slope shear
 have gs:(gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d:Ds,H d:=by
  change (∑ d:Ds,nativeLinear a a.derivative^(r d)*gradedSlice a w W s q T J u d).map _=_
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,mapped_line1,H,B]
 rw[gs]
 have addRes:resultant f (∑ d:Ds,H d) 1 s = ∑ d:Ds,resultant f (H d) 1 s:=by
  simp only[resultant_deg1_char2,finsetSum_coeff,Finset.sum_mul]
  rw[Finset.sum_comm]
 rw[addRes]
 exact jet1_sum _ _ _ (fun d _=> term d)
private theorem chart_zero1 (e:K →+* L) (x:L) (p:K[X][X]):
  (exteriorChart6411 e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 0=_
 rw[taylor_coeff_zero,Polynomial.coe_mapRingHom]
private theorem chart_one1 (e:K →+* L) (x:L) (p:K[X][X]):
  (exteriorChart6411 e x p).coeff 1=(p.derivative.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 1=_
 rw[taylor_coeff,hasseDeriv_one,Polynomial.coe_mapRingHom,derivative_map]
private theorem slope_odd_coeffs1 (F:ContactPoly (Polynomial K)) (lin:F.natDegree≤1)
  (inv:contactDeriv F=0):(F.coeff 1).coeff 1=0∧(F.coeff 1).coeff 3=0:=by
 have d:=(contact_coefficients F lin inv).1
 have eq0:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 0) d
 have eq2:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 2) d
 simp only[coeff_derivative,coeff_zero] at eq0 eq2
 constructor
 ·simpa using eq0
 ·have cast:((2:ℕ):K[X][X])+1=1:=by rw[Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
  rw[cast,mul_one] at eq2
  exact eq2
theorem source_exterior_high_jetcap1 (e:K →+* L) (x:L) (F:ContactPoly (Polynomial K))
  (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
  (lin:F.natDegree≤1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree≤5)
  (f1:(F.coeff 1).natDegree≤4) (mid:(F.coeff 1).coeff 2=0)
  (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
      (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
      (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
  (w W s q T J:ℕ) (hw:1<w) (u:Global K w W s q T)
  (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J):
  JetCap1 ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J+3*s):=by
 let φ:=exteriorChart6411 e x
 let f:=F.map (Polynomial.mapRingHom φ)
 have Fcoef0 (k n:ℕ):((f.coeff k).coeff n).coeff 0 =
   ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_zero1]
 have Fcoef1 (k n:ℕ):((f.coeff k).coeff n).coeff 1 =
   ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_one1]
 have top (k:ℕ):(f.coeff k).natDegree≤(F.coeff k).natDegree:=by
  change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree≤_
  simp only[coeff_map,Polynomial.coe_mapRingHom]
  exact natDegree_map_le
 obtain ⟨one,three⟩:=slope_odd_coeffs1 F lin inv
 have fa (j:ℕ) (small:4<j):((f.coeff 0).coeff j).coeff 0=0:=by
  by_cases h:5<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)),coeff_zero]
  ·have z:j=5:=by omega
   rw[z,Fcoef0,contact_leading F lin inv]
   exact van.2.1
 have fb0 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 0=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  ·rw[Fcoef0]
   have cases:j=1∨j=2∨j=3∨j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[mid]
   ·simp[three]
   ·exact van.1
 have fb1 (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 1=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
  ·rw[Fcoef1]
   have cases:j=1∨j=2∨j=3∨j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[mid]
   ·simp[three]
   ·exact van.2.1
 have capA:JetCap1 (f.coeff 0) 4:=by
  intro i j hj
  cases i with
  | zero=> exact fa j (by omega)
  | succ i'=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),coeff_zero]
 have capB:JetCap1 (f.coeff 1) 2:=by
  intro i j hj
  match i with
  | 0=> exact fb0 j (by omega)
  | 1=> exact fb1 j (by omega)
  | i'+2=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))),coeff_zero]
 have den0:(φ d).coeff 0=0:=(chart_zero1 e x d).trans van.2.2
 have capLin:JetCap1 (C (φ d)*f.coeff 0+C (φ d.derivative)*X*f.coeff 1) 3:=by
  apply jet1_add
  ·intro i j hj
   rw[coeff_C_mul]
   match i with
   | 0=> rw[mul_coeff_zero,den0,zero_mul]
   | 1=>
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_succ]
    simp only[Finset.Nat.antidiagonal_zero,Finset.sum_singleton,den0,zero_mul,zero_add,fa j (by omega),mul_zero]
   | i'+2=>
    rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))),mul_zero,coeff_zero]
  ·exact jet1_mono (jet1_mul (jet1_mul (jet1_constant (φ d.derivative)) jet1_Y) capB) (by decide)
 obtain ⟨ci,cs,cw,ct⟩:=source_bounds (show 0<w by omega) u
 obtain ⟨v,ve⟩:=gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
 have bound:=native_graded_jet1_cap φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) capA capB capLin
 rw[ve] at bound
 have eq:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L))
  F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
 exact (congrArg (fun p:L[X][X][X]=> JetCap1 p (J+3*s)) eq).mp bound
end TightJetCap1
section DescentAndCapture
private theorem exterior_factorization_jetcap1 (r:K[X]) (mon:r.Monic)
  (simple: ∀ x:L,(r.map jK).rootMultiplicity x≤1):
  r.map jK = ∏ x∈(r.map jK).roots.toFinset,(X-C x):=by
 classical
 let p:=r.map jK
 have nd:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
  intro x
  rw[count_roots];exact simple x)
 change p=(p.roots.toFinset.val.map (fun x:L=> X-C x)).prod
 rw[Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
 exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)
private theorem shift_chart_spatial_jetcap1 (x:L) (Q:BiPoly (Polynomial K)) (n j:ℕ):
  ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n =
  ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n:=by
 apply Polynomial.ext
 intro l
 rw[exterior_shift_coord6411]
 rw[coeff_map]
 change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
 exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm
theorem native_exterior_factor_jetcap1 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (mid:(f.F.coeff 1).coeff 2=0)
  (W s T J depthE:ℕ)
  (ρ:K[X]) (mon:ρ.Monic) (simple: ∀ x:L,(ρ.map jK).rootMultiplicity x≤1)
  (root: ∀ x:L,(ρ.map jK).eval x=0 →
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
    (den.map (Polynomial.mapRingHom jK)).eval (C x)=0)
  (u:Global K wY W s q T)
  (cap:(changedOrdinate (shearRatio den) (source q T u)).natDegree≤ J)
  (tests:exteriorTests2 f.F ρ depthE J (T+s*mixed q f.F) u=0):
  spatialEmbed6411 (ρ^(2*depthE))∣resultant f.F (source q T u) 1 s:=by
 classical
 let G:=source q T u
 let Q:=resultant f.F G 1 s
 let e:=Polynomial.mapRingHom jK
 let FL:=mapCPoly e f.F
 let sourceL:=mapCPoly e G
 have ci:=source_bounds (wY:=wY) (by decide) u
 have lin:FL.natDegree≤1:=by
  dsimp only[FL,mapCPoly,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans f.slope.le
 have dg:sourceL.natDegree≤ s:=by
  dsimp only[sourceL,mapCPoly,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans ci.2.1
 have invF:contactDeriv FL=0:=by rw[← mapCPoly_contact,f.invariant,map_zero]
 have invG:contactDeriv sourceL=0:=by
  change contactDeriv (mapCPoly e G)=0
  rw[← mapCPoly_contact,show contactDeriv G=0 from ci.1,map_zero]
 have equiv:resultant FL sourceL 1 s=liftExterior6411 jK Q:=by
  exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 s
   (liftExterior6411 jK)
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset
  (exterior_factorization_jetcap1 ρ mon simple) depthE
 intro x hx
 have z:(ρ.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 obtain ⟨un,van⟩:=root x z
 have regular: ¬C ((X:L[X][X])-C (C x))∣FL.coeff 1:=by
  intro hyp
  rw[C_dvd_iff_dvd_coeff] at hyp
  have div:=hyp 0
  have zz:=dvd_iff_isRoot.mp div
  apply un
  change ((FL.coeff 1).coeff 0).eval (C x)=0 at zz
  simpa only [FL,mapCPoly,Polynomial.coe_mapRingHom,coeff_map,e] using zz
 have high:=source_exterior_high_jetcap1 jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
  wY W s q T J (by decide) u cap
 let QL:=resultant FL sourceL 1 s
 rw[← equiv]
 apply B6402RegularLocator.locator_of_tests FL sourceL x 0 depthE s QL.natDegree 0 lin dg invF invG regular
 ·change QL.natDegree≤ QL.natDegree+4*s;omega
 ·intro i j h;omega
 ·intro i hi j _ _
  rw[equiv]
  by_cases low:j≤ J+3*s+2*i
  ·exact exteriorTests2_low jK f.F ρ mon depthE J u (by decide) le_rfl tests z hi low
  ·rw[shift_chart_spatial_jetcap1]
   exact high (2*i) j (by omega)
end DescentAndCapture
end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear B6407NativeLabelAssembly
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow eval_linePow)
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6419ExteriorBreaker
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
end UnitGroupOfZeroMiddleHybridDebt6407

section UnitBlockZ50Capture
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def tailBillZ50 (s J T H depth d:ℕ):ℤ:=
 ∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))
def tailDebtZ50 (p:Plan) (q H:ℕ) (c:Fin 6):ℤ:=
 if c=2 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.u 4 else
 if c=4 then tailBillZ50 p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0
def classDebtZ50 (p:Plan) (q H:ℕ) (n:Fin 6→ℕ):ℤ:=
 ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)
theorem tail_bill_boundZ50 (s J T H depth d:ℕ) (hT:H≤ T) (hJ:d≤ J):
  (∑ i:Fin depth,(((testBox49 s J T H i.val).card:ℤ)-(auxBox49 s J T H d i.val).card))≤
   tailBillZ50 s J T H depth d:=by
 unfold tailBillZ50
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_le_sum
 intro i _
 unfold testBox49 auxBox49
 rw[card_box,card_box]
 have h:H≤ T+i.val*H:=hT.trans (Nat.le_add_right ..)
 have j:d≤ J+5*i.val:=hJ.trans (Nat.le_add_right ..)
 push_cast [Nat.cast_sub h,Nat.cast_sub j]
 have nn:0≤((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
 nlinarith only[nn]
private theorem class_regular {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
  i∈regularSites f↔pointClass f i=1∨pointClass f i=3:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[regularSites,pointClass,k,ex]
private theorem class_exceptional {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (cap:f.k i≤3):
  i∈exceptionalSites f↔pointClass f i=2∨pointClass f i=4:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[exceptionalSites,pointClass,k,ex]
private theorem class_tail_values {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (cap:f.k i≤3) (ex:i∈exceptionalSites f):
  (pointClass f i=2∧tailDegree f i=4)∨(pointClass f i=4∧tailDegree f i=1):=by
 have h:=(Finset.mem_filter.mp ex).2
 rcases h.1 with one|two
 ·exact Or.inl ⟨by simp[pointClass,one,h.2],by simp[tailDegree,one]⟩
 ·exact Or.inr ⟨by simp[pointClass,two,h.2],by simp[tailDegree,two]⟩
private theorem cast_sum_sub {J:Type*} [Fintype J] (a b:J→ℕ):
  ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
 simp only[Nat.cast_sum,Finset.sum_sub_distrib]
theorem native_debt_leZ50 {u₀ u₁:I→ K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (H:ℕ) (hT:H≤ q*p.seed) (Jroom:4≤ p.J+p.s)
  (roomA: ∀ i,q*(p.s+2*primary p f i)≤ q*p.seed+1)
  (roomB: ∀ i,q*(p.s-1+2*(primary p f i-f.k i))≤ q*p.seed-H+1):
  let T:=q*p.seed
  let R:= ↥(regularSites f)
  let E:= ↥(exceptionalSites f)
  ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
   (∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
    (T+p.s*H)):ℕ)+
   Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val))-
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
   classDebtZ50 p q H (classCount f):=by
 classical
 let T:=q*p.seed
 let R₀:=regularSites f
 let E₀:=exceptionalSites f
 let R:= ↥R₀
 let E:= ↥E₀
 have pFee (i:I):
   (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
    Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i):=by
  have A:=seeds_exact (primary p f i) p.s q T (roomA i)
  have B:=seeds_exact (primary p f i-f.k i) (p.s-1) q (T-H) (roomB i)
  obtain ⟨k,_,pri⟩:=classify_site p f i (cap i)
  unfold primaryDebt
  rw[k,pri]
  dsimp only[T] at A B ⊢
  zify [hT] at A B
  omega
 have rFee (i:I) (hi:i∈R₀):
   (Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):ℤ)=
    regularDebt p q H (pointClass f i):=by
  have selection:=(class_regular f i (cap i)).mp hi
  obtain ⟨o,m,pri⟩:=classify_site p f i (cap i)
  unfold regularDebt primaryTest
  rw[ite_eq_left selection,m,pri,←o]
  rcases selection with eq|eq<;>simp[eq,classOrder,T]
 have rZero (i:I) (hi:i∉R₀):regularDebt p q H (pointClass f i)=0:=by
  exact ite_eq_right (fun h=> hi ((class_regular f i (cap i)).mpr h))
 have eFee (i:I) (hi:i∈E₀):
   tailBillZ50 p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=tailDebtZ50 p q H (pointClass f i):=by
  obtain ⟨_,m,_⟩:=classify_site p f i (cap i)
  rcases class_tail_values f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
   rw[←m,a,b]<;>simp[tailDebtZ50,classMiss,T]
 have eZero (i:I) (hi:i∉E₀):tailDebtZ50 p q H (pointClass f i)=0:=by
  have off: ¬(pointClass f i=2∨pointClass f i=4):=
   fun h=> hi ((class_exceptional f i (cap i)).mpr h)
  simp[tailDebtZ50,(not_or.mp off).1,(not_or.mp off).2]
 have regEq:((∑ r:R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
    (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i):=by
  simp only[Nat.cast_sum]
  rw[Finset.sum_coe_sort R₀
   (fun r:I=> (Fintype.card (B6402RegularSystem.Tests (primaryTest p f r) p.s (missed p f r) p.J
    (T+p.s*H)):ℤ))]
  calc
   _=∑ i∈R₀,regularDebt p q H (pointClass f i):=Finset.sum_congr rfl rFee
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> rZero i hi)
 have exLe:(Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val)):ℤ)-
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) ≤
    ∑ i,tailDebtZ50 p q H (pointClass f i):=by
  simp only[ExceptionalRows49,ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
   ←Finset.sum_sub_distrib]
  calc
   _≤∑ i:E,tailDebtZ50 p q H (pointClass f i.val):=by
    apply Finset.sum_le_sum
    intro i _
    apply (tail_bill_boundZ50 p.s (p.J+p.s) T H _ _ hT
     ((show tailDegree f i.val≤4 by unfold tailDegree;split_ifs<;>decide).trans Jroom)).trans
    rw[eFee i.val i.property]
   _ = ∑ i∈E₀,tailDebtZ50 p q H (pointClass f i):=
    Finset.sum_coe_sort E₀ (fun i:I=> tailDebtZ50 p q H (pointClass f i))
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> eZero i hi)
 have pEq:((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
   ∑ i,primaryDebt p q H (pointClass f i):=by
  rw[cast_sum_sub]
  exact Finset.sum_congr rfl (fun i _=> pFee i)
 dsimp only
 dsimp only[T] at pEq regEq exLe
 rw[pEq,regEq]
 unfold classDebtZ50
 rw[←sum_class f (fun c=> primaryDebt p q H c+regularDebt p q H c+tailDebtZ50 p q H c)]
 simp only[Finset.sum_add_distrib]
 linarith only[exLe]
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
private theorem exterior_generic_power6419 {K₀:Type} [Field K₀] [CharP K₀ 2] (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K₀)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K₀)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K₀))^n).coeff 0) _ _ _ at b
 rw[← map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem interpolate_cleared_exterior6419Z50 {K₀:Type} [Field K₀] [CharP K₀ 2]
  {I₀ R E:Type*} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype E]
  {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I₀ ↪ K₀) (y:I₀→K₀[X]) (reg:R→I₀) (ex:E→I₀)
  (regularSites:Finset I₀) (depth:ℕ)
  (k m b:I₀→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→K₀[X]) (F:ContactPoly (Polynomial K₀))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K₀[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L₀:E→Fibre K₀) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L₀ i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L₀ i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=(X:Fibre K₀)^(er r)*L₀ r)
  (rho:K₀[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (depthE old:ℕ)
  (wide:W=old+2*depthE*rho.natDegree)
  (jetFactor: ∀ u:Global K₀ w W s q T,(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J →
   exteriorTests2 F rho depthE J (T+s*H) u=0 →
   spatialEmbed6411 (rho^(2*depthE))∣resultant F (source q T u) 1 s)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows49 E s JB T H be) +
    Fintype.card (ExteriorTests2 depthE J s (T+s*H) rho.natDegree) +
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K₀)) (excluded:Finset K₀),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ old+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s ≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z ∉ excluded,∀ (P:K₀[X]) (fits:Finset I₀),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
    old<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩:=
  interpolate_with_exterior_rows6411Z50 hw hs hH hJB x y hy k m reg ex br (fun r=> m (reg r)) be
   fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K₀)^er i) L₀ db hd hLne
   (fun i=> exterior_generic_power6419 (er i) (er5 i)) hL bad0 (exteriorTests2 F rho depthE J (T+s*H)) surplus
 have gs:=(source_bounds ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  B6407GradedShear.native_resultant_cap (R:=K₀[X][X]) (F:=FractionRing K₀[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2*depthE) old wide
  (jetFactor u capG paid) proper bound primary rtests L₀ exForm etests
end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end
end UnitBlockZ50Capture
