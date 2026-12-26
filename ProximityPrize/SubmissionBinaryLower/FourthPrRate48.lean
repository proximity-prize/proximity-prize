import ProximityPrize.SubmissionBinaryLower.FlexRebate60
import ProximityPrize.SubmissionBinaryLower.FlexMount60
import ProximityPrize.SubmissionBinaryLower.BlendRecover60
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.FlexCuts60
import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
section Batch68Line60
set_option linter.all false

section UnitFlexFarSite60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
open Projective47
/-- Away from the anchor divisor the auxiliary factor does not vanish. -/
theorem clearAux64 (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):ordK(x,U)=0:=by
  apply rootMultiplicity_eq_zero
  intro u
  have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
  rw[map_pow,eval_pow] at k
  exact pow_ne_zero _ rx k

/- The common pole yields simultaneous contact for all surviving labels.
Its extra numerator valuation comes from a single divisor of T. -/
include NL sd in
theorem pole64
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.excess60 (some x)≤((if t.tier.e=14 then ((-67/2):ℝ) else 3)*ordK(x,T)+(if t.tier.e=14 then (1361/100:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+unit60 t.tier.e*ordK(x,m.q):=by
  have z:token D (some x)=0:=by have := token_le D (some x);omega
  have ml:marksLow D T x=0:=by
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact off_marksLow D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[marksLow_eq,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,ml,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.shared60 n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,formT⟩:=sd.valT
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤ordK(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.labels):valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*ordK(x,T)+rootMultiplicity x G:=by
   rw[valueG,up,dn,form_place _ t.frame.hc (t.frame.sheet.pd i),orderSome (t.frame.fn i)]
   obtain ⟨C₀,M,cp,cm,eq⟩:=formT i
   exact valord60 x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,T):ℝ)≤k i j:=by
   apply kernel60 t.P t.Q _ W₀ x _ sd.detT
   intro l
   rw[capV,va l]
   omega
  have ke:N*N*ordK(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.tier.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.poleT67 n he (some x) (ordK(x,T)) (rootMultiplicity x G)
     (t.raw NL (some x)) p px va ke
   have ch':=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at ch'
   have bound:=rate (ordK(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast ch') gd
   unfold excess60
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   have drop (a b : ↥t.labels → ℕ) (u : ℕ) : capW a b u 0 = capV a b u := by
    funext i
    simp [capW]
   simp [he,unit60,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   simp only[coe_mapRingHom] at hg'
   linarith! only [bound,hg']
  simp only[if_neg he,zero_mul,add_zero]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+19*tord (μ T) (some x)+
    (if t.tier.e=13 then 543/25 else 12)*rootMultiplicity x G-
    (if t.tier.e=13 then 197/5 else 44)*ordK(x,T)≤3*(ordK(x,T):ℝ)+unit60 t.tier.e*ordK(x,m.q):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤ordK(x,T):=by exact_mod_cast gd
   unfold unit60
   split_ifs <;> linarith only[hc,hg,Nat.cast_nonneg (α:=ℝ) (ordK(x,T)),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  exact pay.trans e

include NL sd in
theorem finiteShare60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-67/2):ℝ) else 3)*ordK(x,T)+(if t.tier.e=14 then (1361/100:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.rebate60 NL sd rn rt aux x h
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   have nn':0≤unit60 t.tier.e*ordK(x,m.q):=by unfold unit60;split<;>positivity
   have nn68:0≤(if t.tier.e=14 then (1361/100:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split<;>positivity
   linarith only[t.leNet68 (some x),z,nn,nn',nn68]
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=clearAux64 ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.pole64 NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact (t.leNet68 _).trans (z.trans (le_add_of_nonneg_left nn))
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.finiteOne60 NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  have nn68:0≤(if t.tier.e=14 then (1361/100:ℝ) else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split<;>positivity
  linarith only [p,nn68]
/-- Every root of T is retained.  This equality allows the coefficient
of its degree to be negative in the global estimate. -/
theorem massT67 (tp:TInput47 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,point j=x
   case neg=>rw[token,off_marks D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have miss:¬2≤D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,marks_eq,badge,if_neg miss];omega
  have z:=sumRoot _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
include NL sd in
theorem finiteJoined60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.net68 (some x))≤lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*U.natDegree+((if t.tier.e=14 then ((-67/2):ℝ) else 3)*T.natDegree+(if t.tier.e=14 then (1361/100:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finiteShare60 NL sd m tp rn ur rt aux x (no x hx))
   have b:(∑x∈S₁,if x∈lowSet D then lowBase60 t.tier.e else 0)≤lowBase60 t.tier.e*D.n1:=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold lowBase60;split<;>norm_num)
    have c:S₁.filter (fun x=>x∈lowSet D)⊆lowSet D:=fun _ h=>(Finset.mem_filter.mp h).2
    apply Nat.cast_le.mpr
    refine (Finset.card_le_card c).trans ?_
    unfold lowSet n1
    exact Finset.card_image_le
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.massT67 tp
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem mergeJoined60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (fee:x≤lowBase60 k*n+(if k=13 then 25 else if k=14 then 39/2 else 55/2)*u+((if k=14 then ((-67/2):ℝ) else 3)*t+(if k=14 then (1361/100:ℝ) else 0)*g)-(if k=13 then 197/5 else if k=14 then 62329/1000 else 40)*b+unit60 k*(q:ℝ))
  (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 267/10 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+unit60 k*(l:ℝ)≤(if k=13 then 25 else if k=14 then 39/2 else 55/2)*(u:ℝ)+15*unit60 k*i+((if k=14 then ((-67/2):ℝ) else 3)*t+(if k=14 then (1361/100:ℝ) else 0)*g)-(if k=13 then 197/5 else if k=14 then 62329/1000 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowBase60 k*n:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+3*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;>linarith only[fee,sky,r',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem unmarkedJoined60
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.net68 x)+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-67/2):ℝ) else 3)*T.natDegree+(if t.tier.e=14 then (1361/100:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1:=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteJoined60 NL sd m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=roof_raised51 f H M t.ct dv
  rw[t.unmarkedSplit68]
  exact mergeJoined60 U.natDegree r.natDegree T.natDegree ix (cost D) (HeightSlack47 D ix)
   (Tloss47 D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ t.tier.e fee fin sky u
include NL sd in
theorem pricedJoined60
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.net68 x)
   ≤(if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-67/2):ℝ) else 3)*T.natDegree+(if t.tier.e=14 then (1361/100:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+37*D.n3+lowBase60 t.tier.e*D.n1:=by
  have a:=t.unmarkedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum60 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.net68)
  have lower:(∑x∈(places t.W).filter (fun x=>token D x=1),t.net68 x)≤
    ∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x:=
    Finset.sum_le_sum (fun x _=>t.leNet68 x)
  linarith only[a,b,c,lower]
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open B6401ContactKerD B6407Prefix Sections51.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace Outside
theorem billedFar60 {v:ℕ} (pos:0< Fintype.card I)
  (lo:13≤ e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v) ∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(zFlex60 e/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(zFlex60 e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:Repair g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have cap (i:I):3*a i+2*v+0*0≤ M i:=by simp[M,capV]
  have data:Inputs g B 4 e P Q a (demand a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧Seal g B 4 e P Q a (demand a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+demand a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold demand;omega]
   exact raw j
  have sh:fan54 P Q (fun _=>0) 3:=
   ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
  have q:=data.tangentFar60 (fun _=>by simp) sh re.trial (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (zFlex60 e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=fee68 (n:=n) (credit:=0) (z:=zFlex60 e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  linarith only[w]
end Outside
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem far60 (pos:0< Fintype.card I) (lo:13≤ e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((chart w H h x).coeff 4).eval 0=0) (top:((chart w J B x).coeff e).eval 0=0)
  (prim:(chart w H h x).map (evalRingHom 0)≠0)
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)≤ -1:=by
  have n:=chart_ne f.hSheet.gn w H x
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  unfold metric
  rw[pe]
  exact Outside.billedFar60 pos lo hi hd bd rn prim (f.posPrim x)
    (fun i=>uni_ne (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem topDiv60 {h f B g:BiPoly L} (j:Jet51 h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.aligned
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*Hxx51 h+f*dXBi h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with less|eq
   ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
theorem leadingDiv60 {A a:BiPoly K} {V:Finset RatK}
  (t:Survey D T ix b dL (a.map μ) (A.map μ)) (f:Twin s)
  (recov:Recovered d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=topDiv60 recov.jet D.f1_natDegree_eq fd bd ad (hmid44 f)
  rw[show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem farPoint60 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,point i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.excess60 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,off_marksLow D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
  have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (pair_good cop x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((chart W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.chart,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((chart W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
    rw[Push.chart,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have pay:=t.frame.far60 n t.tier.low t.tier.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show tord (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at pay
  exact pay
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFarSite60

section UnitFlexFarSum60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
def remote60 (D:KerD45Data) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,point i=x)∨(∃i,point i=x∧D.k i=1))∧(μ r).eval x≠0∧(μ T).eval x≠0
theorem remoteCard60 (rn:r≠0) (tn:T≠0):
  (denominator (D.gj 2)).natDegree≤(remote60 D r T).card+
    ((tags47 D).card+D.n0)+r.natDegree+T.natDegree:=by
  let O:=(μ (D.gj 2)).roots.toFinset
  let L₀:=Finset.univ.filter fun i:I=>D.k i=0
  let G:=((tags47 D) ∪ L₀).image point
  have upper:G.card≤(tags47 D).card+D.n0:=by
   unfold G n0
   exact Finset.card_image_le.trans (Finset.card_union_le (tags47 D) L₀)
  have mass:(denominator (D.gj 2)).natDegree≤O.card:=by
   rw[reduced_leading_degree_eq_odd_sum ι (D.gj 2) D.g2_ne_zero O (Finset.Subset.refl _)]
   exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2≤1 by omega)).trans (by simp)
  have sub:O⊆remote60 D r T∪G∪(μ r).roots.toFinset∪(μ T).roots.toFinset:=by
   intro x hx
   by_cases tx:(μ T).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
   apply Finset.mem_union_left
   by_cases rx:(μ r).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr rn)).mpr rx))
   apply Finset.mem_union_left
   by_cases st:∃i,point i=x
   case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
   obtain ⟨i,rfl⟩:=st
   by_cases low:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
   apply Finset.mem_union_right
   refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
   have q:((D.gj 2).map ι).eval (point i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   rw[point,eval_map_apply] at q
   have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
   simp only[L₀,tags47,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
   omega
  have roots (p:K[X]):(μ p).roots.toFinset.card≤p.natDegree:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
  refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots r))
theorem remoteSet60 (r:K[X]):
  remote60 D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
  intro x hx
  obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨t.leading60 m,?_⟩
  rcases off with off|⟨i,rfl,lo⟩
  ·rw[token,off_marks D off];omega
  rw[token,marks_eq,badge,if_neg (by omega:¬2≤D.k i)]
  omega
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL sd in
theorem finiteFarOne60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.excess60 (some x)+(if x∈remote60 D r T then (1:ℝ) else 0)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 25 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then (-15:ℝ) else 3)*ordK(x,T)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q))+(ordK(x,m.q):ℝ)/3:=by
  have fee:=t.finiteShare60 NL sd m tp rn ur rt aux x hx
  rw[t.net13 he] at fee
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
  split
  case isFalse=>exact add_le_add fee (by positivity)
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.finiteOne60 NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    rw[t.net13 he] at p
    have ze:ordK(point j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:ordK(point j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=clearAux64 ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,m.q))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.farPoint60 NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[Nat.cast_zero,mul_zero,sub_zero]
    rw[he];unfold unit60 lowBase60;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   exact add_le_add fee (by linarith only[q])
include NL sd in
theorem finiteFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.excess60 (some x))+(remote60 D r T).card≤lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then 25 else 55/2)*U.natDegree+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ)+(C₁:ℝ)/3 ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finiteFarOne60 NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.remoteSet60 r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈lowSet D then lowBase60 t.tier.e else 0)≤lowBase60 t.tier.e*D.n1:=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold lowBase60;split<;>norm_num)
    have c:S₁.filter (fun x=>x∈lowSet D)⊆lowSet D:=fun _ h=>(Finset.mem_filter.mp h).2
    apply Nat.cast_le.mpr
    refine (Finset.card_le_card c).trans ?_
    unfold lowSet n1
    exact Finset.card_image_le
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.massT67 tp
   split_ifs at a ⊢<;>linarith only[a,b,bound U,tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFarSum60

section UnitFlexSolve60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
theorem mergeRemote60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ)
  (fee:x+remote≤lowBase60 k*n+(if k=13 then 25 else 55/2)*u+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 197/5 else if k=14 then 121851/2000 else 40)*b+unit60 k*(q:ℝ)+(q:ℝ)/3)
  (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 267/10 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+unit60 k*(l:ℝ)≤(if k=13 then 25 else 55/2)*(u:ℝ)+15*unit60 k*i+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 197/5 else if k=14 then 121851/2000 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowBase60 k*n+(7*(a:ℝ)-2097166+8*((f:ℝ)+n))/3:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+3*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have qb:(q:ℝ)≤7*(a:ℝ)-2097166+8*((f:ℝ)+n):=by
    have bn:(q:ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n):=by omega
    exact_mod_cast bn
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;>linarith only[fee,sky,qb,r',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem unmarkedFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1+
   ((7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1))/3+(tags47 D).card+
       D.n0+r.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteFar60 NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[t.net13 he,show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=roof_raised51 f H M t.ct dv
  rw[t.unmarkedSplit60]
  have z:=mergeRemote60 U.natDegree r.natDegree T.natDegree ix (cost D) (HeightSlack47 D ix)
   (Tloss47 D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (remote60 D r T).card t.tier.e fee fin sky u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(remote60 D r T).card+
    (((tags47 D).card:ℝ)+D.n0)+r.natDegree+T.natDegree:=by
   exact_mod_cast remoteCard60 rn t.tn (D:=D)
  linarith only[z,rem]
include NL sd in
theorem pricedFar60
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.excess60 x)
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+37*D.n3+lowBase60 t.tier.e*D.n1+
   ((7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1))/3+(tags47 D).card+
       D.n0+r.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.unmarkedFar60 NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum60 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.excess60)
  linarith only[a,b,c]
include NL sd in
theorem global60
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤7400) (hht:H₀≤4556880) (hs:ℓ+Tloss47 D T≤1477460):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=zFlex60 t.tier.e
  let η:ℝ:=etaFlex60 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-67/2):ℝ) else 3)*T.natDegree+(if t.tier.e=14 then (1361/100:ℝ) else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+37*D.n3+lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then ((7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1))/3+(tags47 D).card+
       D.n0+r.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*width'+η*(1477460-(ℓ:ℝ)-Tloss47 D T))-3*z^2*(w+2*width')≤
   budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/10 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   recovery60 t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Tloss47 D T≤1477460:=by exact_mod_cast hs
  intro w ht z η wh budget
  apply t.line60 (need60 D T ℓ) (budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/10 else 0)) (by unfold need60;linarith only[hn])
    (by unfold need60;linarith) (t.signal60 sd) width hht
  apply t.restore68 budget
  unfold budget
  by_cases he:t.tier.e=13
  ·simpa only [t.net13 he,if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] using t.pricedFar60 NL sd he (top he) f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  simpa only [if_neg he,add_zero] using t.pricedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Darboux51.Push
theorem flexPrice60 (t n m v b u z i a J τ tags ℓ hG limit G j:ℝ) (e:ℕ)
  (blo:b≤7400) (zm:z≤3600) (ub:u≤b) (hh:0≤hG) (tl:214000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:164225*t+61450*n+208900*m+81216*b+39966*z+63933*i+245685*J+3750*tags+412560*ℓ <
    228375*v+6375*u+3750*τ+166875*hG+625716*limit+50222471900)
  (p14:9878017*t+10986960*m+17935480*b+12901280*z+8777301*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+1500000*u+6278000*hG+52001280*limit+3086211760384)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=zFlex60 e
  let η:ℝ:=etaFlex60 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 25 else if e=14 then 39/2 else 55/2)*(u:ℝ)+15*Twin.unit60 e*i+((if e=14 then ((-67/2):ℝ) else 3)*z+(if e=14 then (1361/100:ℝ) else 0)*hG)-(if e=13 then 197/5 else if e=14 then 62329/1000 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+3*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+37*v+lowBase60 e*m+
   (if e=13 then ((7*(t:ℝ)-2097166+8*((n:ℝ)+m))/3+tags+
       n+b+z-τ) else 0)
  6*q*(ht+4*width'+η*(1477460-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/10 else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   recovery60 e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·norm_num[zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay
   linarith only[al,p13,gl,jhi,pay,pn,pm,pJ,pl]
  ·have k:=ge (by decide)
   norm_num[zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[al,p14,k,jhi,pay,il,tl,pn,pm,pJ,pl]
  ·have k:=ge (by decide)
   norm_num[zFlex60,etaFlex60,Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[blo,zm,ub,hh,al,p14,k,jhi,pay,il,tl,iu,pn,pm,pJ,pl]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
def Gate60 (t n m v b u z i J τ tags ℓ hG limit:ℕ):Prop:=
  (164225*t+61450*n+208900*m+81216*b+39966*z+63933*i+245685*J+3750*tags+412560*ℓ <
    228375*v+6375*u+3750*τ+166875*hG+625716*limit+50222471900) ∧
  (9878017*t+10986960*m+17935480*b+12901280*z+8777301*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+1500000*u+6278000*hG+52001280*limit+3086211760384)
end
section
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix limit ℓ:ℕ} {a A:BiPoly L}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
variable (t:Survey D T ix (r.natDegree-limit) dL a A)
include NL in
theorem solve60 (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+Tloss47 D T≤1477460)
  (db:limit≤r.natDegree)
  (gate:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit):False:=by
  have w:r.natDegree-limit+T.natDegree≤7400:=by have:=fund.mix;omega
  have h:H₀≤4556880:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  obtain ⟨p13,p14⟩:=gate
  apply flexPrice60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J t.tier.e
    _ _ _ (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤7400 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤3600 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:3520≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact_mod_cast p13
  exact_mod_cast p14
end Survey
end Field44
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexSolve60

section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
theorem roofNumbers60 {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem unitRoof60 (D:KerD45Data):JetRoof48 D 0∧Mirror49 D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.W_F-2*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 1
 have q:(Mi D 2).natDegree≤D.W_F-4*1048575:=by
  rw[h]
  exact D.two_mul_natDegree_Pj_le 2
 obtain ⟨a,b,c,d,e,f⟩:=roofNumbers60 (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (degABC D).1 (degABC D).2.1 rfl p q
 have sl:HeightSlack47 D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem unitInput60 (D:KerD45Data):TInput47 D 1∧Jet50 D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem unitLoss60 (D:KerD45Data):Tloss47 D 1=0:=by
 have:=Tloss47_t D (t:=1) one_ne_zero
 simpa using this
variable {P:K→ K[X]} {U:Finset K}
include N in
theorem slope60 {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem bound60 (D:KerD45Data) (p:K[X]) (pd:p.natDegree≤1048575):
 (liftH D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=degABC D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[liftH,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainBase60

section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {I₀ I₁ J₀ J₁:Type}
include N NL in
theorem plan60 (D:KerD45Data) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (S₀ T:ℕ) (st:4*T≤ S₀)
  (offer:Offer44 (cost D) (1:K[X]).natDegree
   (1:K[X]).natDegree 0 δ S₀ T (F.cost+R.cost) 0)
  (ok:
     ∀y∈U,earns44 F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  let m:K[X]:=1
  have md:m.natDegree≤(1:K[X]).natDegree:=le_rfl
  have tt (y:K) (hy:y∈U):Nonempty (Travel51 d D.f1 D.f0 1 m 1 (tag y)
    ((1:K[X]).natDegree+(1:K[X]).natDegree)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
   have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
   simp only[natDegree_one,add_zero,mul_zero]
   exact travel N (nativePlane51 D) (A y) 1 1 m (liftH D (A y) 1) _ (dy y hy).1 eq
    (by simpa only [map_one,one_pow,one_mul] using (hom51 D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
    (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
    (by simp[m]) (bound60 D _ (ad _ hy))
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+0) (4*1048575+cost D)
     (1:K[X]).natDegree (1:K[X]).natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero: (1:K[X])≠0)
  obtain ⟨W,wd,valid⟩:=(reserve44' NL span view F R (1:K[X]) m).add (Layout.pad68 Q tn mm ce mc pc)
  have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W≤ finrank K V:=Q.projSub_bound W
  rw[Layout.dim] at wd
  have rank:13*k< finrank K V:=by omega
  refine layout60 N D tag Q m V U dy many kp ?_ rank ce mc pc
  intro _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:equiv44 D.f1 D.f0 (tag y) dL:=by
   unfold equiv44
   rw[←liftRat_eval,←liftRat_eval,←(liftRat_d12 N NL _).1,←map_mul]
   exact congrArg (liftRat K L) ((dy y hy).1)
  have plan:=ok y hy
  rw[←dd] at plan
  exact pay44 N NL span view F R kp (one_ne_zero: (1:K[X])≠0) rfl trav (md.trans bw) (one_ne_zero: (1:K[X])≠0) (one_ne_zero: (1:K[X])≠0) rfl dy st
   (cut:=0) (by rw[dd];simp) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem plans60 (D:KerD45Data) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (de:δ≤4*0+2) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:Funds44 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
  (e:E₀+3*1477460=4*1048575+cost D+24080)
  (s:64815600+8*E₀≤ S₀+Debt) (sd:Debt≤101000)
  (tr:7339140+2*E₀+Debt≤ T+197000) (tmax:T≤12000000)
  (tax:Funds44.scheme52 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:
     ∀y∈U,earns44 P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
  (pay₁:
     ∀y∈U,earns44 P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7339140+2*E₀)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tax with a|b
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem tagInj60 (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem oneGraph60 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1601)):
 Graph47 D U P (fun _=>1) 1 1 1 1 0 (loss44 D ℓ 1):=by
 rw[loss44,unitLoss60,add_zero,add_comm 1601]
 exact Graph47.scalar inj deg graph fits
include N NL in
theorem recover60
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1601))
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=slope60 N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=oneGraph60 inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=window44 a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((tagInj60 inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok hw
 have tax:=tax44 a ok tr hw band de c₀ c₁
 have time:7339140+2*chosenE D+(debt44 D ℓ 1 1 1+width)≤Z₀+197000:=by
  have tm:=ok.time
  clear * - tm tr e₀ hw band
  unfold debt44
  unfold drag52 at tr band
  omega
 have d₀:=fun (y:K) (hy:y∈W)=>credit44 a ok f top de (sw hy) (by omega) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=plans60 N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (chosenE D) (amount44 D ℓ 1 1 1 0 width) Z₀ (debt44 D ℓ 1 1 1+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax tax
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainRecover60

section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem unitGcd60 (D:KerD45Data):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {ℓ:ℕ} {s:KerD45Syzygy D}
theorem nodes60 (D:KerD45Data):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Node50 D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem price60 (ct:ChartNative47 D) (input:AbInput47 s) (le:ℓ≤D.n0)
 (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {loss:ℕ} (small:loss≤gapLoss63 D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤343376128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 Ready44 s 1 1 1 0 0 ℓ∧(Criteria60 (cost D) (313581+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0) ∧
 Gate60 (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (denominator (D.gj 2)).natDegree (tags47 D).card loss 0 0:=by
 have mu63:=input.mu63
 have high:=input.high49
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have width:=nodeLimit51 (r:=1) (U:=1) f fc tp jet ct (nodes60 D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have wide:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=LinearJet.Pencil.move_core47 (D:=D) (T₀:=1) (by simp)
  have:= (degABC D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have bad:4300000000000+1600000000*δ≤343376128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66
  split_ifs at bad66 <;> omega
 have base:4300000000000≤343376128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad pos
  omega
 have cash:=unitCash65 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (off s).card (by clear * - mu63; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap wide (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear * - tail; omega) dg base
 have blend:=scalarBlend60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap wide (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tail; omega) dg δ pos gl bad
 have splitLoss:loss=0∨4*loss+cost D≤313581+2*D.n3:=by
  have h:=gapLoss63_or D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=scalarCuts60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss δ
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap (by clear * - tail; omega) dg (by clear * - sh; omega) (by exact_mod_cast splitLoss) pos gl bad66
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - tlo;omega⟩
 ·rw[unitGcd60,natDegree_one,unitLoss60];exact_mod_cast res
 ·rw[natDegree_one,unitLoss60];exact_mod_cast lim
 ·rw[natDegree_one,unitLoss60];exact_mod_cast time
 ·obtain ⟨j,price⟩:=rates60 (cost D) (313581+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0 (by simpa only [mul_zero,add_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using price⟩
 unfold Gate60
 simp only[mul_zero,add_zero]
 exact_mod_cast gate
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainPrice60

section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem field60 {loss:ℕ} (sloss:loss≤D.n0)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1601))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477460≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ)
 (t:Twin s) (fc:t.C0.derivative=0)
 (pr:Criteria60 (cost D) (313581+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:Recovered d D.f1 D.f0 A a 1300 V)
    (k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    Joined60 D 1 1 1 loss k.P k.Q:=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=recover60 N NL ct cap inj deg graph fits many ok
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=tagInj60 inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels taginj (ts.trans sv)
 have large:72000000≤Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
    y i=liftRat K L (φ (P i)) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote (p:=P i) (q:=1*1) N NL (by simp) (by simp) (slope60 N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.funds.thi
 obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤348502 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (taginj (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have sh:=c.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have costs:=roofCost60 (r:=1) (U:=1) ct cap t fc tp jet (nodes60 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=oneGraph60 inj deg graph fits
 obtain ⟨h,_⟩:=globalBound60 (limit:=0) (credit:=cost D) (fee:=313581+2*D.n3) (ℓ:=loss) NL gr ct s cap (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys large (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
      have paid:=income65 D A sz cap gap
      have part:(∑i∈A,unitFee60 D i)≤∑i∈fitsProjective47 D (P j) 1 1,unitFee60 D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,unitFee60 D i)=∑i∈A,unitFee60 D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi outside
        have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[unitFee60,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - paid part
      omega) costs
    (by rw[natDegree_one,unitLoss60,unitGcd60];exact pr) ok.funds c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=vert_of gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤348502 from tu.trans (by decide))
 have sh':=v.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=hres44 t ct recov e
 have hc:=(capNative51 ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←liftRat_eval]
   exact (_root_.map_ne_zero _).mpr (slope60 N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have hits (i:↥Y₀):hasHits D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((strong i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:Joined60 D 1 1 1 loss R S:=by
   have pole:∃G:L[X],G∣μ 1∧G∣μ (EuclideanDomain.gcd 1 (D.gj 0))∧∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀∧IsCoprime (μ 1) M ∧
      C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,pole⟩
   ·intro i
    have sig:=signalOne60 (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (strong i (ys i.property))
    simp only[wage,target_eq,marksLow_eq]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 exact ⟨V,A,a,recov,⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,hits,splitT,
    one_ne_zero,ct,cap⟩,j⟩
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem blocked60 {loss:ℕ} (sloss:loss≤gapLoss63 D) (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1601))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477460≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (input:AbInput47 s) (le:ℓ≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (bad:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤343376128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=price60 ct input le half quarter sloss δ pos gl bad
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.native_exists K
 obtain ⟨dL,NL⟩:=FifthJet.native_exists L
 obtain ⟨V,A,a,recov,k,sd⟩:=field60 N NL (sloss.trans (gapLoss63_le D)) ct cap inj deg graph fits mass strong many ok t fc pr
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 exact k.solve60 (limit:=0) NL sd (fun he=>Survey.leadingDiv60 k t recov he)
  t fc tp jet (nodes60 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.funds
  (by rw[unitLoss60];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,unitLoss60,unitGcd60];exact gate)
theorem priceAB60 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (input:AbInput47 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card) (subHalf:2*ℓ≤C₀.card) (sm:C₀.card≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C₀).card+(ℓ+1601))
 (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (many:59000000000≤U.card):
 343376128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-((D.n0:ℤ)-C₀.card)≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 -- Keep the count of omitted zero-order sites in the scalar payment.
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0; rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let loss:=min (gapLoss63 D) (ℓ+(D.n0-C₀.card))
 have sloss:loss≤gapLoss63 D:=min_le_left _ _
 have gl:2*(loss:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:loss≤ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear * - k subHalf sm
  omega
 have improve (y:K) (hy:y∈U):
   1477460≤(fitsProjective47 D (P y) 1 1 \ Z₀).card+loss:=by
  let A:=fitsProjective47 D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1479061≤(A \ C₀).card+(ℓ+1601):=fits y hy
  have k:1477460≤(A \ Z₀).card+gapLoss63 D:=(signal y hy).1
  change 1477460≤(A \ Z₀).card+loss
  unfold loss
  clear * - bound h k
  omega
 exact lt_of_not_ge (blocked60 (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
   (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   signal (fun y hy=>by rw[one_mul];exact (improve y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half quarter)
end Plain60
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitPlainClose60

section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem one_row (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤ (W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤ W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem area (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=one_row W T w (d+1) h
  nlinarith only[a,b]
theorem columns (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact area _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem scale_lb (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem scale_bill (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659364*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def crate (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,364799000,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10666
 many:reg+n3≤2097152
 joint1:j≤n1
 defic:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1477460+299000000
theorem ceiling {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem level_bounds (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r ∧
 10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
/-- The level already controls the number of active sites. -/
theorem funds_ceiling68 {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F≤12000000000000000:=by
 have up:=ceiling h
 have many:=h.many
 have lo:=(level_bounds F n j r reg n3 many).2
 omega
theorem fieldEnough {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(364799000+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(364799000+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(364799000+1)*100050*F+
    2500000*((3*(364799000+1)*11150*11151-11149*11150*11151)*n+
             (3*(364799000+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (level F n j r reg n3+364799000*r+20000*k) 1048575)<
 Fintype.card (Col (crate F n j r reg n3)):=by
 have c:=columns (crate F n j r reg n3)
 simp only[crate] at c ⊢
 rcases h with ⟨h1,h2,h3,h4,h56,h7,h9⟩
 obtain ⟨_,hhi⟩:=level_bounds F n j r reg n3 h56
 have hcap:1048575*2790≤level F n j r reg n3+364799000*r+20000*k+1:=by linarith only[a,hhi,h56]
 have mw:=rows_sizeW_eq 2790 (level F n j r reg n3+364799000*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4]
end
end
end ProximityPrize.SubmissionBinaryLower.Affine60
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 2000000
open Family47
def Paid60 (D:KerD45Data):Prop :=
 343376128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      (4300000000000+(if D.n0≤2000 then 0 else 300000000000))+20000000*(back49 D 1 1 1:ℤ)
def UnitPriceG60:Prop :=
 ∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s → Paid60 D
def PaidSubset64 (D:KerD45Data) (c:ℕ):Prop :=
 343376128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ c≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
theorem Area.price54 (ar:Area D) (l c:ℕ) (ps:Paid60 D ∨ PaidSubset64 D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:Ticket54 a B) (buy:Credit54 a l c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+1601)) s (B-7251) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+1601) s c:=by
 obtain ⟨ll,_,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 rcases ps with ps|ps
 · unfold Paid60 at ps
   clear * - ps ka sm ia
   split_ifs at ps ka <;> omega
 unfold PaidSubset64 at ps
 clear * - ps ka sm ia cc
 split_ifs at ps ka <;> omega
theorem layered51 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1601))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:Coupon54 l C.card B):
  U.card≤B:=by
 obtain ⟨a,tk,buy⟩:=ok
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(Paid60 D ∨ PaidSubset64 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl (gprice t)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold PaidSubset64
  clear * - p
  split_ifs at * <;> omega
 obtain ⟨s',q,b⟩:=pair.1.price54 l C.card pair.2 sm tk buy
 refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
 omega
theorem scalar51 (gprice:UnitPriceG60):ScalarLaw51:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5651500:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1601:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1477460≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,FullSignal67 d.D (fitsProjective47 d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=layered51 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ ⟨_,ticket54_0,by simp[Credit54]⟩
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open AlphaTerminalLog6430
def Account60 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop :=
 Price60 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (rebate49 D r (t^2*u)) ∧
 ((D.n0:ℚ)+D.n1+D.n3≤22832 ∧ (D.n0:ℚ)+D.n1≤18600 ∧
 ((D.W_F:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)≤341200)
def Terms60 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1374243970649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∧
   -1726396029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0
def TermsG68 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1275180797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∧
   -1825459202523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0
def TermsE68 (t n m v db dt du ix back j l g:ℤ):Prop:=
   1374243970649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∧
   -1732796029350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem Account60.bounds (ac:Account60 D r t u i):
  15*(r.natDegree+t.natDegree+i)+10*(D.n0+t.natDegree)+i≤160000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.1.span,by exact_mod_cast ac.1.few⟩
theorem Account60.paid (ac:Account60 D 1 1 1 0):Paid60 D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 unfold Paid60
 split <;> apply (Int.cast_le (R:=ℚ)).mp
 all_goals
  simp only[back49,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
  push_cast
  linarith only[p]
structure AccountB68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (1601+l+Tloss47 D t) g 510 →
  Terms60 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (rebate49 D r (t^2*u)) (Tloss47 D t) l g
theorem AccountB68.bounds (ac:AccountB68 D r t u i):
  15*(r.natDegree+t.natDegree+i)+10*(D.n0+t.natDegree)+i≤160000∧D.n0≤15000:=ac.base.bounds
structure AccountG68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (1601+l+Tloss47 D t) g 510 →
  TermsG68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (rebate49 D r (t^2*u)) (Tloss47 D t) l g
theorem AccountG68.bounds (ac:AccountG68 D r t u i):
  15*(r.natDegree+t.natDegree+i)+10*(D.n0+t.natDegree)+i≤160000∧D.n0≤15000:=ac.base.bounds
structure AccountE68 (D:KerD45Data) (r t u:K[X]) (i:ℕ):Prop where
 base : Account60 D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬Graph47.Ledger.shade49 D r t u i (1601+l+Tloss47 D t) g 510 →
  TermsE68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (rebate49 D r (t^2*u)) (Tloss47 D t) l g
theorem AccountE68.bounds (ac:AccountE68 D r t u i):
  15*(r.natDegree+t.natDegree+i)+10*(D.n0+t.natDegree)+i≤160000∧D.n0≤15000:=ac.base.bounds

private theorem limitG68 (t n m v db dt du ix back j:ℚ)
 (span:15*(db+dt+ix)+10*(n+dt)+ix≤160000)
 (area:n+m+v≤22832) (low:n+m≤18600) (rg:t+3*(n+m)≤341200)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1726396029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1825459202523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0:=by
 linarith

private theorem limitE68 (t n m v db dt du ix back j:ℚ)
 (span:15*(db+dt+ix)+10*(n+dt)+ix≤160000)
 (area:n+m+v≤22832) (low:n+m≤18600) (rg:t+3*(n+m)≤341200)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1726396029350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1732796029350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0:=by
 linarith

set_option maxHeartbeats 6000000 in
theorem Account60.split68 (ac:Account60 D r t u i) (tn:t≠0) :
 AccountB68 D r t u i ∨ AccountG68 D r t u i ∨ AccountE68 D r t u i:=by
 rcases ac.1.fixed68 (Tloss47 D t) (by positivity)
   (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t) with gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price60.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -338276128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Terms60
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price60.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -338276128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsG68
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitG68 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
 ·right; right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price60.work ac.1 (Tloss47 D t) l g (by positivity)
    (by exact_mod_cast Tloss47_t D tn) (by exact_mod_cast Tloss47_n D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  unfold Graph47.Ledger.shade49 back49 at no
  have x: -338276128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g≤0:=by
   clear * - no
   omega
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold TermsE68
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact limitE68 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast Tloss47_t D tn) p2
end
section
open Affine60
section
theorem directBound60 {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:Terms60 ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:15*(db+dt+ix)+10*(n+dt)+ix≤160000) (few:n≤15000)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1477460+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m ∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=level_bounds F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659364*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1477460+299000000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1477460+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace Slot47
variable (a:Slot47)
def past (k:List L):=a.d.keys.filter fun j=>j.length<k.length ∧
 ∀P:L[X],keyMatches k P→keyMatches j P
def mass60 (k:List L):=scale (a.d.wt k)
def pack60 (y:K):=a.d.keys.filter (a.scored y)
def value60 (y:K):=∑j∈a.pack60 y,a.mass60 j
def size60 :=∑j∈a.d.keys,a.mass60 j*(a.mass60 j+1)
theorem past_eq {y:K} {k:List L} (h:a.scored y k):
 (a.pack60 y).filter (fun j=>j.length<k.length)=a.past k:=by
 ext i
 simp only[pack60,past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem past_cnt {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.scored i k) (g:a.scored j k):
 (a.past k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[past])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem past_single (x:L):a.past [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem value_le (y:K):a.credit y≤5*a.value60 y:=by
 rw[points,value60,pack60,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>scale_lb _
theorem zero_value {y:K} (h:a.cnt y y≤0):a.value60 y=0:=by
 have g:a.pack60 y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.past_cnt m s s
  omega
 simp only[value60,g,Finset.sum_empty]
def sizeT60 (t:ℕ):=∑j∈a.d.keys,Fintype.card (TriangleT (a.mass60 j) t)
theorem sizeT_one (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (TriangleT (a.mass60 j) t)≤3*(t+1)*(a.mass60 j*(a.mass60 j+1)):=by
  have:=rows_sizeT_le (a.mass60 j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))
     ≤ 2500000*(3*(t+1)*(a.mass60 j*(a.mass60 j+1))):=Nat.mul_le_mul_left _ h1
   _ = 3*(t+1)*(2500000*(a.mass60 j*(a.mass60 j+1))):=by ring
   _ ≤ 3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (scale_bill _ (a.d.unit j hj))
   _ = 3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem sizeT_le (t:ℕ):2500000*(6*a.sizeT60 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.sizeT_one t hj
theorem sizeT_save_reg {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.sizeT60 364799000)+
  (3*(364799000+1)*213262500000+2500000*14099*14100*14101)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 364799000 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 14100 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem sizeT_save_three {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.sizeT60 364799000)+
  (3*(364799000+1)*450000000000+2500000*19999*20000*20001)≤
  3*(364799000+1)*100050*a.d.cost:=by
 unfold sizeT60 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 364799000 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=rows_sizeT_eq 20000 364799000 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
def center60 (v:Option L) (f g:List L→ L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.past k).card,∑j∈a.past k,a.mass60 j,a.mass60 k⟩
theorem through {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→ L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.center60 v f g k).atZ z)
    (a.past k).card (∑j∈a.past k,a.mass60 j) (a.mass60 k))
 (hit:∀k∈a.d.keys,a.scored i k→(X:L[X])^((a.past k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.value60 i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.pack60 i).card)
 apply Affine60.path a.mass60 List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.pack60 i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.past_eq s]
 exact ⟨ok _ m,hit _ m s⟩
end Slot47
namespace Graph47.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
def J60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
def threeSet60 (D:KerD45Data):Finset I:=
 Finset.univ.filter fun i=> D.k i=3
def oneLive60 (D:KerD45Data) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem oneLive_card60 (D:KerD45Data) (t:K[X]):(oneLive60 D t).card+Tloss47 D t=D.n1:=by
 unfold oneLive60 Tloss47 KerD45Data.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev Rows60 (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def marks60 (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).center60 z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem billT60 (M:Finset L):
 Affine60.billT 364799000 (b.marks60 f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).sizeT60 364799000)+
   Z₀.card*Fintype.card (TriangleT 11150 364799000)+
   Tloss47 D t*Fintype.card (TriangleT 20000 364799000):=by
 rw[Affine60.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.marks60 f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.marks60 f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=Tloss47 D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 364799000))=
   ∑v∈places M,(b.d v).sizeT60 364799000:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).sizeT60 364799000)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 364799000))
 rw[hL]
include w
theorem save60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).sizeT60 364799000))+
  (3*(364799000+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(364799000+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(364799000+1)*100050*b.funds M:=by
 let Creg:=3*(364799000+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(364799000+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(threeSet60 D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(threeSet60 D).card=D.n3:=by unfold threeSet60 KerD45Data.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).sizeT60 364799000))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).sizeT_save_reg mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).sizeT_save_three mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).sizeT_le 364799000
theorem price60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
 Affine60.billT B.T (b.marks60 f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+364799000*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnough a
 dsimp only[crate]
 rw[b.billT60,zn]
 have sv:=b.save60 w cl kcap
 have htn:=rows_sizeT_eq 11150 364799000 (by decide)
 have htj:=rows_sizeT_eq 20000 364799000 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11150 364799000))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(364799000+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11150 364799000))+D.n0*((11150-1)*11150*(11150+1))
      = D.n0*(6*Fintype.card (TriangleT 11150 364799000)+(11150-1)*11150*(11150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(Tloss47 D t*Fintype.card (TriangleT 20000 364799000))+Tloss47 D t*((20000-1)*20000*(20000+1))=Tloss47 D t*(3*20000*(20000+1)*(364799000+1)):=by
  calc 6*(Tloss47 D t*Fintype.card (TriangleT 20000 364799000))+Tloss47 D t*((20000-1)*20000*(20000+1))
      = Tloss47 D t*(6*Fintype.card (TriangleT 20000 364799000)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem insured60
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.marks60 f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured3_60
 (m:∀i∈threeSet60 D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈threeSet60 D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.mass60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem insured1_60
 (m:∀i∈oneLive60 D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈oneLive60 D t):
 ∃k,4050≤k∧∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold Slot47.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[marks60,Sum.elim_inl,Slot47.center60,Slot47.past_single,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem insured0_60 (i:I) (hi:i∈Z₀):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem insuredJ_60 (i:I) (hi:i∈J60 D t):
 ∃j,b.marks60 f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def bonus60 (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def tally60 (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).value60 i
 | some v=>(b.d (some v)).value60 i+bonus60 T 11150 v+bonus60 (J60 D t) 20000 v
def active60 (M:Finset L):= (M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem live60 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.tally60 T i (some v)):
 v∈b.active60 M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[tally60,Slot47.value60,Slot47.pack60,d,bonus60,no] at h
theorem active_size60 (M:Finset L)
 (h:Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.active60 M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.funds M:=by
  unfold funds
  rw[split_inf]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=funds_ceiling68 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem overlay60 {T:Finset I} (cost:ℕ) (grid:Finset.univ.image x⊆M):
 (∑v∈M,bonus60 T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold bonus60
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ x_inj,smul_eq_mul,mul_comm]
include w in
theorem credit60 (T:Finset I) (i:K):
 b.reward M i+5*(11150*T.card+20000*Tloss47 D t)≤
  5*(b.tally60 T i none+∑v∈M,b.tally60 T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).value60 i)] at z
 change b.reward M i≤_ at z
 simp only[tally60,Finset.sum_add_distrib,overlay60 _ w.grid]
 change _≤5*((b.d none).value60 i+
   ((∑v∈M,(b.d (some v)).value60 i)+11150*T.card+20000*Tloss47 D t))
 omega
def localP60 (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem mark_dvd60 {B:Box} {c:Col B→ L} {u₀ u₁:I→ K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[Center.atZ,Mark]
end
section
def triple60 {F:Type} [Field F] (z:K→F) (P:K→ F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem triple_local60 (z:K→ K) (P:K→ K[X]) (a b c:K) (v:Option L):
 localP60 ((triple60 z P a b c).map ι) v=
 triple60 (fun i=>ι (z i)) (fun i=>localP60 ((P i).map ι) v) a b c:=by
 cases v<;>simp only[triple60,localP60,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem triple_fit60 (z:K→ L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣triple60 z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=triple60 z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold triple60
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem top60 (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣localP60 (P.map ι) none:=by
 by_cases e:P=0
 ·simp[localP60,e]
 have ht:=a e
 rw[localP60,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem finite60 (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣localP60 (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[localP60,e]
 exact (taylor_power_dvd _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev box60 (M:Finset L):=crate (b.funds M) D.n0 (Tloss47 D t) r.natDegree (regular D).card D.n3
def Across60 (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈places M,∀k∈(b.d v).d.keys,(b.d v).scored i k→
 (X:L[X])^(((b.d v).past k).card+1)∣localP60 A v-(f v k+C z*h v k)
structure Proof60 (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.Across60 f h M i z A
 sub:T⊆Z₀
 avoid:∀j∈T,D.k j=0∧(b.d (some (x j))).value60 i=0
 both:∀j∈T∪J60 D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem overlay_dvd60
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.marks60 f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.tally60 T i v)∣(fiber c v z).eval (localP60 A v):=by
 have step:(X:L[X])^((b.d v).value60 i)∣(fiber c v z).eval (localP60 A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[tally60,bonus60,bonus60]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact mark_dvd60 (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).value60 i=0:=by
    rw[dry]
    exact Slot47.blank.zero_value (by rw[Slot47.self,ite_eq_right (show ¬Slot47.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact mark_dvd60 (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem sweep60 (N:Motion L (b.box60 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.box60 M)→ L}
 (check:Meets (b.marks60 f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.active60 M,IsCoprime (X-C x) G)
 (many:5*(b.box60 M).W<b.reward M i+5*(11150*T.card+20000*Tloss47 D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.tally60 T i)
  (fun x hx e=>ex x (b.live60 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.overlay_dvd60 f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.overlay_dvd60 f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.credit60 w T i
 rw[m]
 omega
end
section
def Room60 (M:Finset L):Prop:=
 Range (b.funds M) D.n0 (Tloss47 D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem rebate60 (a:Graph47 D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountB68 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1477460≤good D P S t i Z₀+l+Tloss47 D t)
 (no:¬shade49 D r t u ix (1601+l+Tloss47 D t) k 510):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*l+20000*Tloss47 D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 refine directBound60 (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2
  (Tloss47_t D a.tn) (Tloss47_n D t) b.lc (natDegree_le_of_dvd a.gt a.tn) money ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open B6407IntFarkas (CapWitness)
open B6407NativeLabelAssembly P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow)
def cap60 (q:ℕ):CapWitness:=
 if q=1 then ⟨true,1140,9173334317,150,115,428770,11718444486,20889681651,0,0⟩ else ⟨true,1140,9173334317,150,115,428770,11718444486,35921230643,0,0⟩
theorem deficit60 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1477460+299000000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1477460)≤299000000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.Room60 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (oneLive60 D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*364799000)
 (wt:weightedSupportDegree Q wY≤(b.box60 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈oneLive60 D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉oneLive60 D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 have sz:weightedSupportDegree Q wY≤21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have h1c:=oneLive_card60 D t
 have hd:weightedSupportDegree Q wY+2950*z0.card+10050*(oneLive60 D t).card≤14100*1477460+299000000:=by
  rw[z0c]
  change weightedSupportDegree Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*364799000) 21500000000 299000000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>deficit60 (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4281999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end Graph47.Ledger
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitLine60
end Batch68Line60

section Batch68BlockInfPay51
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48
open Pole48.Infinity51
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
private theorem finalize51 {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
  (h1:u≤2*x) (h2:2*y≤ v) (h3:2*(cheap:ℤ)≤ ct) (h4:(paid:ℤ)+discount≤ dt)
  (h5:2*(tests:ℤ)≤ cost)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem tester_cap (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (532000000*q+2200*H)):ℤ)≤ tester51 q H e β:=by
 have t:=card_bound e (β*2200) (532000000*q+2200*H)
 zify at t
 unfold tester51
 linarith only[t]
theorem surplus51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5595422)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤392*325000+B+8800*t.natDegree∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=532000000*q
  let W:=workload f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (gate2Depth f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2200 196 13537 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 13537 (T+2200*H) 7700 9761) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 13532) <
    Fintype.card (TotalSlots wY W 2200 q T 13537) +
     ∑ i,Fintype.card (Seeds (gate2Depth f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=532000000*q
  let W:=workload f U L t.natDegree B+11000*e
  have hpos:=positive51 f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:392*1772152≤392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*13537≤ W∧1048575*13532≤ W-f.WF∧f.WF≤ W:=by
   unfold W workload gate2Weight A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*13537≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13532≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f U i) 2200 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f U i-f.k i) 2199 q (T-H)):=by
   have hd:gate2Depth f U i≤9138:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(2200+2*gate2Depth f U i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2199+2*(gate2Depth f U i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f U i) 2200 q T hr1
   have b:=seeds_exact (gate2Depth f U i-f.k i) 2199 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 2200 q T 13537 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 2199 q (T-H) 13532 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f U r.val=4765:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2200 196 13537 (T+2200*H))) =
     (regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):=by
   exact fixed_tests_sum48 4765 2200 196 13537 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
      slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d+
       tester51 q H e β-2*taper51 q H U.card t.natDegree β <
     (linearDimension wY W 2200 q T 13537 1:ℤ):=by
    rw[gate2_local_cost_grouped f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2200 q T 13537 1:ℤ)
    rw[hse,hce]
    unfold margin51 gate2ExactMargin at hpos
    dsimp only[T,H,W,exceptional,workload] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[←hcast] at hlin
  exact finalize51 hlow hhigh cheap rule (tester_cap q H e β) hlin
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
section
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem cert51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5595422)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤392*325000+B+8800*t.natDegree∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,6262*L+B≤6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000≤ S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)≤205100000)
  (tr:t.natDegree≤4400) (eff:effective f U L t.natDegree B≤24405000000)
  (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (532000000*q+2200*mixed q f.F) 15738 gain):Gate2Certificate u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=532000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=surplus51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+2200*H+(13537+4*2200)*H< S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[←eval_linePow]
   exact p.force i hi z hz
  have edge:wY*(13537+4*2200)≤ W+2200*(f.WF-(wY-1)):=by
   have hRegLo:392*1772152≤392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   unfold W workload gate2Weight A48 wY
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=Pole48.capture51
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f U) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 196) (regular f) 196
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) U S P t p room
   (by rw[BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
   (high f) (high_ord f U) mov rfl rfl rfl edge ready hsurp
  clear hsurp edge rule ready pass
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤532092400*q:=by
   intro j a
   have:T+2200*H≤532092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤24100000000:=by
   have h1:weightedSupportDegree Q wY+392*(regular f).card ≤
     W+2200*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   have hRegLo:392*1772152≤392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   have rg:1350000≤(regular f).card:=by omega
   change W+2200*(f.WF-1048574)≤24405000000 at eff
   omega
  have hRoot: ∀z∈S,z∉E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[eval_linePow];exact agree z hz i) (unitfit z hz) ?_
   have hload:=gate2_load f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
   unfold W workload
   have hl:=low z hz
   unfold gate2Weight A48 at hload ⊢
   omega
  have hWint:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
    2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
   unfold W workload gate2Weight A48
   omega
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4569:ℤ)*((Az z).card-(A48:ℤ))≤205100000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (9138:ℤ)+2200*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=> unitfit z hz i hk hi (by rw[h,eval_zero]))
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold Pole48.bill resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    ·have h:=u1 i hj
     have nr:=notreg (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i hi=> hsite i hi)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=tl z hz
   rw[←hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at hintW
   rw[hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
   push_cast at hsumL ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card≤ count f.k 0:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have bb:=low z hz
   omega
  exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
end
section
open B6407NativeLabelAssembly
theorem pay51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5595422)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤392*325000+B+8800*t.natDegree∧B≤120000000)
  (ready:Pole48.Infinity51.Ready f.F S (f.WF-1048574) e β)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (Pole48.Count.charged53 lite d) e β)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,6262*L+B≤6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000≤ S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)≤205100000)
  (tr:t.natDegree≤4400) (eff:effective f U L t.natDegree B≤24405000000)
  (mid:effective f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)≤24580000000+5000*13000)
  (cap:effective f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)≤24985000000+15776*13000)
  (mode:(o=0∧d=0∧gain=0)∨(o=1∧36≤ d∧d≤7400 ∧
    ∃g:Pole48.Graph K q d,g.S=S∧∃A:K[X],A≠0∧A.natDegree≤352548 ∧
     g.Passage A f.F BinaryIRSProfile.domain P t (Pole48.Count.factor53 lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o (Pole48.Count.charged53 lite d)) (mov:Pole48.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (532000000*q+2200*mixed q f.F) 15738 gain):
   Gate2Certificate u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (Pole48.Count.charged53 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,Pole48.Count.charged53]) (Pole48.travel_zero _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (Pole48.rows 2200 (Pole48.Count.factor53 lite) 22337 q (Pole48.Count.height (d+1)))≤ graphBill q 1 (Pole48.Count.charged53 lite d):=by
  simp only[graphBill,Nat.cast_one,mul_one]
  exact Pole48.Count.costRows60 lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000≤ effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload gate2Weight A48
  omega
 rw[←ge]
 exact Pole48.Count.forcePad60 (Pole48.Count.factor53 lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (B6407HybridP64.linePow_natDegree_le _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
end Batch68BlockInfPay51

section Batch68FourthPrRate48
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def gap (y:K):=EuclideanDomain.gcd (p.r y) (u.numer y)
theorem split_gap {y:K} (hy:y∈u.V): ∃n e:K[X],IsCoprime n e ∧
  p.r y=gap u y*e∧u.numer y=gap u y*n:=by
 obtain ⟨e,he⟩:=show gap u y∣p.r y from EuclideanDomain.gcd_dvd_left _ _
 obtain ⟨n,hn⟩:=show gap u y∣u.numer y from EuclideanDomain.gcd_dvd_right _ _
 refine ⟨n,e,?_,he,hn⟩
 have gn:gap u y≠0:=left_ne_zero_of_mul (show gap u y*e≠0 by rw[←he];exact (u.good y hy).rn)
 refine ⟨EuclideanDomain.gcdB (p.r y) (u.numer y),EuclideanDomain.gcdA (p.r y) (u.numer y),?_⟩
 apply mul_left_cancel₀ gn
 rw[mul_one]
 have z:=EuclideanDomain.gcd_eq_gcd_ab (p.r y) (u.numer y)
 change gap u y=_ at z
 linear_combination-EuclideanDomain.gcdA (p.r y) (u.numer y)*he -
  EuclideanDomain.gcdB (p.r y) (u.numer y)*hn-z
theorem image {y:K} (hy:y∈u.V):
  u.numer y=u.denom u.z*(x.d y (u.good y hy).mem).D.P-v.u u.z y:=by
 rw[←x.msg,sub_eq_add_neg,CharTwo.neg_eq]
 rfl
theorem bridge {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) (dr:(p.r y).derivative=0):
  Shift (x.d y hy.good.mem).D (x.d u.z u.hz.mem).D (p.r y) v.t
   (u.denom u.z) (v.u u.z y) (j.h u.z) (j.h y):=by
 have z:=hy.sa
 have a:=z
 rw[j.ea _ u.hz.mem] at z
 rw[x.a _ u.hz.mem] at a
 exact ⟨hy.good.rn,dr,v.tn,mul_ne_zero u.hz.rn v.tn,hy.st,hy.sr.mul_right hy.st,
  z.of_mul_right_left,clean,a,x.chart _ _,u.hbridge x hy.mem,u.fbridge x hy.mem⟩
end
section
theorem fa {y:K} (hy:y∈u.V) (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  (f.a y*f.a u.z).derivative=0:=by
 have E:=u.flat y hy
 rw[LinearJet.Pencil.d,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
  show j.h u.z*p.r u.z*(j.h y*p.r y)=j.h y*j.h u.z*(p.r y*p.r u.z) by ring,
  derivative_mul,derivative_mul (f:=p.r y),dr,dz] at E
 simp only[zero_mul,mul_zero,zero_add,add_zero] at E
 have h:=(mul_eq_zero.mp E).resolve_right (mul_ne_zero (u.good y hy).rn u.hz.rn)
 rw[j.ea _ (u.good y hy).mem,j.ea _ u.hz.mem,
  show j.h y*j.A*(j.h u.z*j.A)=j.h y*j.h u.z*j.A^2 by ring,
  derivative_mul,h,derivative_square]
 ring
def gain (lite:Bool) (y:K):=5*Pole48.Count.factor53 lite*(p.r u.z).natDegree -
    4*Pole48.Count.factor53 lite*(gap u y).natDegree
theorem compose (lite:Bool) {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=b*e∧b∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=b^4*h ∧
  gain u lite y≤Pole48.Count.factor53 lite*(p.r u.z).natDegree+4*Pole48.Count.factor53 lite*e.natDegree:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[←(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,gap u y,e,h,fr,re,hit,hc,?_,?_⟩
 ·rw[←KerD45Data.f1]
  exact he
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact hy.good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw[gain,u.same _ hy.mem]
  cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
end
section
theorem valence (hq:q=1∨q=2):p.r₀.natDegree≤(p.r u.z).natDegree ∧
  p.r₁.natDegree≤(p.r u.z).natDegree:=by
 obtain ⟨y,hy,ne⟩:=Finset.exists_mem_ne (s:=u.V) (by have:=u.size;omega) u.z
 have n:(y^q-u.z^q)≠0:=by
  intro z
  have e:=zc47_unit hq ne
  rw[zc47,zc47,sub_eq_add_neg,CharTwo.neg_eq,
   ←add_pow_char _ _ 2] at e
  have z':C (y^q)+C (u.z^q)=(0:K[X]):=by
   rw[←map_add,←CharTwo.neg_eq (u.z^q),←sub_eq_add_neg,z,map_zero]
  rw[z',zero_pow (by decide:2≠0)] at e
  exact e.ne_zero rfl
 have c:=natDegree_sub_le (p.r y) (p.r u.z)
 rw[←u.same _ hy,max_self] at c
 have dif:p.r y-p.r u.z=C (y^q-u.z^q)*p.r₁:=by
  rw[map_sub]
  unfold LinearJet.Pencil.r LinearJet.x
  ring
 rw[dif,natDegree_C_mul n] at c
 refine ⟨?_,c⟩
 have e:p.r₀=p.r u.z-C (u.z^q)*p.r₁:=by
  unfold LinearJet.Pencil.r LinearJet.x
  ring
 rw[e]
 exact (natDegree_sub_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact c)))
def path (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} (sub:U⊆u.V):Pole48.Graph K q (p.r u.z).natDegree:=
 ⟨p.r₀,p.r₁,U,hq,hd,(valence u hq).1,(valence u hq).2,m,n,
  fun z hz=>(u.same z (sub hz)).symm,
  fun z _=>p.cop.add_mul_right_left (C (z^q)),fun _ _ _ _ h=>p.pair_r hq h⟩
end
section
theorem subcop {r b t:K[X]} (c:IsCoprime r t) (h:b∣t):IsCoprime r b:=by
 obtain ⟨L,hL⟩:=h
 rw[hL] at c
 exact c.of_mul_right_left
include x in
theorem route (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤352548 ∧
   G.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count.factor53 lite) (gain u lite):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,b,e,h,fr,re,hit,hc,he,gn⟩:=compose u x lite (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,b,e,h,fr,?_,?_,re,hit,hc,he,gn⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
end
section
theorem flat_side {a b:K[X]} (cp:IsCoprime a b) (h:(a*b).derivative=0):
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
theorem split_flat (h:(p.r₀*p.r₁).derivative=0):
  p.r₀.derivative=0∧p.r₁.derivative=0:=
 ⟨flat_side p.cop h,flat_side p.cop.symm (by rw[mul_comm];exact h)⟩
theorem point_flat {R:KerD45Data} {n e t:K[X]} (cn:IsCoprime n e)
  (an:IsCoprime e (R.gj 2)) (tn:IsCoprime e t)
  (c:liftC R n (e*t)=0) {ξ:L₀} (rt:zmap ξ e=0):zmap ξ e.derivative=0:=by
 have nz:=((zcop _ _).mp cn ξ).resolve_right (not_not.mpr rt)
 have az:=((zcop _ _).mp an ξ).resolve_left (not_not.mpr rt)
 have tz:=((zcop _ _).mp tn ξ).resolve_left (not_not.mpr rt)
 have h:=congrArg (zmap ξ) c
 rw[liftC,derivative_mul] at h
 simp only[liftH,map_mul,map_add,map_pow,rt,zero_mul,zero_pow (by decide:2≠0),
  zero_pow (by decide:4≠0),mul_zero,add_zero,zero_add,map_zero] at h
 by_contra ne
 exact mul_ne_zero (mul_ne_zero nz (mul_ne_zero ne tz)) (mul_ne_zero az (pow_ne_zero _ nz)) h
include x in
theorem full_gap {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (cop:IsCoprime (p.r y) (p.r₀*p.r₁).derivative):
  (gap u y).natDegree=(p.r u.z).natDegree:=by
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 have ct:=u.imagecon x hy.mem
 have hn:gap u y*e≠0:=by rw[←re];exact hy.good.rn
 have gn:=left_ne_zero_of_mul hn
 have ea:=hy.sa
 have et:=hy.st
 rw[x.a _ u.hz.mem,re] at ea
 rw[re] at et
 rw[x.cform p _ u.hz.mem,ne,denom,re,mul_assoc,Shift.cscale] at ct
 have val:=(mul_eq_zero.mp ct).resolve_left (pow_ne_zero _ gn)
 have cq:IsCoprime e 0:=by
  apply (zcop _ _).mpr
  intro ξ
  left
  intro ex
  have d:=point_flat cp ea.of_mul_left_right et.of_mul_left_right val ex
  have z:=(zcop _ _).mp cop ξ
  have m:(p.r₀*p.r₁).derivative=(p.r y*p.r₁).derivative:=by
   rw[LinearJet.Pencil.r,add_mul,mul_assoc,←sq,derivative_add,derivative_mul (f:=LinearJet.x q y),
    LinearJet.x,derivative_C,derivative_square]
   ring
  rw[m,re,derivative_mul,derivative_mul] at z
  simp[map_mul,map_add,ex,d] at z
 have ed:e.natDegree=0:=natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cq)
 rw[u.same y hy.mem,re,natDegree_mul gn (right_ne_zero_of_mul hn),ed,add_zero]
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
section
open B6430StrongFourthGates.Motion48 (exceptional)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
theorem nascent {z:K} (d:NativeAt g z (P z) (Az z)):
  nativeExceptional d.D=B6430StrongFourthGates.Motion48.exceptional g:=by
 let B:=Finset.univ.filter fun i:I=>g.k i=2
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (fun i=>i∈regular g)
 have gs:B.filter (fun i=>i∈regular g)=regular g:=by
  ext i
  simp[B,B6407MixedTotal.regular]
 have no:B.filter (fun i=>i∉regular g)=Finset.univ.filter (fun i=>g.k i=2∧i∉regular g):=by
  unfold B
  rw[Finset.filter_filter]
 rw[gs,no] at eq
 rw[←B6407H16Total.exceptional_eq_native d]
 unfold B6407H16Total.exceptionalCount B6430StrongFourthGates.Motion48.exceptional
 change B.card-_=_
 omega
theorem joint_positions {z:K} (d:NativeAt g z (P z) (Az z)) (t:K[X]):
  Tloss47 d.D t=(sites g (normalize t)).card:=by
 unfold Tloss47 sites
 rw[d.orders]
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 apply and_congr_right
 intro _
 change t.IsRoot _↔(normalize t).IsRoot _
 rw[Polynomial.dvd_iff_isRoot.symm,Polynomial.dvd_iff_isRoot.symm,dvd_normalize_iff]
def mass (g:Model u₀ u₁ q) (Az:K→ Finset I) (y:K):=
 ((Az y).filter fun i=>g.k i=0).card
theorem mass_eq {y:K} (d:NativeAt g y (P y) (Az y)):d.D.a0=mass g Az y:=by
 unfold KerD45Data.a0 mass
 rw[d.fitSet,d.orders]
theorem mass_low {y:K} (Az:K→ Finset I):mass g Az y≤ count g.k 0:=by
 exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
end
section
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
theorem derivative_size:
  (p.r₀*p.r₁).derivative.natDegree≤352548:=by
 by_cases a:p.r₀=0
 ·simp[a]
 by_cases b:p.r₁=0
 ·simp[b]
 have aa:=j.b0d
 have bb:=j.b1d
 rw[p.e0,natDegree_mul p.gn (pow_ne_zero _ a),natDegree_pow] at aa
 rw[p.e1,natDegree_mul p.gn (pow_ne_zero _ b),natDegree_pow] at bb
 have h:=natDegree_derivative_le (p.r₀*p.r₁)
 have t:=natDegree_mul_le (p:=p.r₀) (q:=p.r₁)
 omega
def Bill (u:v.Equiv w) (x:Pin f w g P Az) (U₀:K[X]) (ix:ℕ) (y:K):=
 Sphere47.Graph47.Ledger.shade49 (x.d u.z u.hz.mem).D (p.r u.z) v.t U₀ ix
  (1601+mass g Az y+Tloss47 (x.d u.z u.hz.mem).D v.t) (gap u y).natDegree 510
end
section
set_option maxHeartbeats 2000000
theorem payment51 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5595422)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite)
  (safe:Bound51 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<75501)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:Pulse51 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count.charged53 lite d) ix β)
  (cost:B≤6262*(x.d u.z u.hz.mem).D.n0+7540*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤39000000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(238080+2*(x.d u.z u.hz.mem).D.n3)+205100000)
  (low:∀ z∈W,B≤6262*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=1∧36≤ d∧d≤7400 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤352548 ∧
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B≤120000000:=by have:=led.small;have:=led.few;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Pulse51 at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,ex,a.weight,js] at eff
 rw[n0,n1,n3,ex,a.weight,js] at blend
 rw[n0,n1,n3,ex,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion48.pay51 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion48.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion48.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion48.part g cap
  have te:(three g).card=count g.k 3:=rfl
  unfold effective workload gate2Weight A48
  rw[natDegree_normalize,te]
  omega
end
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
section
theorem det_id (a b:K):
  u.numer a*p.r b+u.numer b*p.r a=p.r u.z*u.det47 a b:=by
 apply mul_right_cancel₀ v.tn
 calc
  _=u.numer a*u.denom b+u.numer b*u.denom a:=by rw[add_mul,mul_assoc,mul_assoc];rfl
  _=u.denom u.z*u.det47 a b:=u.detspec a b
  _=_:=by unfold denom;ring
theorem pr_deg {a:K} (ha:a∈u.V):
  (u.numer a).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z:=by
 have e:(v.u u.z a).natDegree≤ v.V.natDegree:=by
  change ((C (u.z^q)+C (a^q))*v.V).natDegree≤_
  rw[←map_add]
  exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add])
 unfold numer excess
 apply (natDegree_add_le _ _).trans
 refine max_le ?_ ?_
 ·have:=w.pd _ (u.good a ha).mem
  apply natDegree_mul_le.trans
  have d:=natDegree_mul_le (p:=p.r u.z) (q:=v.t)
  norm_num[wY] at *
  omega
 ·norm_num[wY] at *;omega
theorem pr_ha (x:Pin f w g P Az) (ch:Chosen u g B):
  let D:=(x.d u.z u.hz.mem).D
  (D.gj 2).natDegree+4*excess v u.z+5242874≤ D.W_F ∧
  (D.gj 1).natDegree+2*excess v u.z+2+5242874≤2097152+D.W_F:=by
 dsimp only
 obtain ⟨a,b⟩:=ch.safe
 have t:=(x.d u.z u.hz.mem).D.hWF_lo
 rw[←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,(x.d u.z u.hz.mem).weight]
 rw[(x.d u.z u.hz.mem).weight] at t
 norm_num[wY] at *
 omega
theorem pr_t (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B):
  TInput47 (x.d u.z u.hz.mem).D v.t:=by
 refine ⟨v.tn,?_,?_⟩
 ·rw[←x.m2 u.z u.hz.mem,←x.m1 u.z u.hz.mem,←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,←x.c u.z u.hz.mem]
  exact u.tcharges47 x hq ch.rt
 ·rw[(x.d u.z u.hz.mem).orders]
  exact fun i hi=>u.tclear47 x hq i hi ch.rt
theorem pr_cop (hq:q=1∨q=2) (ch:Chosen u g B) {a b:K} (ne:a≠b):
  IsCoprime v.t (u.numer a*p.r b+u.numer b*p.r a):=by
 rw[u.det_id,det47,denom,denom,←mul_assoc,←mul_assoc,←add_mul]
 have gu:IsUnit (gap (q:=q) a b):=(unit47 (gapn hq ne)).mpr (gapd _ _)
 have ug:IsCoprime v.t (v.u a b):=((isCoprime_zero_left.mpr gu).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right v.cop
 exact ch.rt.symm.mul_right (ug.mul_add_right_right _)
set_option maxHeartbeats 480000 in
theorem pr_data (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  {loss:ℕ} (lostB:∀y∈W,1601+(u.lost x y).card≤ loss):
  Projective47 (x.d u.z u.hz.mem).D W u.numer p.r (p.r u.z) v.t U (excess v u.z) loss:=by
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 refine ⟨u.hz.rn,v.tn,un,ur,ch.rt,ch.rn,(u.pr_t x hq ch).clear,
  u.movdivbig x (all l hl).mem (all l hl).rx ⟨_,hu⟩ ur,?_,?_,?_,?_,?_⟩
 ·intro y hy
  have d:=all y hy
  exact ⟨d.good.rn,(u.same y d.mem).symm,d.sn,by rw[←x.a u.z u.hz.mem];exact d.sa,d.st,d.sr⟩
 ·exact fun y hy=>u.pr_deg (all y hy).mem
 ·intro y hy
  refine ⟨?_,u.hprofile x ch (all y hy).mem (all y hy).rg hu hc⟩
  rw[←x.cform p u.z u.hz.mem]
  exact u.imagecon x (all y hy).mem
 ·intro y hy
  have hs:=u.many x y (all y hy).mem
  have hm:=lostB y hy
  unfold denom at hs
  omega
 ·intro y hy z hz ne
  rw[u.det_id]
  have n:u.tag47 y≠u.tag47 z:=fun eq=>ne (inj hy hz eq)
  exact ⟨mul_ne_zero u.hz.rn (u.detne (all y hy).mem (all z hz).mem n),dvd_mul_right _ _⟩
end
section
open Sphere47 Sphere47.Graph47 Sphere47.Graph47.Ledger N47 Affine60
open Projective47 (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K→ K[X]} {a b c i l:K} {n:ℕ} {o:L}
def Express60 (A R:K→ K[X]) (a i:K):Prop:=
 a∈u.V∧∃d:K[X],u.numer a=d*A i∧p.r a=d*R i
theorem detexpr60 (a b:K):u.det47 a b=
 w.P b*u.denom a-w.P a*u.denom b+C (b^q-a^q)*v.V:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq,map_sub,sub_eq_add_neg,CharTwo.neg_eq,add_comm (w.P b*_)]
 unfold det47 Reduced.u LinearJet.x
 rw[add_comm (C (b^q))]
theorem tri_id60 (a b c:K):
 u.denom a*triple60 (fun y=>y^q) w.P a b c=
 C (b^q-a^q)*u.det47 a c-C (c^q-a^q)*u.det47 a b:=by
 rw[u.detexpr60,u.detexpr60]
 unfold triple60 denom
 simp only[map_sub,Pencil.r,LinearJet.x]
 ring
theorem pow_ne60 (hq:q=1∨q=2) {a b:K} (ne:a≠b):a^q≠b^q:=by
 intro e
 exact gapn hq ne (by change C (a^q)+C (b^q)=0;rw[e,CharTwo.add_self_eq_zero])
theorem degreeV60 (hq:q=1∨q=2) (ha:a∈u.V) (hb:b∈u.V) (ne:a≠b)
 (bad:excess v u.z≠0):
 (u.det47 a b).natDegree=1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z:=by
 have d (s:K) (hs:s∈u.V):(u.denom s).natDegree=(p.r u.z).natDegree+v.t.natDegree:=by
  rw[denom,natDegree_mul (u.good _ hs).rn v.tn,u.same s hs]
 have da:=w.pd _ (u.good a ha).mem
 have db:=w.pd _ (u.good b hb).mem
 have e:(w.P b*u.denom a-w.P a*u.denom b).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[d a ha];omega
  ·rw[d b hb];omega
 rw[u.detexpr60]
 have nc:=sub_ne_zero.mpr (pow_ne60 hq ne.symm)
 have lv:1048575+(p.r u.z).natDegree+v.t.natDegree<v.V.natDegree:=by
  unfold excess wY at bad
  omega
 rw[natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul nc]
 ·unfold excess wY;omega
 rw[natDegree_C_mul nc]
 exact e.trans_lt lv
theorem det_mul60 {d e:K[X]} (pa:u.numer a=d*A i) (sa:p.r a=d*R i)
 (pb:u.numer b=e*A l) (sb:p.r b=e*R l):
 p.r u.z*u.det47 a b=d*e*dif A R i l:=by
 rw[←u.det_id,pa,sa,pb,sb,dif]
 ring
theorem det_top60 (hq:q=1∨q=2) (ea:u.Express60 A R a i) (eb:u.Express60 A R b l)
 (ne:a≠b) (nn:0<n)
 (ok:i≠l→n≤width R v.t (excess v u.z) i l-(dif A R i l).natDegree):
 u.det47 a b≠0→(u.det47 a b).natDegree+n≤1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 intro nz
 obtain ⟨ha,d,pa,sa⟩:=ea
 obtain ⟨hb,e,pb,sb⟩:=eb
 have mul:=u.det_mul60 pa sa pb sb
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
  rw[←natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),←h,u.same _ hy]
 have sa':=eh a ha d _ sa
 have sb':=eh b hb e _ sb
 unfold width at o
 by_cases bad:excess v u.z=0
 ·omega
 have:=u.degreeV60 hq ha hb ne bad
 omega
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
private theorem point50 {D:K[X]} (h:IsCoprime D Ndom) (i:I):
  D.eval (BinaryIRSProfile.domain i)≠0:=by
 intro e
 obtain ⟨a,b,c⟩:=h
 have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
 simp only[eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t
theorem cleanBoth65 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (y:K) (hy:y∈W):
  1477460≤((fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   Motion48.mass g Az y+Tloss47 (x.d u.z u.hz.mem).D v.t ∧
  (B6401FactorBound.G_val g.WF g.k (Az y)<75501 →
   let D:=(x.d u.z u.hz.mem).D
   4*1477460+cost D ≤ (∑i∈fitsProjective47 D (u.numer y) (u.denom y) v.t,Crop51.unitFee60 D i)+
     4*(Motion48.mass g Az y+Tloss47 D v.t)+(313581+2*D.n3)):=by
 let d:=x.d y (all y hy).good.mem
 let A:=Finset.univ.filter fun i=>g.k i=0
 let H:=(Az y).filter fun i:I=>g.k i=0
 let T:=Finset.univ.filter fun i:I=>g.k i=1∧v.t.eval (BinaryIRSProfile.domain i)=0
 have n:1477460≤ d.D.Az.card:=by have:=d.D.hAz_card;unfold B6407HybridP64.A at this;omega
 have h:d.D.Az⊆(fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t\A)∪(H∪T):=by
  intro i hi
  have sub:W⊆u.V:=fun z h=>(all z h).mem
  by_cases zero:g.k i=0
  ·exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨d.fitSet ▸ hi,zero⟩))
  by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
  ·have low:¬2≤ g.k i:=fun hi=>u.tclear47 x hq i hi ch.rt t
   exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩))
  have yn (z:K) (h:z∈W):(u.denom z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (point50 (all z h).sn i) t
  have zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (point50 ch.rn i) t
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩,by simp[A,zero]⟩)
  have a:=u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y
  unfold aligned at a
  rw[numer,x.msg y (all y hy).good.mem,eval_add,eval_mul,d.D.hagree i hi,
   d.received,(x.d u.z u.hz.mem).received]
  change (u.denom u.z).eval _*(_+_)+_=_
  linear_combination a+(u.denom u.z).eval (BinaryIRSProfile.domain i)*
   (u₀ i+y^q*u₁ i)*CharTwo.two_eq_zero (R:=K) -
   (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)*CharTwo.two_eq_zero (R:=K)
 constructor
 ·unfold Tloss47
  rw[(x.d u.z u.hz.mem).orders,Nat.add_assoc]
  exact n.trans ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left (Finset.card_union_le H T) _)))
 intro gap D
 let F:=fitsProjective47 D (u.numer y) (u.denom y) v.t
 have inc:d.D.Az⊆F∪(H∪T):=by
  intro i hi
  rcases Finset.mem_union.mp (h hi) with p|p
  ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mp p).1
  ·exact Finset.mem_union_right _ p
 have gl:B6401FactorBound.G_val D.W_F D.k d.D.Az<75501:=by
  unfold D
  rw[(x.d u.z u.hz.mem).weight,(x.d u.z u.hz.mem).orders,d.fitSet]
  exact gap
 have paid:=Crop51.income65 D d.D.Az n (x.kcap u.z u.hz.mem) gl
 have pay:(∑i∈d.D.Az,Crop51.unitFee60 D i)≤∑i∈F∪(H∪T),Crop51.unitFee60 D i:=
   Finset.sum_le_sum_of_subset inc
 have span:=Finset.sum_union_inter (s₁:=F) (s₂:=H∪T) (f:=Crop51.unitFee60 D)
 have fee:(∑i∈H∪T,Crop51.unitFee60 D i)≤4*(H.card+T.card):=by
  apply le_trans (b:=∑_i∈H∪T,(4:ℕ))
  ·apply Finset.sum_le_sum
   intro i _
   unfold Crop51.unitFee60
   split_ifs<;>decide
  rw[Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
 have tx:Tloss47 D v.t=T.card:=by unfold Tloss47 D;rw[(x.d u.z u.hz.mem).orders]
 rw[tx]
 change 4*1477460+cost D≤(∑i∈F,Crop51.unitFee60 D i)+4*(H.card+T.card)+(313581+2*D.n3)
 omega

theorem clean_fit50 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (y:K) (hy:y∈W):
  1477460≤((fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   Motion48.mass g Az y+Tloss47 (x.d u.z u.hz.mem).D v.t:=
 (u.cleanBoth65 x hq ch all sz y hy).1

theorem g_small48 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (pa:Span47.Param47 S 84 f.a)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (room:v.t.natDegree+excess v u.z≤10000)
  (diag:let D:=(x.d u.z u.hz.mem).D
   Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1601+D.n0+Tloss47 D v.t)))
  (cheap:let D:=(x.d u.z u.hz.mem).D
   ∀ l c:ℕ,l≤D.n0 → 76700≤D.n0+D.n1+D.n3 →
   Graph47.Ledger.shade49 D (p.r u.z) v.t U (excess v u.z)
    (1601+l+Tloss47 D v.t) c 489)
  (bill:∀y∈W,Motion48.Bill u x U (excess v u.z) y):
  W.card≤166500000000000000:=by
 let d:=x.d u.z u.hz.mem
 have fee:=Tloss47_t d.D (u.pr_t x hq ch).tn
 have ls (y:K) (hy:y∈W):
   (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t:=by
  have:=u.lost_sharp x hq ch all sz y hy
  rw[Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at this
  exact this
 have lm (y:K):Motion48.mass g Az y≤ d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact cp i
  exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
 have data:=u.pr_data x hq ch all sz inj hu ur hc (loss:=1601+d.D.n0+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have pair:∀i∈W,∀l∈W,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.pr_cop hq ch ne
 obtain ⟨ha,hb⟩:=u.pr_ha x ch
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have tjet50:=u.jet50 x hq ch.rt
 refine le_trans (shade_count49 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
  data (u.pr_t x hq ch) (fun n=>AbForce48.t_power52 σ n tjet50 (u.pr_t x hq ch)
   (x.chart u.z u.hz.mem) (u.nodesReady50 x hq ch.rt pa (u.pr_t x hq ch))) pair (by lia) diag ha hb (unitShade65 d.D.n0 d.D.n1 d.D.n3) 166400000000000000
  rfl rfl (Finset.univ.filter fun i=>g.k i=0)
  (by unfold KerD45Data.n0;rw[(x.d u.z u.hz.mem).orders])
  (fun i hi=>by rw[(x.d u.z u.hz.mem).orders];exact (Finset.mem_filter.mp hi).2) ?_) (by decide)
 intro y hy
 refine ⟨1601+Motion48.mass g Az y+Tloss47 d.D v.t,?_,by have:=lm y;lia,?_⟩
 ·unfold unitShade65
  split
  ·exact cheap _ _ (lm y) (by assumption)
  ·exact bill y hy
 have h:=u.clean_fit50 x hq ch all sz y hy
 unfold denom at h
 have:=ls y hy
 lia
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end Batch68FourthPrRate48
