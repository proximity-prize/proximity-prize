import ProximityPrize.SubmissionBinaryLower.FlexRebate60
import ProximityPrize.SubmissionBinaryLower.FlexMount60
set_option linter.all false

set_option Elab.async false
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
  t.excess60 (some x)≤(if t.tier.e=14 then (-15:ℝ) else 3)*(ordK(x,T):ℝ)+unit60 t.tier.e*ordK(x,m.q):=by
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
  obtain ⟨G,dG,formT⟩:=sd.valT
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
   convert bound using 1 <;> ring
  rw[if_neg he]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+19*tord (μ T) (some x)+
    (if t.tier.e=13 then 543/25 else 12)*rootMultiplicity x G-
    (if t.tier.e=13 then 4459/100 else 44)*ordK(x,T)≤3*(ordK(x,T):ℝ)+unit60 t.tier.e*ordK(x,m.q):=by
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
  t.excess60 (some x)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   ((if t.tier.e=13 then 25 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then (-15:ℝ) else 3)*ordK(x,T)-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.rebate60 NL sd rt aux x h
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   have nn':0≤unit60 t.tier.e*ordK(x,m.q):=by unfold unit60;split<;>positivity
   linarith only[z,nn,nn']
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=clearAux64 ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.pole64 NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact z.trans (le_add_of_nonneg_left nn)
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.finiteOne60 NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  exact p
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
  ∃C₁:ℕ,(∑x∈S,t.excess60 (some x))≤lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then 25 else 55/2)*U.natDegree+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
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
   split_ifs at a ⊢<;>linarith only[a,b,bound U,tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem mergeJoined60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (fee:x≤lowBase60 k*n+(if k=13 then 25 else 55/2)*u+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 4459/100 else if k=14 then 121851/2000 else 40)*b+unit60 k*(q:ℝ))
  (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 28 else 28)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+unit60 k*(l:ℝ)≤(if k=13 then 25 else 55/2)*(u:ℝ)+15*unit60 k*i+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 4459/100 else if k=14 then 121851/2000 else 40)*b+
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
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1:=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteJoined60 NL sd m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=roof_raised51 f H M t.ct dv
  rw[t.unmarkedSplit60]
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
  (∑x∈places t.W,t.excess60 x)
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+37*D.n3+lowBase60 t.tier.e*D.n1:=by
  have a:=t.unmarkedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum60 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.excess60)
  linarith only[a,b,c]
