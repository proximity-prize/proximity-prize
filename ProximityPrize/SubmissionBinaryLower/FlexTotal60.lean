import ProximityPrize.SubmissionBinaryLower.FlexRebate60
import ProximityPrize.SubmissionBinaryLower.FlexMount60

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
include NL sd in
theorem finiteShare60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.excess60 (some x)≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   (40*(ordK(x,U):ℝ)+58*ordK(x,T)-33*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.rebate60 NL sd aux x h
   have nn:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
    unfold lowBase60;split_ifs <;>norm_num
   have nn':0≤unit60 t.tier.e*ordK(x,m.q):=by unfold unit60;split_ifs<;>positivity
   linarith only[z,nn,nn']
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have p:=t.finiteOne60 NL m tp rn aux x hx 0 (.inl rfl)
  rw[h',Nat.cast_zero] at p ⊢
  linarith only[p]
include NL sd in
theorem finiteJoined60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.excess60 (some x))≤lowBase60 t.tier.e*D.n1+
   40*U.natDegree+58*T.natDegree-33*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finiteShare60 NL sd m tp rn aux x (no x hx))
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
   linarith only[a,b,bound U,bound T,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem mergeJoined60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (fee:x≤lowBase60 k*n+40*u+58*t-33*b+unit60 k*(q:ℝ))
  (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 33 else if k=14 then 182/5 else 40)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+unit60 k*(l:ℝ)≤40*(u:ℝ)+15*unit60 k*i+58*t-33*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowBase60 k*n:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+3*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;>linarith only[fee,sky,r',Nat.cast_nonneg (α:=ℝ) i]
include NL sd in
theorem unmarkedJoined60
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)+
   unit60 t.tier.e*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤40*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+58*T.natDegree-33*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1:=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteJoined60 NL sd m tp rn aux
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
   ≤40*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+58*T.natDegree-33*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+40*D.n3+lowBase60 t.tier.e*D.n1:=by
  have a:=t.unmarkedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.markedSum60 NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.excess60)
  linarith only[a,b,c]
