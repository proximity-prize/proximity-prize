import ProximityPrize.SubmissionBinaryLower.FlexFarSum60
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
theorem mergeRemote60 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ)
  (fee:x+remote≤lowBase60 k*n+(if k=13 then 25 else 55/2)*u+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 4459/100 else if k=14 then 121851/2000 else 40)*b+unit60 k*(q:ℝ)+(q:ℝ)/3)
  (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 28 else 28)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+unit60 k*(l:ℝ)≤(if k=13 then 25 else 55/2)*(u:ℝ)+15*unit60 k*i+(if k=14 then (-15:ℝ) else 3)*t-(if k=13 then 4459/100 else if k=14 then 121851/2000 else 40)*b+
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
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowBase60 t.tier.e*D.n1+
   ((7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1))/3+(tags47 D).card+
       D.n0+r.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.finiteFar60 NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.unsite60 NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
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
   ≤(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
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
  (width:b+T.natDegree≤7100) (hht:H₀≤4553900) (hs:ℓ+Tloss47 D T≤1477540):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=zFlex60 t.tier.e
  let η:ℝ:=etaFlex60 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.tier.e=13 then 25 else 55/2)*(U.natDegree:ℝ)+15*unit60 t.tier.e*ix+(if t.tier.e=14 then (-15:ℝ) else 3)*T.natDegree-(if t.tier.e=13 then 4459/100 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
   tag60 t.tier.e*(tags47 D).card+37*D.n3+lowBase60 t.tier.e*D.n1+
   (if t.tier.e=13 then ((7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1))/3+(tags47 D).card+
       D.n0+r.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*width'+η*(1477540-(ℓ:ℝ)-Tloss47 D T))-3*z^2*(w+2*width')≤
   budget-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   recovery60 t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+Tloss47 D T≤1477540:=by exact_mod_cast hs
  intro w ht z η wh budget
  apply t.line60 (need60 D T ℓ) budget (by unfold need60;linarith only[hn])
    (by unfold need60;linarith) (t.signal60 sd) width hht
  unfold budget
  by_cases he:t.tier.e=13
  ·simpa only [if_pos he] using t.pricedFar60 NL sd he (top he) f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  simpa only [if_neg he,add_zero] using t.pricedJoined60 NL sd f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
