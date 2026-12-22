import ProximityPrize.SubmissionBinaryLower.FlexGlobal60
set_option Elab.async false
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Darboux51.Push
theorem flexPrice60 (t n m v b u z i a J τ tags ℓ hG limit G j:ℝ) (e:ℕ)
  (tl:230000≤ t) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:17500*t+10279*n+23179*m+3500*b+5900*z+3400*i+16160*J+600*tags+32660*ℓ <
    5343532168+26700*v+300*τ+16500*hG+50600*limit)
  (p14:192800*t+83790*n+245790*m+44000*b+3000*u+74000*z+42401*i+166600*J+326600*ℓ <
    59307004000+256000*v+160000*hG+506000*limit)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=23/3
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=33*(u:ℝ)+165*i+48*z-26*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+3*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+32*v+lowBase60 e*m+
   (if e=13 then ((7*(t:ℝ)-2097166+8*((n:ℝ)+m))/3+tags+
       n+m+b+z-τ) else 0)
  6*q*(ht+4*width'+71/30*(1478101-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget-(29-3*(161/30)^2)*(2097152-(n:ℝ)-m)-
   recovery60 e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+1700+(G:ℝ)/5000):False:=by
  interval_cases e
  ·norm_num[Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay
   linarith only[al,p13,gl,jhi,pay]
  ·have k:=ge (by decide)
   norm_num[Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[al,p14,k,jhi,pay,il,tl]
  ·have k:=ge (by decide)
   norm_num[Twin.unit60,tag60,lowBase60,recovery60,max_def] at pay k
   linarith only[al,p14,k,jhi,pay,il,tl,iu]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
def Gate60 (t n m v b u z i J τ tags ℓ hG limit:ℕ):Prop:=
  (17500*t+10279*n+23179*m+3500*b+5900*z+3400*i+16160*J+600*tags+32660*ℓ <
    5343532168+26700*v+300*τ+16500*hG+50600*limit) ∧
  (192800*t+83790*n+245790*m+44000*b+3000*u+74000*z+42401*i+166600*J+326600*ℓ <
    59307004000+256000*v+160000*hG+506000*limit)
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
set_option maxHeartbeats 3100000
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
  (j:ℓ+Tloss47 D T≤1478101)
  (db:limit≤r.natDegree)
  (gate:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit):False:=by
  have w:r.natDegree-limit+T.natDegree≤5200:=by have:=fund.mix;omega
  have h:H₀≤4540000:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  obtain ⟨p13,p14⟩:=gate
  apply flexPrice60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J t.tier.e
    _ (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ pay
  ·exact_mod_cast (show 230000≤cost D from (by decide:230000≤240003).trans fund.tlo)
  ·exact_mod_cast fund.ilo.trans (by decide:2500≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact_mod_cast p13
  exact_mod_cast p14
