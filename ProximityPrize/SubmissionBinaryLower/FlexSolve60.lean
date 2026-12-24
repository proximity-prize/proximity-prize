import ProximityPrize.SubmissionBinaryLower.FlexGlobal60
set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Darboux51.Push
theorem flexPrice60 (t n m v b u z i a J τ tags ℓ hG limit G j:ℝ) (e:ℕ)
  (tl:230000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:1771000*t+1072784*n+2272784*m+210000*u+654450*z+264225*i+1502880*J+60000*tags+3152880*ℓ <
    540023828593+2430000*v+95550*b+30000*τ+1650000*hG+4824450*limit)
  (p14:42628991*t+4198000*n+52198000*m+54840000*b+2160000*u+65760000*z+22737003*i+70520000*J+106920000*ℓ <
    13203503598272+56080000*v+36400000*hG+162000000*limit)
  (p15:42949991*t+9958000*n+57958000*m+46200000*b+52800000*z+21300006*i+66920000*J+106920000*ℓ <
    13955338474547+64000000*v+40000000*hG+162000000*limit)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=zFlex60 e
  let η:ℝ:=etaFlex60 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=40*(u:ℝ)+15*Twin.unit60 e*i+58*z-33*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+3*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+40*v+lowBase60 e*m+
   (if e=13 then ((7*(t:ℝ)-2097166+8*((n:ℝ)+m))/3+tags+
       n+b+z-τ) else 0)
  6*q*(ht+4*width'+η*(1477860-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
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
   linarith only[al,p15,k,jhi,pay,il,tl,iu,pn,pm,pJ,pl]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
def Gate60 (t n m v b u z i J τ tags ℓ hG limit:ℕ):Prop:=
  (1771000*t+1072784*n+2272784*m+210000*u+654450*z+264225*i+1502880*J+60000*tags+3152880*ℓ <
    540023828593+2430000*v+95550*b+30000*τ+1650000*hG+4824450*limit) ∧
  (42628991*t+4198000*n+52198000*m+54840000*b+2160000*u+65760000*z+22737003*i+70520000*J+106920000*ℓ <
    13203503598272+56080000*v+36400000*hG+162000000*limit) ∧
  (42949991*t+9958000*n+57958000*m+46200000*b+52800000*z+21300006*i+66920000*J+106920000*ℓ <
    13955338474547+64000000*v+40000000*hG+162000000*limit)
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
  (j:ℓ+Tloss47 D T≤1477860)
  (db:limit≤r.natDegree)
  (gate:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (Tloss47 D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit):False:=by
  have w:r.natDegree-limit+T.natDegree≤6060:=by have:=fund.mix;omega
  have h:H₀≤4542000:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.global60 NL sd top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  obtain ⟨p13,p14,p15⟩:=gate
  apply flexPrice60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (HeightSlack47 D ix)
    (Tloss47 D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J t.tier.e
    _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ _ pay
  ·exact_mod_cast (show 230000≤cost D from (by decide:230000≤238180).trans fund.tlo)
  ·exact_mod_cast fund.ilo.trans (by decide:2500≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·exact_mod_cast p13
  ·exact_mod_cast p14
  exact_mod_cast p15
