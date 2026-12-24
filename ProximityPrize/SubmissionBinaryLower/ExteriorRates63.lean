import ProximityPrize.SubmissionBinaryLower.ExteriorWindowCuts63
set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}

private theorem rate_cut (m e v b h x t:ℕ) (lo:1977≤m) (hi:m≤9949)
    (room:3840≤m+h) (side:133*h+214*m+919*x<21555000+1040*v)
    (eq:h=8*t+12*x+7*m-2097176)
    (miss:2090+h<2*m+2*e+16*v+4*b)
    (old:2*m+2*e+16*v+4*b≤4550+h)
    (fail:2084000+1000*h<1995*m+1847*e+9871*v+1738*b):
    5*m+153*e+6129*v+2262*b<2466000 ∧ e≤16053 ∧ v≤400 ∧ b≤1085 ∧ h≤46933 ∧
    x≤22898 ∧ 225852≤t ∧ t≤264355:=by
  have bal:h+2097176=8*t+12*x+7*m:=by omega
  have size:5*m+153*e+6129*v+2262*b<2466000:=by omega
  have sum:153*(2*e+16*v+4*b)≤2*(153*e+6129*v+2262*b):=by omega
  refine ⟨size,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

def Sparse63 (D:KerD45Data):Prop:=
  let h:=8*(D.W_F-5242874)+12*D.n0+7*D.n1-2097176
  let e:=B6407H16Total.nativeExceptional D
  e≤16053 ∧ D.n3≤400 ∧ h≤46933 ∧ D.n0≤22898 ∧
  225852≤D.W_F-5242874 ∧ D.W_F-5242874≤264355 ∧
  ∃ outside:Finset (AlgebraicClosure K),
    (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
     ((D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧
     ((D.gj 0).map B6407ExteriorNative.ι).eval x=0) ∧
    B6445Zero.NativeJetWindow63 D h outside.card ∧ outside.card≤1085 ∧
    5*D.n1+153*e+6129*D.n3+2262*outside.card<2466000 ∧
    35*h<93*D.n1+32*(2*e+16*D.n3+4*outside.card) ∧
    2084000+1000*h<1995*D.n1+1847*e+9871*D.n3+1738*outside.card

theorem sparse63 {D:KerD45Data} (win:NativeResidual63 D) (lo:1977≤D.n1)
    (hi:D.n1≤9949) (room:3840≤D.n1+(8*(D.W_F-5242874)+12*D.n0+7*D.n1-2097176)):Sparse63 D:=by
  obtain ⟨side,out,common,jet,alt,fail⟩:=win
  have w:=jet
  obtain ⟨H,hn,eq,deg,detailed⟩:=w
  obtain ⟨size,e,v,b,h,xc,tl,tu⟩:=rate_cut D.n1 _ _ _ _ D.n0 (D.W_F-5242874)
    lo hi room side rfl detailed.1 detailed.2.1 fail
  exact ⟨e,v,h,xc,tl,tu,out,common,jet,b,size,alt,fail⟩
theorem payment_given_sparse63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (closed:1000000<S.card → NativeResidual63 d.D → 1977≤(nativeFiniteOneSites d.D).card →
    1977≤d.D.n1 → d.D.n1≤9949 → 3840≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176) →
    ¬Sparse63 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 rcases payment_or_counts63 price hq window geom derivativeGate plane native gap
    hz d low s mid clean R T normal den red stable with pay|⟨many,win,fin,lo,hi,room⟩
 ·exact pay
 exact (closed many win fin lo hi room (sparse63 win lo hi room)).elim
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
