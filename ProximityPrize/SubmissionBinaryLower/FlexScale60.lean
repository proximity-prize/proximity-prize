import ProximityPrize.SubmissionBinaryLower.FlexFinite60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
theorem scale60 (z η n w H G q p N A r budget:ℝ)
  (zl:13/2≤ z) (zu:z≤46/5) (hl:2≤ η) (nn:70000000≤ n) (wl:0≤ w) (hlH:0≤ H)
  (hu:H≤4553900) (gl:0≤ G) (nl:0≤ N) (nu:N≤2097152)
  (al:0≤ A) (au:A≤1477540) (ru:r≤7100)
  (ql:0≤ q) (qu:q≤ n*r) (pn:n*A≤ p)
  (ineq:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤ budget):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)≤ budget+70+G/100000:=by
 have n0:0< n:=by linarith
 have z0:0≤ z:=by linarith
 have s0:0≤ z/n:=by positivity
 have sl:z/n≤1/1000:=(div_le_iff₀ n0).mpr (by linarith)
 have pay:=mul_nonneg (mul_nonneg s0
   (show 0≤ η-z/n by linarith)) (sub_nonneg.mpr pn)
 have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0≤ n*w+2*q by positivity)
 have pq:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr qu)
 have rr:0≤ r:=nonneg_of_mul_nonneg_right (ql.trans qu) n0
 have qr:=(div_le_iff₀ n0).mpr (show q≤ r*n by rwa [mul_comm])
 have aux:6*(z/n)*(n*H+4*q)+6*(z/n)*η*(n*A)-
    3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))≤ budget:=by
  linarith only[ineq,pay,ext,pq]
 have pc:6*z*(H+4*(q/n)+η*A)-3*z^2*(w+2*(q/n))≤
   budget+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
  field_simp at aux ⊢
  linarith only[aux]
 have dc:3*z^2/n≤254/70000000:=(div_le_iff₀ n0).mpr (by
   linarith only[nn,mul_self_le_mul_self z0 zu])
 have dm:=mul_le_mul_of_nonneg_right dc (show 0≤3*(H+4*r)+2*G+2*A+N by positivity)
 have qz:=mul_nonneg (mul_nonneg z0 (show 0≤ z-4 by linarith)) (sub_nonneg.mpr qr)
 linarith only[pc,qz,dm,nu,au,hu,ru,gl]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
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
include t in
theorem excessSum60:
  let z:ℝ:=zFlex60 t.tier.e
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:ℝ:=etaFlex60 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+29*N₀-3*(η+3)^2*N₀+
  recovery60 t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*N₀+areaD W₀ t.Q) ≤
   ∑x∈places t.W,t.excess60 x:=by
  intro z n p η N₀
  simp only[excess60,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.totalA,t.totalG,t.totalToken]
  apply sub_le_sub
  ·exact sub_le_sub le_rfl t.totalRes
  ·exact mul_le_mul_of_nonneg_left t.totalMetricW (by positivity)
theorem line60 (ax budget:ℝ) (ax0:0≤ax) (ax1:ax≤1477540)
 (cnt:(Fintype.card (↥t.labels):ℝ)*ax≤massK t.W (wage t.P t.Q (target D) (marksLow D T)))
 (width:b+T.natDegree≤7100) (hht:H₀≤4553900)
 (bound:(∑x∈places t.W,t.excess60 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=zFlex60 t.tier.e
 let η:ℝ:=etaFlex60 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  recovery60 t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 intro w ht z η r
 have p:=(t.excessSum60).trans bound
 have ne:70000000≤(Fintype.card (↥t.labels):ℝ):=by rw[Fintype.card_coe];exact_mod_cast t.n
 have low:0≤2097152-(D.n0:ℝ)-D.n1:=by
  have k:=D.n_sum_eq_N
  norm_num[N] at k
  have nn:(D.n0:ℝ)+D.n1≤2097152:=by exact_mod_cast (by omega:D.n0+D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1≤2097152:=by linarith
 apply scale60 z η (Fintype.card (↥t.labels)) w ht t.tier.G _
   (massK t.W (wage t.P t.Q (target D) (marksLow D T))) _ ax r _
   (by unfold z zFlex60;split<;>norm_num) (by unfold z zFlex60;split<;>norm_num)
   (by unfold η etaFlex60;split<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.totalQ cnt
 ·norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
