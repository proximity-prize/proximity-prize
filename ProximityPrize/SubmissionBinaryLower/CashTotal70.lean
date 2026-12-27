import ProximityPrize.SubmissionBinaryLower.CashKernel70
set_option linter.all false
variable [pricing : ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Pricing72]
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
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
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
local notation "n₀" => (Fintype.card (Subtype (·∈t.labels)):ℝ)
local notation "p₀" => (wage t.P t.Q (target D) (marksLow D T))
local notation "pZ" => (wage t.P t.Q (target D) (idle70 D))
local notation "kt" => (metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p₀)
theorem excessSum70 (he:t.tier.e=13∨t.tier.e=14) (safe:t.Safe70):
  let z:ℝ:=zFlex60 t.tier.e
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:ℝ:=etaFlex60 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+29*N₀-3*(η+3)^2*N₀+
  recovery60 t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*(N₀+D.n0)+areaD W₀ t.Q)+bonus71 t.tier.e/n*massK t.W pZ-bonus71 t.tier.e*(D.n0:ℝ)/40 ≤
   (∑x∈places t.W,t.excess60 x)+(∑x∈places t.W,t.home70 x):=by
  intro z n p η N₀
  simp only[excess60,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.totalA,t.totalG,t.totalToken]

  have pay:=Finset.sum_le_sum (s:=places t.W) (fun x _=>t.tally70 he safe x)
  have step:=t.frame.totalMetricW t.W t.ig t.ih p (fun u=>token D u+zero70 D u)
  simp only[Nat.cast_add,Finset.sum_add_distrib, t.totalToken,zeroPrice70 t.W t.inc] at step
  have b:=mul_le_mul_of_nonneg_left step (by positivity:0≤3*(z/n)^2)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_div,←Finset.mul_sum,zeroPrice70 t.W t.inc] at pay
  unfold z
  unfold massK at b
  unfold massK
  dsimp only[n,N₀,p] at *
  linarith only [pay,b,t.totalRes]

theorem extra70 (sd:Joined60 D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift:ℝ)
 (safe:t.Safe70) (q:ℕ) (upper:gift≤8*((ℓ:ℝ)-q)-(D.n0:ℝ)/5)
 (cash:∀i:↥t.labels,(1477140:ℝ)-q≤∑j:I,((p₀ (some (point j)) i:ℝ)+(pZ (some (point j)) i:ℝ))):
 let z:=zFlex60 t.tier.e
 let η:=etaFlex60 t.tier.e
 let ax:=need60 D T ℓ
 bonus71 t.tier.e/8*gift+bonus71 t.tier.e*(D.n0:ℝ)/40 ≤ bonus71 t.tier.e/n₀*massK t.W pZ+
  (6*(z/n₀)*η-6*(z/n₀)^2)*(massK t.W p₀-n₀*ax):=by
 intro z η ax
 have b(i:↥t.labels):(1477140:ℝ)-q≤∑x∈places t.W,((p₀ x i:ℝ)+(pZ x i:ℝ)):=by
  rw[on_grid t.inc _ (by simp[wage]) (fun x off=>by simp[wage,off_marksLow D T off,idle70_off D off])]
  exact cash i
 have p:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at p
 simp only [Finset.sum_add_distrib] at p
 have m:n₀*(1477140-q)≤massK t.W p₀+massK t.W pZ:=p
 have np:(70000000:ℝ)≤n₀:=by rw[Fintype.card_coe];exact_mod_cast t.n
 have nn:0<n₀:=by linarith only[np]
 have r:bonus71 t.tier.e/n₀≤6*(z/n₀)*η-6*(z/n₀)^2:=by
  rw[Fintype.card_coe] at np nn ⊢
  rcases he with e|e<;>rcases pricing with ⟨_|_⟩<;>norm_num[z,η,zFlex60,etaFlex60,bonus71,e]<;>field_simp<;>linarith only[np]
 have w:=mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (t.signal60 sd))
 have up:=bonus71_pos t.tier.e
 have g:=mul_le_mul_of_nonneg_left m (show 0≤bonus71 t.tier.e/n₀ by positivity)
 have k:bonus71 t.tier.e/n₀*n₀=bonus71 t.tier.e:=div_mul_cancel₀ _ nn.ne'
 dsimp only[ax]
 rw[←mul_assoc,k] at g
 have u:bonus71 t.tier.e/n₀*(n₀*need60 D T ℓ)=bonus71 t.tier.e*(1477140-(ℓ:ℝ)):=by
  have dz:Tloss47 D T=0:=by rw[safe.1];simp[Tloss47]
  rw[←mul_assoc,k,need60,dz,Nat.cast_zero,sub_zero]
 linarith only[g,w,u,mul_le_mul_of_nonneg_left upper up.le]

theorem line70 (sd:Joined60 D T r U ℓ t.P t.Q) (he:t.tier.e=13∨t.tier.e=14) (gift budget:ℝ)
 (valid:t.Gift70 ℓ gift)
 (ax0:0≤need60 D T ℓ) (ax1:need60 D T ℓ≤1477140)
 (width:b+T.natDegree≤8701) (hht:H₀≤4569306)
 (bound:(∑x∈places t.W,t.excess60 x)+(∑x∈places t.W,t.home70 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=zFlex60 t.tier.e
 let η:ℝ:=etaFlex60 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 let ax:=need60 D T ℓ
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-bonus71 t.tier.e/8*gift-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  recovery60 t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 rcases valid with rfl|⟨safe,q,upper,cash⟩
 ·rw[mul_zero,sub_zero]
  exact t.line60 _ _ ax0 ax1 (t.signal60 sd) width hht ((le_add_of_nonneg_right
   (Finset.sum_nonneg (fun x _=>by have:=bonus71_pos t.tier.e;unfold home70;split<;>positivity))).trans bound)
 intro w ht z η r ax
 have p:=(t.excessSum70 he safe).trans bound
 have paid:=t.extra70 sd he gift safe q upper cash
 have ne:70000000≤n₀:=by rw[Fintype.card_coe];exact_mod_cast t.n
 have low:0≤2097152-(D.n0:ℝ)-D.n1+D.n0:=by
  have k:=D.n_sum_eq_N
  norm_num[N] at k
  have nn:(D.n1:ℝ)≤2097152:=by exact_mod_cast (by omega:D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1+D.n0≤2097152:=by linarith
 apply scale60 z η (Fintype.card (↥t.labels)) w ht t.tier.G _
   (n₀*ax) _ ax r _
   (by unfold z zFlex60;split_ifs<;>norm_num) (by unfold z zFlex60;split_ifs<;>norm_num)
   (by unfold η etaFlex60;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.totalQ le_rfl
 ·norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η ax
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p,paid]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
