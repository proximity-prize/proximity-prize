import ProximityPrize.SubmissionBinaryLower.PlainSharp60
import ProximityPrize.SubmissionBinaryLower.PlainBase60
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
  obtain ⟨W,wd,valid⟩:=(reserve44' NL span view F R (1:K[X]) m).add (Layout.pad54 Q tn pc)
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
  (e:E₀+3*1477620=4*1048575+cost D+14560)
  (s:64898800+8*E₀≤ S₀+Debt) (sd:Debt≤95000)
  (tr:7358980+2*E₀+Debt≤ T+190000) (tmax:T≤12000000)
  (tax:Funds44.scheme52 (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:
     ∀y∈U,earns44 P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
  (pay₁:
     ∀y∈U,earns44 P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7358980+2*E₀)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tax with a|b
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
