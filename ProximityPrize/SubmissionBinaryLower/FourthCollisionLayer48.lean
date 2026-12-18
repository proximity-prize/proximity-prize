import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveTFit47
import ProximityPrize.SubmissionBinaryLower.FourthCollisionPeel48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
open Layer47
def LayerPrice48:Prop:=
 ∀{D:KerD45Data},ChartNative47 D→(∀i,D.k i≤3)→Area D →
  ∀(U:Finset K) (P:K→ K[X]),Set.InjOn P U→(∀y∈U,(P y).natDegree≤1048575) →
  (∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0) →
  ∀(m l:ℕ) (C:Finset I),(∀i∈C,D.k i=0)→m*l≤C.card →
   (∀y∈U,1479141≤((fitsProjective47 D (P y) 1 1)\C).card+(l+480)) →
   (m=4∨m=32)→m*l≤D.n0→U.card≤(if m=4 then 3650000000000000 else if D.n0≤210 then 3650000000000000 else if D.n0≤340 then 2200000000000000 else if D.n0≤530 then 1460000000000000 else if D.n0≤860 then 800000000000000 else 90000010000)
theorem collision_layer48 (price:LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (ch:Chosen u g B) (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
  (td:v.t.natDegree=0) (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree)
  (m:ℕ) (sel:m=4∨m=32):
  (hits u.tag47 U m).card ≤ (if m=4 then 3650000000000000 else if (x.d u.z u.hz.mem).D.n0≤210 then 3650000000000000 else if (x.d u.z u.hz.mem).D.n0≤340 then 2200000000000000 else if (x.d u.z u.hz.mem).D.n0≤530 then 1460000000000000 else if (x.d u.z u.hz.mem).D.n0≤860 then 800000000000000 else 90000010000):=by
 have lo:2≤ m:=by omega
 obtain ⟨W,sub,inj,eq,pick⟩:=Layer47.select u.tag47 U m (fun y=>(u.bad47 x y).card)
 rw [←eq]
 by_cases ne:W.Nonempty
 case neg=> simp [Finset.not_nonempty_iff_eq_empty.mp ne]
 obtain ⟨a,ma,mx⟩:=Finset.exists_max_image W (fun y=>(u.bad47 x y).card) ne
 have sv:W⊆u.V:=fun y hy=>(all y (sub hy)).mem
 have ha:=sv ma
 have hm:=(u.good a ha).mem
 let d:=(x.d a hm).D
 have base (y:K) (hy:y∈W): ∃A:K[X],u.shift47 a y=u.denom y*A:=by
  have low:1<(group u.tag47 U (u.tag47 y)).card:=lo.trans (pick y hy).1
  obtain ⟨b,hb,nb⟩:=Finset.exists_mem_ne low y
  obtain ⟨mb,eb⟩:=Finset.mem_filter.mp hb
  exact u.shift_exists47 hq (sv hy) (all b mb).mem eb.symm nb.symm a
 choose! Q move using base
 have eqQ:=u.shift_injective47 a ha Q (fun y hy=>sv hy) inj move
 have deg: ∀y∈W,(Q y).natDegree≤1048575:=fun y h=>u.shift_degree47 ha (sv h) cap (move y h)
 have graph: ∀y∈W,d.f0.eval (Q y)=d.f1.eval (Q y)*(Q y).derivative∧d.f1.eval (Q y)≠0:=
  fun y h=>u.shift_graph47 x ha (sv h) (move y h)
 let loss:=(u.bad47 x a).card
 have fits:∀y∈W,1478661≤((fitsProjective47 d (Q y) 1 1)\u.drop50 g).card+loss:=by
  intro y hy
  refine le_trans ?_ ((u.shifted_fits47 x ha (sv hy) (all y (sub hy)).sn td (move y hy)).trans
   (Nat.add_le_add_left (mx y hy) _))
  decide
 obtain ⟨cm,smC,c0⟩:=u.bad_mass47 x hq ch all sz td ha m (pick a ma).1 (pick a ma).2
 have lm:m*loss≤ d.n0:=cm.trans smC
 have same:d.n0=(x.d u.z u.hz.mem).D.n0:=by
  unfold d KerD45Data.n0
  rw [(x.d a _).orders,(x.d u.z _).orders]
 rw [←same]
 exact price (x.chart a hm) (x.kcap a hm) (x.area a hm) W Q eqQ deg graph m loss (u.drop50 g) c0 cm
  (fun y hy=>by rw [←Nat.add_assoc];exact Nat.add_le_add_right (fits y hy) 480) sel lm
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
