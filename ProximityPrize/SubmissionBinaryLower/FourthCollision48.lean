import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.UnitTickets72x12



import ProximityPrize.SubmissionBinaryLower.UnitTickets72x9

import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.PriceProofF3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE3263
import ProximityPrize.SubmissionBinaryLower.PriceProofP6463
import ProximityPrize.SubmissionBinaryLower.PriceProofG12863
import ProximityPrize.SubmissionBinaryLower.PriceProofG25663
import ProximityPrize.SubmissionBinaryLower.PriceProofF12863
import ProximityPrize.SubmissionBinaryLower.PriceProofF6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA6463
import ProximityPrize.SubmissionBinaryLower.PriceEarly65
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48

import ProximityPrize.SubmissionBinaryLower.SplitShape68
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.PayShape68
import ProximityPrize.SubmissionBinaryLower.ActiveShape68
set_option linter.all false
set_option Elab.async false
section ProofsFourthCollision48
set_option linter.all false
set_option Elab.async false
section UnitPriceJoin60
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (boost0:0≤boost) (boostT:boost≤50*dt)
 (pr:StrongSp73 x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (passF367 gate fit65 mv.base53 bound ri le band fee prices band.cap)
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (passP367 gate fit65 mv.base53 bound ri le band fee prices band.cap)
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,_,gg,w,wB⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (priceEarly65 gate fit65 mv bound early)
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact activeG32y60 gate boost0 boostT fit65 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG64y60 gate boost0 boostT fit65 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG128y60 gate fit65 low crs3 mv bound ri le boost0 boostT ((gg rfl).2)
   exact activeG256y60 hp lev gate boost0 boostT fit65 low crs3 mv bound ri le ((gg rfl).2)
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact activeF32y60 gate fit65 low crs3 mv bound ri le boost0 boostT (wB (by decide))
   ·exact activeF64y60 gate fit65 low crs3 mv bound ri le boost0 boostT (wB (by decide))
   exact activeF128y60 hp lev gate.short63 gate fit65.toBare69 low crs3 mv bound ri le boost0 boostT (wB (by decide))
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeP32y60 gate fit65 low crs3 mv bound ri le w)
   exact activeP64y60 hp lev gate fit65 low crs3 mv bound ri le boost0 boostT (wB (by decide))
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeA32y60 gate fit65 low crs3 mv bound ri le boost0 (wB (by decide))
   exact activeA64y60 hp lev gate fit65 low crs3 mv bound ri le boost0 (wB (by decide))
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeE32y60 gate fit65 low crs3 mv bound ri le w)
 apply Price72.boost72 boost0; apply Price71.to72; exact Price60.to71 (activeE64y60 hp lev gate fit65 low crs3 mv bound ri le w)
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitPriceJoin60

section UnitFourthCollision48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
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
namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
open B6407Prefix.Sphere47
theorem peel48 (m k:ℕ) (lo:2≤ m) (hi:m< k):
  U.card≤(keep tag U k).card+(m-1)*(hits tag U 1).card+(k-m)*(hits tag U m).card:=by
 rw[←sizes tag U,(keep_spec tag U k).2.2]
 simp only[hits,Finset.card_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 exact Finset.sum_le_sum (fun a _=>by split_ifs<;>simp only[mul_zero,mul_one]<;>omega)
theorem charge54 (n:ℕ) (hn:35≤n)
  (width:∀j:T,2≤(group tag U j).card→(group tag U j).card≤n):
  U.card≤2*(hits tag U 1).card+5*(hits tag U 3).card+28*(hits tag U 8).card+
   (n-35)*(hits tag U 36).card:=by
 rw[←sizes tag U]
 simp only[hits,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun a _=>?_
 have :=width a
 split_ifs<;>simp only[mul_zero,mul_one]<;>omega
end Layer47
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
open Layer47
section
def LayerPrice48:Prop:=
 ∀{D:KerD45Data},ChartNative47 D→(∀i,D.k i≤3)→Route47 D →
  ∀(U:Finset K) (P:K→ K[X]),Set.InjOn P U→(∀y∈U,(P y).natDegree≤1048575) →
  (∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0) →
  ∀(l:ℕ) (C:Finset I),(∀i∈C,D.k i=0)→
   (∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+2001)) →
   (∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1)) →
   C.card≤D.n0→∀B:ℕ,UnitCoupon72 l C.card B→U.card≤B
theorem collision_layer48 (price:LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (ch:Chosen u g B) (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<80501)
  (td:v.t.natDegree=0) (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree)
  (m:ℕ) (lo:2≤m) (B₀:ℕ) (pay:∀l:ℕ,m*l≤(u.drop50 g).card→UnitCoupon72 l (u.drop50 g).card B₀):
  (hits u.tag47 U m).card≤B₀:=by
 obtain ⟨W,sub,inj,eq,pick⟩:=Layer47.select u.tag47 U m (fun y=>(u.bad47 x y).card)
 rw[←eq]
 by_cases ne:W.Nonempty
 case neg=> simp[Finset.not_nonempty_iff_eq_empty.mp ne]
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
 have fits:∀y∈W,1477060≤((fitsProjective47 d (Q y) 1 1)\u.drop50 g).card+loss:=by
  intro y hy
  refine le_trans ?_ ((u.shifted_fits47 x ha (sv hy) (all y (sub hy)).sn td (move y hy)).trans
   (Nat.add_le_add_left (mx y hy) _))
  decide
 obtain ⟨cm,smC,c0⟩:=u.bad_mass47 x hq ch all sz td ha m (pick a ma).1 (pick a ma).2
 have sig63:∀y∈W,FullSignal67 d (fitsProjective47 d (Q y) 1 1):=by
  intro y hy
  let dy:=x.d y (u.good y (sv hy)).mem
  refine gapSignal63 d (Az y) _ ?_ ?_ ?_
  ·rw[←dy.fitSet];exact dy.D.hAz_card
  ·rw[(x.d a hm).weight,(x.d a hm).orders];exact gap63 y (sub hy)
  intro i hi hn
  have away:u.deviation47 g i=0:=by
   by_contra h
   exact hn (c0 i (by simp[drop50,h]))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩
  rw[eval_one,mul_one,(x.d a hm).received]
  apply mul_left_cancel₀ (u.denom_eval47 td (all y (sub hy)).sn i)
  have eq:=u.deviation_formula47 g a y i
  dsimp only at eq
  rw[away,mul_zero] at eq
  rw[←eval_mul,←move y hy,shift47,eval_add,eval_mul,u.msg_receiver47 x (sv hy) i hi]
  exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 exact price (x.chart a hm) (x.kcap a hm) (x.route a hm) W Q eqQ deg graph loss (u.drop50 g) c0
  (fun y hy=>by rw[←Nat.add_assoc];exact Nat.add_le_add_right (fits y hy) 2001) sig63 smC B₀ (pay loss cm)
end
section
open B6407HybridP64 (BadOn6407)
theorem positiveBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (td:v.t.natDegree=0)
  {a y:K} (ya:y≠a) (hy:u.Admit B g y) (ha:u.Admit B g a)
  (e:u.tag47 y=u.tag47 a):0<(u.bad47 x y).card:=by
 by_contra nh
 have no:=Finset.card_eq_zero.mp (le_antisymm (le_of_not_gt nh) (Nat.zero_le _))
 have ny:=hy.good.mem
 have na:=ha.good.mem
 have dy:(w.P y).natDegree≤wY:=by rw[x.msg y ny];exact (x.d y ny).D.hPdeg
 have da:(w.P a).natDegree≤wY:=by rw[x.msg a na];exact (x.d a na).D.hPdeg
 have non:=power_ne47 hq ya
 let r:=y^q+a^q
 let p₁:=C r⁻¹*(w.P y+w.P a)
 let p₀:=w.P y-C (y^q)*p₁
 have pd:p₁.natDegree≤wY:=by
  unfold p₁
  exact (natDegree_C_mul_le _ _).trans (natDegree_add_le _ _ |>.trans (max_le dy da))
 apply bad y ny
 refine ⟨p₀,p₁,natDegree_sub_le _ _ |>.trans (max_le dy ((natDegree_C_mul_le _ _).trans pd)),pd,?_⟩
 intro i hi
 have z:u.deviation47 g i=0:=by
  by_contra ng
  have h:i∈u.bad47 x y:=Finset.mem_filter.mpr ⟨hi,ng⟩
  rw[no] at h
  exact Finset.notMem_empty _ h
 have fy:=u.msg_receiver47 x hy.mem i hi
 have fa:(w.P a).eval (BinaryIRSProfile.domain i)=u₀ i+a^q*u₁ i:=by
  apply mul_right_cancel₀ (u.denom_eval47 td hy.sn i)
  have h:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.collision_det47 hy.mem ha.mem e)
  simp only[det47,eval_add,eval_zero,eval_mul,fy] at h
  have d:=u.deviation_formula47 g y a i
  dsimp only at d
  rw[z,mul_zero] at d
  linear_combination h-d
 have ev:p₁.eval (BinaryIRSProfile.domain i)=u₁ i:=by
  rw[show p₁=C r⁻¹*(w.P y+w.P a) from rfl,eval_mul,eval_C,eval_add,fy,fa,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul]
  exact inv_mul_cancel_left₀ non _
 exact ⟨by rw[show p₀=w.P y-C (y^q)*p₁ from rfl,eval_sub,eval_mul,eval_C,fy,ev,add_sub_cancel_right],ev⟩
theorem widthBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
  (j:RatK) (hit:2≤(group u.tag47 U j).card) :
  (group u.tag47 U j).card≤(u.drop50 g).card:=by
 obtain ⟨y,hy,minimal⟩:=Finset.exists_min_image (group u.tag47 U j)
  (fun y=>(u.bad47 x y).card) (Finset.card_pos.mp (by omega))
 obtain ⟨a,ha,neq⟩:=Finset.exists_mem_ne (show 1<(group u.tag47 U j).card from hit) y
 obtain ⟨my,ey⟩:=Finset.mem_filter.mp hy
 obtain ⟨ma,ea⟩:=Finset.mem_filter.mp ha
 have pos:=u.positiveBad51 x hq bad td neq.symm (all _ my) (all _ ma) (ey.trans ea.symm)
 have cost:=u.bad_mass47 x hq ch all sz td (a:=y) (y:=y) (all _ my).mem
  (group u.tag47 U j).card (by rw[ey]) (by rw[ey];exact minimal)
 exact (Nat.le_mul_of_pos_right _ pos).trans cost.1
theorem pool60 (x:Pin f w g P Az) (hq:q=1∨q=2)
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) {N:ℕ} (pool:(U.image u.tag47).card≤N):
  U.card≤N*95486+5:=by
 by_cases sz:6≤U.card
 case neg=>omega
 have bound (j:RatK) (_:j∈U.image u.tag47):
    (U.filter fun y=>u.tag47 y=j).card≤95486:=by
  change (group u.tag47 U j).card≤95486
  by_cases hit:2≤(group u.tag47 U j).card
  case neg=>omega
  obtain ⟨y,hy,mn⟩:=Finset.exists_min_image (group u.tag47 U j)
    (fun y=>(u.bad47 x y).card) (Finset.card_pos.mp (by omega))
  obtain ⟨a,ha,ne⟩:=Finset.exists_mem_ne hit y
  obtain ⟨my,ey⟩:=Finset.mem_filter.mp hy
  obtain ⟨ma,ea⟩:=Finset.mem_filter.mp ha
  have td:=(u.collision_cap47 hq (all _ ma).mem (all _ my).mem (ea.trans ey.symm) ne).1
  have hv:=(all _ my).mem
  have mass:=u.bad_mass47 x hq ch all sz td (a:=y) (y:=y) hv 2
    (by rw[ey];exact hit) (by rw[ey];exact mn)
  have low:=(x.area y (u.good y hv).mem).low
  exact (u.widthBad51 x hq bad ch all sz td j hit).trans (mass.2.1.trans (by omega))
 have c:=Finset.sum_le_sum bound
 rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=U.image u.tag47) (f:=u.tag47)
    (fun {_} h=>Finset.mem_image_of_mem _ h),Finset.sum_const,smul_eq_mul] at c
 exact c.trans ((Nat.mul_le_mul_right 95486 pool).trans (Nat.le_add_right _ _))
end
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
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
open B6407Prefix.Sphere47
private theorem counts54 (N:ℕ→ℕ) (c size:ℕ) (small:c≤850)
  (first:N 1≤187200000000000000)
  (cover:∀n:ℕ,35≤n→c≤n→size≤2*N 1+5*N 3+28*N 8+(n-35)*N 36)
  (bill:∀m:ℕ,2≤m→∀z:ℕ,(∀l:ℕ,m*l≤c→UnitCoupon72 l c z)→N m≤z):
  size≤1330000000000000000:=by
 by_cases c0:c≤118
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy0x3 (by omega) c0 h)
  have p8:=bill 8 (by decide) 8000000000000000 (fun l h=>unitBuy0x8 (by omega) c0 h)
  have p36:=bill 36 (by decide) 8000000000000000 (fun l h=>unitBuy0x36 (by omega) c0 h)
  have z:=cover 118 (by decide) c0
  clear * - z first p3 p8 p36;omega
 by_cases c1:c≤177
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy119x3 (by omega) c1 h)
  have p8:=bill 8 (by decide) 6300000000000000 (fun l h=>unitBuy119x8 (by omega) c1 h)
  have p36:=bill 36 (by decide) 5064000000000000 (fun l h=>unitBuy119x36 (by omega) c1 h)
  have z:=cover 177 (by decide) c1
  clear * - z first p3 p8 p36;omega
 by_cases c2:c≤221
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy178x3 (by omega) c2 h)
  have p8:=bill 8 (by decide) 5250000000000000 (fun l h=>unitBuy178x8 (by omega) c2 h)
  have p36:=bill 36 (by decide) 4020000000000000 (fun l h=>unitBuy178x36 (by omega) c2 h)
  have z:=cover 221 (by decide) c2
  clear * - z first p3 p8 p36;omega
 by_cases c3:c≤235
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy222x3 (by omega) c3 h)
  have p8:=bill 8 (by decide) 5250000000000000 (fun l h=>unitBuy222x8 (by omega) c3 h)
  have p36:=bill 36 (by decide) 3743000000000000 (fun l h=>unitBuy222x36 (by omega) c3 h)
  have z:=cover 235 (by decide) c3
  clear * - z first p3 p8 p36;omega
 by_cases c4:c≤271
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy236x3 (by omega) c4 h)
  have p8:=bill 8 (by decide) 4421000000000000 (fun l h=>unitBuy236x8 (by omega) c4 h)
  have p36:=bill 36 (by decide) 3269000000000000 (fun l h=>unitBuy236x36 (by omega) c4 h)
  have z:=cover 271 (by decide) c4
  clear * - z first p3 p8 p36;omega
 by_cases c5:c≤303
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy272x3 (by omega) c5 h)
  have p8:=bill 8 (by decide) 4400000000000000 (fun l h=>unitBuy272x8 (by omega) c5 h)
  have p36:=bill 36 (by decide) 2875000000000000 (fun l h=>unitBuy272x36 (by omega) c5 h)
  have z:=cover 303 (by decide) c5
  clear * - z first p3 p8 p36;omega
 by_cases c6:c≤329
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy304x3 (by omega) c6 h)
  have p8:=bill 8 (by decide) 4400000000000000 (fun l h=>unitBuy304x8 (by omega) c6 h)
  have p36:=bill 36 (by decide) 2627000000000000 (fun l h=>unitBuy304x36 (by omega) c6 h)
  have z:=cover 329 (by decide) c6
  clear * - z first p3 p8 p36;omega
 by_cases c7:c≤374
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy330x3 (by omega) c7 h)
  have p8:=bill 8 (by decide) 3586000000000000 (fun l h=>unitBuy330x8 (by omega) c7 h)
  have p36:=bill 36 (by decide) 2341000000000000 (fun l h=>unitBuy330x36 (by omega) c7 h)
  have z:=cover 374 (by decide) c7
  clear * - z first p3 p8 p36;omega
 by_cases c8:c≤443
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy375x3 (by omega) c8 h)
  have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>unitBuy375x8 (by omega) c8 h)
  have p36:=bill 36 (by decide) 1957000000000000 (fun l h=>unitBuy375x36 (by omega) c8 h)
  have z:=cover 443 (by decide) c8
  clear * - z first p3 p8 p36;omega
 by_cases c9:c≤475
 ·have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>unitBuy444x3 (by omega) c9 h)
  have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>unitBuy444x8 (by omega) c9 h)
  have p36:=bill 36 (by decide) 1819000000000000 (fun l h=>unitBuy444x36 (by omega) c9 h)
  have z:=cover 475 (by decide) c9
  clear * - z first p3 p8 p36;omega
 by_cases c10:c≤690
 ·have p3:=bill 3 (by decide) 12394000000000000 (fun l h=>unitBuy476x3 (by omega) c10 h)
  have p8:=bill 8 (by decide) 2561000000000000 (fun l h=>unitBuy476x8 (by omega) c10 h)
  have p36:=bill 36 (by decide) 1254000000000000 (fun l h=>unitBuy476x36 (by omega) c10 h)
  have z:=cover 690 (by decide) c10
  clear * - z first p3 p8 p36;omega
 by_cases c11:c≤850
 ·have p3:=bill 3 (by decide) 14004000000000000 (fun l h=>unitBuy691x3 (by omega) c11 h)
  have p8:=bill 8 (by decide) 2400000000000000 (fun l h=>unitBuy691x8 (by omega) c11 h)
  have p36:=bill 36 (by decide) 900000000000000 (fun l h=>unitBuy691x36 (by omega) c11 h)
  have z:=cover 850 (by decide) c11
  clear * - z first p3 p8 p36;omega
 omega
theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
  (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<80501)
  (first:∀W⊆U,Set.InjOn u.tag47 W→W.card≤187200000000000000):
  ∃D⊆U,U.card≤D.card+1330000000000000000∧(D.image u.tag47).card≤90000010000:=by
 by_cases coll:Set.InjOn u.tag47 U
 ·have s:=first U (Finset.Subset.refl U) coll
  exact ⟨∅,Finset.empty_subset _,by simp;omega,by simp⟩
 by_cases sz:6≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,by omega,Finset.card_image_le.trans (by omega)⟩
 have pair:∃y∈U,∃a∈U,u.tag47 y=u.tag47 a∧y≠a:=by
  by_contra! h
  exact coll (fun y hy a ha e=>h y hy a ha e)
 obtain ⟨y,hy,a,ha,e,ne⟩:=pair
 obtain ⟨td,cap⟩:=u.collision_cap47 hq (all y hy).mem (all a ha).mem e ne
 let tag:=u.tag47
 let C:=(u.drop50 g).card
 have bill:=u.collision_layer48 price x hq ch all sz gap63 td cap
 obtain ⟨R,sr,ir,cr,_⟩:=Layer47.select tag U 1 (fun _=>0)
 have ss:(Layer47.hits tag U 1).card≤187200000000000000:=by rw[←cr];exact first R sr ir
 by_cases small:C≤850
 ·have widths (n:ℕ) (hn:35≤n) (cn:C≤n) :=
   Layer47.charge54 tag U n hn (fun j h=>(u.widthBad51 x hq bad ch all sz td j h).trans cn)
  have paid:=counts54 (fun m=>(Layer47.hits tag U m).card) C U.card small ss widths bill
  exact ⟨∅,Finset.empty_subset _,by simpa using paid,by simp⟩
 -- Above 850 the seven-fold layer can use the last small-case ticket.
 have p7:(Layer47.hits tag U 7).card≤3000000000000000:=
  bill 7 (by decide) _ (fun l h=>unitBuy851x7 (show 851≤C by omega) h)
 have p36:(Layer47.hits tag U 36).card≤90000010000:=
  bill 36 (by decide) _ (fun l h=>unitBuy851x36 (show 851≤C by omega) h)
 obtain ⟨sub,im,_⟩:=Layer47.keep_spec tag U 36
 have cnt:=Layer47.peel48 tag U 7 36 (by decide) (by decide)
 refine ⟨_,sub,?_,(Finset.card_le_card im).trans p36⟩
 clear * - p7 ss cnt
 omega
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFourthCollision48
end ProofsFourthCollision48

section ProofsSplitShape68
set_option linter.all false
set_option Elab.async false
section UnitBlockInfNatPartition51
section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
def Plan51 (u:v.Equiv w) (x:Pin f w g P Az) (lite:Bool) (V:Finset K) (o d β:ℕ) (tax:K→ℕ):Prop:=
 β≤1∧(β=0→p.r₀.derivative=0∧p.r₁.derivative=0) ∧
 (∀y∈V,tax y≤10240*(p.r u.z).natDegree) ∧
 ((o=0∧d=0∧tax=0∧((β=0∧(p.r u.z).natDegree≤36) ∨
  β=1∧∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
  (o=1∧d=(p.r u.z).natDegree∧36≤ d∧tax=gain u lite∧β=0 ∧
  ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))
theorem prepare51 (lite:Bool) (hq:q=1∨q=2) (wh:g.WF≤5607050) {U:Finset K} {B:K→ K[X]}
  (ok:∀y∈U,u.Admit B g y):
  ∃V⊆U,U.card≤ V.card+30000000∧∃o d β:ℕ,∃tax:K→ℕ,Plan51 u x lite V o d β tax:=by
 by_cases z:(p.r₀*p.r₁).derivative=0
 ·have flat:=split_flat z
  by_cases sm:(p.r u.z).natDegree≤36
  ·exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,0,by decide,fun _=>flat,fun _ _=>Nat.zero_le _,
    .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,sm⟩⟩⟩
  let a:=x.d u.z u.hz.mem
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
  have ub:=a.D.natDegree_ResY_le
  rw[a.weight] at ub
  norm_num[wY] at ub
  exact ⟨V,sub,by omega,1,_,0,gain u lite,by decide,fun _=>flat,fun y _=>by unfold gain;cases lite<;>norm_num[Pole48.Count.factor53]<;>omega,
   .inr ⟨rfl,rfl,by omega,rfl,rfl,cl⟩⟩
 obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
 have wd:=derivative_size (p:=p)
 exact ⟨V,sub,by omega,0,0,1,0,by decide,by intro h;contradiction,fun _ _=>Nat.zero_le _,
  .inl ⟨rfl,rfl,rfl,.inr ⟨rfl,fun y h=>full_gap u x (ok y (sub h)) (cl y h)⟩⟩⟩
end

end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlockInfNatPartition51

section UnitSplitShape68
section EarlierProof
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def gain68 (lite:Bool) (y:K):=5*Pole48.Count68.factor53 lite*(p.r u.z).natDegree -
    4*Pole48.Count68.factor53 lite*(gap u y).natDegree
def gain71 (lite:Bool) (y:K):=(5*Pole48.Count68.factor53 lite+2200)*(p.r u.z).natDegree -
    (4*Pole48.Count68.factor53 lite+2200)*(gap u y).natDegree
def gainCold71 (lite:Bool) (y:K):=(5*Pole48.Count.factor53 lite+620)*(p.r u.z).natDegree -
    (4*Pole48.Count.factor53 lite+620)*(gap u y).natDegree
theorem composeFor71 {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=gap u y*e∧gap u y∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=gap u y^4*h:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[←(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,e,h,fr,re,hit,hc,?_⟩
 ·rw[←KerD45Data.f1]
  exact he
end
section
theorem route71 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) {V:Finset K} (pk:ResiduePacket71 u V):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤364176 ∧
   G.Passage73 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) (fun y=>if y∈V then gain71 u lite y else gain68 u lite y):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 obtain ⟨N,H,nd,hd₁,test⟩:=pk
 refine ⟨N,H,nd,hd₁,?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,e,h,fr,re,hit,hc,he⟩:=composeFor71 u x (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,gap u y,e,h,fr,?_,?_,re,hit,hc,he,?_⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact (ok y hy).good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  by_cases pos:y∈V
  ·obtain ⟨be,eh,dv⟩:=test y pos e re
   rw[x.msg _ (ok y hy).good.mem,(x.d y _).message] at dv
   refine Or.inl ⟨be,eh,dv,?_⟩
   dsimp only
   rw[if_pos pos,gain71,u.same _ (ok y hy).mem]
   clear * - eq
   cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
  right
  dsimp only
  rw[if_neg pos,gain68,u.same _ (ok y hy).mem]
  clear * - eq
  cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
end
section
theorem routeCold71 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) {V:Finset K} (pk:ResiduePacket71 u V):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤364176 ∧
   G.Passage71 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count.factor53 lite) (fun y=>if y∈V then gainCold71 u lite y else gain u lite y):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 obtain ⟨N,H,nd,hd₁,test⟩:=pk
 refine ⟨N,H,nd,hd₁,?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,e,h,fr,re,hit,hc,he⟩:=composeFor71 u x (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,gap u y,e,h,fr,?_,?_,re,hit,hc,he,?_⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact (ok y hy).good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  by_cases pos:y∈V
  ·obtain ⟨be,eh,dv⟩:=test y pos e re
   rw[x.msg _ (ok y hy).good.mem,(x.d y _).message] at dv
   refine Or.inl ⟨be,eh,dv,?_⟩
   dsimp only
   rw[if_pos pos,gainCold71,u.same _ (ok y hy).mem]
   clear * - eq
   cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
  right
  dsimp only
  rw[if_neg pos,gain,u.same _ (ok y hy).mem]
  clear * - eq
  cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
end
section
theorem compose68 (lite:Bool) {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=b*e∧b∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=b^4*h ∧
  gain68 u lite y≤Pole48.Count68.factor53 lite*(p.r u.z).natDegree+4*Pole48.Count68.factor53 lite*e.natDegree:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[←(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,gap u y,e,h,fr,re,hit,hc,?_,?_⟩
 ·rw[←KerD45Data.f1]
  exact he
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[←re];exact hy.good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw[gain68,u.same _ hy.mem]
  cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
end
section
include x in
theorem route68 (lite:Bool) (hq:q=1∨q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K→ K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY):
  ∃G:Pole48.Graph K q (p.r u.z).natDegree,G.S=U ∧
   ∃A:K[X],A≠0∧A.natDegree≤364176 ∧
   G.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) (gain68 u lite):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,b,e,h,fr,re,hit,hc,he,gn⟩:=compose68 u x lite (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,b,e,h,fr,?_,?_,re,hit,hc,he,gn⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
section
open B6430StrongFourthGates.Motion68 (Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
set_option maxHeartbeats 2000000
theorem paymentExc68 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} {packet:ℕ→ℕ→Prop} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:Bound68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:PulseExc68 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count68.charged53 lite d) ix β)
  (cost:B≤5580*(x.d u.z u.hz.mem).D.n0+10410*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤54800000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(236880+2*(x.d u.z u.hz.mem).D.n3)+231900000)
  (low:∀ z∈W,B≤5580*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=1∧36≤ d∧d≤9030 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤364176 ∧
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.counts73
 have high:B≤120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold PulseExc68 at pass
 rw[n0,n1,n3,ex,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion68.Exc73.pay51 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion68.Exc73.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by have:=led.room;omega,small.2⟩ ⟨by omega,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion68.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion68.part g cap
  rw[show B6430StrongFourthGates.Motion68.exceptional g=B6430StrongFourthGates.Motion48.exceptional g from rfl] at eq
  have te:(three g).card=count g.k 3:=rfl
  change count g.k 0+count g.k 1+count g.k 3+(regular g).card+(B6430StrongFourthGates.Motion68.Exc73.missed73 g).card=2097152 at eq
  unfold B6430StrongFourthGates.Motion68.Exc73.effective B6430StrongFourthGates.Motion68.Exc73.workload B6430StrongFourthGates.Motion68.Exc73.gate2Weight B6430StrongFourthGates.Motion68.Exc73.A48
  rw[natDegree_normalize,te]
  omega
theorem payment68 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} {packet:ℕ→ℕ→Prop} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:Bound68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:Pulse68 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count68.charged53 lite d) ix β)
  (cost:B≤5580*(x.d u.z u.hz.mem).D.n0+10410*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤54800000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(236880+2*(x.d u.z u.hz.mem).D.n3)+231900000)
  (low:∀ z∈W,B≤5580*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=1∧36≤ d∧d≤9030 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤364176 ∧
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B≤120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Pulse68 at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion68.pay51 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion68.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion68.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion68.part g cap
  rw[show B6430StrongFourthGates.Motion68.exceptional g=B6430StrongFourthGates.Motion48.exceptional g from rfl] at eq
  have te:(three g).card=count g.k 3:=rfl
  unfold effective workload gate2Weight A48
  rw[natDegree_normalize,te]
  omega
theorem paymentHot71 (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ→ℕ→Prop} {lite:Bool} {packet:ℕ→ℕ→Prop} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:Bound68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:7000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K→ℕ)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p0.tight=true)
  (ready:Pole48.Infinity51.Ready g.F W (g.WF-1048574) ix β)
  (pass:Pulse68 (x.d u.z u.hz.mem).D v.t B o (Pole48.Count68.charged53 lite d) ix β)
  (cost:B≤5580*(x.d u.z u.hz.mem).D.n0+10410*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B≤54800000 ∨
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B≤2200*(236880+2*(x.d u.z u.hz.mem).D.n3)+231900000)
  (low:∀ z∈W,B≤5580*mass g Az z+tax z)
  (mode:(o=0∧d=0∧tax=0)∨(o=4∧36≤ d∧d≤9030 ∧
    ∃a:Pole48.Graph K q d,a.S=W∧∃A:K[X],A≠0∧A.natDegree≤364176 ∧
     a.Passage73 A g.F BinaryIRSProfile.domain P (normalize v.t) (Pole48.Count68.factor53 lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (4282000000000000000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i≤3:=by rw[←a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=same_counts a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=joint_positions (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B≤120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Pulse68 at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine B6430StrongFourthGates.Motion68.pay71 g hq win.lower wh (by have:=win.height;omega) (quartic_lower _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (B6430StrongFourthGates.Motion68.charge50 g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[← (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[←KerD45Data.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[←(pick y hy).fitSet]
  exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[←(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>fit_unit (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact B6430StrongFourthGates.Motion68.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[←(pick y hy).fitSet]
   exact (show A48≤ B6407HybridP64.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[←(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=B6430StrongFourthGates.Motion68.part g cap
  rw[show B6430StrongFourthGates.Motion68.exceptional g=B6430StrongFourthGates.Motion48.exceptional g from rfl] at eq
  have te:(three g).card=count g.k 3:=rfl
  unfold effective workload gate2Weight A48
  rw[natDegree_normalize,te]
  omega
end
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion68 (Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
def Plan68 (u:v.Equiv w) (x:Pin f w g P Az) (lite:Bool) (V:Finset K) (o d β:ℕ) (tax:K→ℕ):Prop:=
 β≤1∧(β=0→p.r₀.derivative=0∧p.r₁.derivative=0) ∧
 (∀y∈V,tax y≤8210*(p.r u.z).natDegree) ∧
 ((o=0∧d=0∧tax=0∧((β=0∧(p.r u.z).natDegree≤36) ∨
  β=1∧∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
  (o=1∧d=(p.r u.z).natDegree∧36≤ d∧tax=gain68 u lite∧β=0 ∧
  ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))
theorem prepare68 (lite:Bool) (hq:q=1∨q=2) (wh:g.WF≤5607050) {U:Finset K} {B:K→ K[X]}
  (ok:∀y∈U,u.Admit B g y):
  ∃V⊆U,U.card≤ V.card+30000000∧∃o d β:ℕ,∃tax:K→ℕ,Plan68 u x lite V o d β tax:=by
 by_cases z:(p.r₀*p.r₁).derivative=0
 ·have flat:=split_flat z
  by_cases sm:(p.r u.z).natDegree≤36
  ·exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,0,by decide,fun _=>flat,fun _ _=>Nat.zero_le _,
    .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,sm⟩⟩⟩
  let a:=x.d u.z u.hz.mem
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
  have ub:=a.D.natDegree_ResY_le
  rw[a.weight] at ub
  norm_num[wY] at ub
  exact ⟨V,sub,by omega,1,_,0,gain68 u lite,by decide,fun _=>flat,fun y _=>by unfold gain68;cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega,
   .inr ⟨rfl,rfl,by omega,rfl,rfl,cl⟩⟩
 obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
 have wd:=derivative_size (p:=p)
 exact ⟨V,sub,by omega,0,0,1,0,by decide,by intro h;contradiction,fun _ _=>Nat.zero_le _,
  .inl ⟨rfl,rfl,rfl,.inr ⟨rfl,fun y h=>full_gap u x (ok y (sub h)) (cl y h)⟩⟩⟩
end
def Pool71 (u:v.Equiv w) (W:Finset K) (amt:K→ℕ) (n c bonus:ℕ):Prop:=
 (p.r₀*p.r₁).derivative=0 →
 ∀T₇₁⊆W,90000010000<(T₇₁.image u.tag47).card →
  (∀y∈T₇₁,c≤(gap u y).natDegree) →
  (∀y∈T₇₁,8*(c+bonus)+5*amt y≤8*(gap u y).natDegree+5*n) →
  ∃V⊆T₇₁,T₇₁.card≤V.card+40000000∧ResiduePacket71 u V

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0))
include led in
theorem escape51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  {o d β:ℕ} {tax:K→ℕ} (plan:Plan51 u x lite V o d β tax) (us:U⊆V)
  (passed:∀y∈U,Dual51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6262*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 obtain ⟨bl,flat,price,plan⟩:=plan
 have a:=price y (us hy)
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have pass:=passed y hy
 have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤10240*d:=by
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
  ·simp
  ·exact ⟨le_rfl,le_rfl,a⟩
 have bd:6262*mass g Az y+tax y≤6262*(x.d u.z u.hz.mem).D.n0+10240*d:=by omega
 have safe:=led.active _ _ lm (no y hy)
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix β:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) β flat
 by_cases old:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β
 case pos=>
  obtain ⟨C,cB,pass',tl⟩:=safe.reduce old (by have:=ck.1;omega) ck.2.1
  refine payment51 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d C
   tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass' (by omega) tl
   (fun z hz=>cB.trans (min z hz)) ?_
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
  ·exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨rfl,ge,by have:=led.small;omega,route u x lite hq (by omega)
   (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
 have tl:=safe.refused old (by have:=ck.1;omega) ck.2.1
 have pass:=(Or.resolve_left pass old).2
 refine paymentExc51 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d (6262*mass g Az y+tax y)
  tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass (by omega) tl
  (fun z hz=>min z hz) ?_
 rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
 ·exact .inl ⟨rfl,rfl,rfl⟩
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route u x lite hq (by omega)
  (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
include led in
theorem payCold71 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  (ge:36≤(p.r u.z).natDegree)
  (flat:p.r₀.derivative=0∧p.r₁.derivative=0)
  (cl:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  {T:Finset K} (pk:ResiduePacket71 u T)
  (passed:∀y∈U,Pulse51 (x.d u.z u.hz.mem).D v.t
    (6262*mass g Az y+(if y∈T then gainCold71 u lite y else gain u lite y)) 4
    (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 let tax:K→ℕ:=fun y=>if y∈T then gainCold71 u lite y else gain u lite y
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6262*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 have a:tax y≤10860*(p.r u.z).natDegree:=by
  unfold tax gainCold71 gain
  split<;>cases lite<;>norm_num[Pole48.Count.factor53]<;>omega
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have safe:=led.active _ _ lm (no y hy)
 have pass:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) 4 (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0:=passed y hy
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass le_rfl le_rfl
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix 0:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) 0 (fun _=>flat)
 refine paymentCold71 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) (by omega) gap52 p0 ed dd 4 _ C
  tax (by decide) (fun _=>tight flat.1 flat.2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 exact .inr ⟨rfl,ge,by have:=led.small;omega,routeCold71 u x lite hq (by omega)
  flat.1 flat.2 ok cl pk⟩

end
section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0))
include led in
theorem slice51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 by_cases large:110000000000≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
   small_payment47 (by rcases hq with rfl|rfl<;>omega),by simp⟩
 obtain ⟨V,sv,av,o,d,β,tax,plan⟩:=prepare51 u x lite hq wh ok
 have td:v.t.natDegree≤5320:=by have:=led.small;omega
 obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
  (fun y hy=>(ok _ (sv hy)).st) td (by omega)
 let H:=ys.filter (BillPay70 507 u x U₀ ix)
 let E:=ys\H
 have es:E⊆ys:=Finset.sdiff_subset
 have hs:H⊆ys:=Finset.filter_subset _ _
 have sub:ys⊆U:=sy.trans sv
 have finish:∀R⊆E,E.card≤R.card+90000010000 →
   FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q) →
   ∃R⊆U,∃T⊆U\R,U.card≤ T.card+R.card+200000000000 ∧
    FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q)∧∀y∈T,BillPay70 507 u x U₀ ix y:=by
  intro R re sz pay
  refine ⟨R,re.trans (es.trans sub),H,?_,?_,pay,fun y hy=>(Finset.mem_filter.mp hy).2⟩
  ·intro y hy
   exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp (re m)).2 hy⟩
  have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
  omega
 have eu:E⊆U:=es.trans sub
 have ev:E⊆V:=es.trans sy
 have no:∀y∈E,¬BillPay70 507 u x U₀ ix y:=by
  intro y h b
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)
 by_cases big:100000000000≤ E.card
 case neg=>exact finish E (Finset.Subset.refl _) (by omega) (small_payment47 (by rcases hq with rfl|rfl<;>omega))
 by_cases allPass:∀y∈E,Dual51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β
 ·obtain ⟨p0,ed,dd,tight⟩:=good E es (by omega)
  apply finish E (Finset.Subset.refl _) (by omega)
  exact escape51 u x led hq win wh (fun y h=>ceil y (eu h))
   (fun y h=>gap52 y (eu h)) (fun y h=>ok _ (eu h)) big p0 ed dd tight pa idx plan ev allPass no
 push Not at allPass
 obtain ⟨y,hy,ng⟩:=allPass
 have lm:∀a:K,mass g Az a≤(x.d u.z u.hz.mem).D.n0:=by
  intro a
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have alt:AlternativeCold71 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix (p.r u.z) U₀ lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0) (mass g Az y) (gap u y).natDegree:=by
  refine Or.resolve_left (led.offer _ _ (lm y) (ceil y (eu hy)) ?_) (no y hy)
  rcases plan.2.2.2 with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,rfl,_⟩
  ·rcases det with ⟨rfl,sm⟩|⟨rfl,fg⟩
   ·have ng:=fun p=>ng (Or.inl p)
    exact .inl ⟨by cases lite<;>simpa [Pole48.Count.charged53] using ng,sm⟩
   ·have ng:=fun p=>ng (Or.inl p)
    exact .inr (.inl ⟨by cases lite<;>simpa [Pole48.Count.charged53] using ng,fg y (ev hy)⟩)
  exact .inr (.inr ⟨ge,fun h=>ng (.inl h),.inl (fun h=>ng (.inr ⟨rfl,h⟩))⟩)
 obtain ⟨_,flat,_,plan'⟩:=plan
 rcases plan' with ⟨_,_,_,det⟩|⟨_,_,ge,_,rfl,cl⟩
 ·rcases det with ⟨_,sm⟩|⟨_,fg⟩
  ·exact (not_lt_of_ge sm alt.1.1).elim
  exact (ne_of_lt alt.2.1 (fg y (ev hy))).elim
 have fb:=flat rfl
 let need (a:K):=¬Pulse51 (x.d u.z u.hz.mem).D v.t
   (6262*mass g Az a+gain u lite a) 4 (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0
 let F₇₁:=E.filter need
 have fe:F₇₁⊆E:=Finset.filter_subset _ _
 have more:∀a∈F₇₁,(∀z∈F₇₁,(gap u z).natDegree≤(gap u a).natDegree →
    Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0 (gap u z).natDegree ((5*((x.d u.z u.hz.mem).D.n0-mass g Az a)+8*((gap u a).natDegree-(gap u z).natDegree))/8)) ∧
   (gap u a).natDegree<(p.r u.z).natDegree ∧
   Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az a+gainCold71 u lite a) 4
    (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0:=by
  intro a ha
  have ca:=(ok a (eu (fe ha))).mem
  have bound:(gap u a).natDegree≤(p.r u.z).natDegree:=by
   rw[u.same a ca]
   exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ ca).rn
  have pair73:=alt.2.2.2 _ _ (lm a) bound (no a (fe ha)) (Finset.mem_filter.mp ha).2
  have ex:=(pair73 _ _ le_rfl (Finset.mem_filter.mp ha).2).2
  refine ⟨fun z hz hza=>(pair73 _ _ hza (Finset.mem_filter.mp hz).2).1,?_⟩
  by_cases old:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az a+gain u lite a) 1
   (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0
  ·have diff:=ex old
   refine ⟨by omega,?_⟩
   clear * - old diff
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at old ⊢
   unfold gainCold71
   unfold gain at old
   cases lite<;>simp only[Pole48.Count.factor53, if_true, Bool.false_eq_true, if_false] at old ⊢<;>omega
  by_cases offered:Pulse51 (x.d u.z u.hz.mem).D v.t (6262*mass g Az a+gainCold71 u lite a) 4
   (Pole48.Count.charged53 lite (p.r u.z).natDegree) ix 0
  ·refine ⟨?_,offered⟩
   by_contra notlt
   have eq:(gap u a).natDegree=(p.r u.z).natDegree:=by omega
   clear * - old offered eq
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at old offered
   unfold gainCold71 at offered
   unfold gain at old
   rw[eq] at old offered
   cases lite<;>simp only[Pole48.Count.factor53, if_true, Bool.false_eq_true, if_false] at old offered<;>omega
  have extra:=(led.offer _ _ (lm a) (ceil a (eu (fe ha))) (.inr (.inr ⟨alt.1.1.le,old,.inr ⟨alt.1.2,offered⟩⟩))).resolve_left (no a (fe ha))
  exact ⟨extra.2.1,extra.2.2.1⟩
 have packet:∃T⊆F₇₁,F₇₁.card≤T.card+90000010000∧ResiduePacket71 u T:=by
  by_cases size:90000010000<F₇₁.card
  ·obtain ⟨z,hz,mn⟩:=Finset.exists_min_image F₇₁ (fun a=>(gap u a).natDegree) (Finset.card_pos.mp (by omega))
   have inj:=tagInj71 u hq (W:=F₇₁) (fun a ha=>(ok _ (eu (fe ha))).mem) (fun a ha=>(more a ha).2.1)
   have dv:(p.r₀*p.r₁).derivative=0:=by rw[derivative_mul,fb.1,fb.2,zero_mul,mul_zero,add_zero]
   let bonus73 (a:K):=(5*((x.d u.z u.hz.mem).D.n0-mass g Az a)+8*((gap u a).natDegree-(gap u z).natDegree))/8
   obtain ⟨a,ha,amin⟩:=Finset.exists_min_image F₇₁ bonus73 (Finset.card_pos.mp (by omega))
   have valid73 (b:K) (hb:b∈F₇₁):
     8*((gap u z).natDegree+bonus73 a)+5*mass g Az b≤8*(gap u b).natDegree+5*(x.d u.z u.hz.mem).D.n0:=by
    have best:=amin _ hb
    have low:=mn _ hb
    have hi:=lm b
    clear * - best low hi
    unfold bonus73 at best ⊢
    omega
   obtain ⟨T,tf,st,pk⟩:=(more a ha).1 z hz (mn a ha) dv F₇₁ (fe.trans (eu.trans incl))
    (by rw[Finset.card_image_of_injOn inj];exact size) mn valid73
   exact ⟨T,tf,by omega,pk⟩
  exact ⟨∅,Finset.empty_subset _,by simp;omega,0,0,by simp,by simp,by simp⟩
 obtain ⟨T,tf,st,pk⟩:=packet
 let R:=E\(F₇₁\T)
 have re:R⊆E:=Finset.sdiff_subset
 refine finish R re ?_ ?_
 ·have c:=Finset.card_sdiff_add_card_eq_card tf
  have c':R.card+(F₇₁\T).card=E.card:=Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans fe)
  omega
 by_cases sz:100000000000≤R.card
 case neg=>exact small_payment47 (by rcases hq with rfl|rfl<;>omega)
 obtain ⟨p0,ed,dd,tight⟩:=good R (re.trans es) (by omega)
 refine payCold71 u x led hq win wh (fun a ha=>ceil a (eu (re ha))) (fun a ha=>gap52 a (eu (re ha)))
  (fun a ha=>ok _ (eu (re ha))) sz p0 ed dd tight pa idx alt.1.1.le fb (fun a ha=>cl a (ev (re ha))) pk ?_ (fun a ha=>no a (re ha))
 intro a ha
 split
 ·next ht=>exact (more a (tf ht)).2.2
 next ht=>
  by_contra pos
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨re ha,pos⟩,ht⟩)
end

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0))
include led in
theorem escape68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  {o d β:ℕ} {tax:K→ℕ} (plan:Plan68 u x lite V o d β tax) (us:U⊆V)
  (passed:∀y∈U,Dual68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) o (Pole48.Count68.charged53 lite d) ix β)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>5580*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 obtain ⟨bl,flat,price,plan⟩:=plan
 have a:=price y (us hy)
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have pass:=passed y hy
 have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤8210*d:=by
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
  ·simp
  ·exact ⟨le_rfl,le_rfl,a⟩
 have bd:5580*mass g Az y+tax y≤5580*(x.d u.z u.hz.mem).D.n0+8210*d:=by omega
 have safe:=led.active _ _ lm (no y hy)
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix β:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) β flat
 by_cases old:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) o (Pole48.Count68.charged53 lite d) ix β
 case pos=>
  obtain ⟨C,cB,pass',tl⟩:=safe.reduce old (by have:=ck.1;omega) ck.2.1
  refine payment68 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d C
   tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass' (by omega) tl
   (fun z hz=>cB.trans (min z hz)) ?_
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
  ·exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨rfl,ge,by have:=led.small;omega,route68 u x lite hq (by omega)
   (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
 have tl:=safe.refused old (by have:=ck.1;omega) ck.2.1
 have pass:=(Or.resolve_left pass old).2
 refine paymentExc68 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d (5580*mass g Az y+tax y)
  tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass (by omega) tl
  (fun z hz=>min z hz) ?_
 rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
 ·exact .inl ⟨rfl,rfl,rfl⟩
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route68 u x lite hq (by omega)
  (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
include led in
theorem payHot71 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion68.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  (ge:36≤(p.r u.z).natDegree)
  (flat:p.r₀.derivative=0∧p.r₁.derivative=0)
  (cl:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  {T:Finset K} (pk:ResiduePacket71 u T)
  (passed:∀y∈U,Pulse68 (x.d u.z u.hz.mem).D v.t
    (5580*mass g Az y+(if y∈T then gain71 u lite y else gain68 u lite y)) 4
    (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0)
  (no:∀y∈U,¬BillPay70 507 u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (4282000000000000000*q):=by
 let tax:K→ℕ:=fun y=>if y∈T then gain71 u lite y else gain68 u lite y
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>5580*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 have a:tax y≤10410*(p.r u.z).natDegree:=by
  unfold tax gain71 gain68
  split<;>cases lite<;>norm_num[Pole48.Count68.factor53]<;>omega
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have safe:=led.active _ _ lm (no y hy)
 have pass:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) 4 (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0:=passed y hy
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass le_rfl le_rfl
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix 0:=by
  rw[idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) 0 (fun _=>flat)
 refine paymentHot71 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) (by omega) gap52 p0 ed dd 4 _ C
  tax (by decide) (fun _=>tight flat.1 flat.2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route71 u x lite hq (by omega)
  flat.1 flat.2 ok cl pk⟩

end
section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0))
include led in
theorem slice68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 by_cases large:110000000000≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
   small_payment47 (by rcases hq with rfl|rfl<;>omega),by simp⟩
 obtain ⟨V,sv,av,o,d,β,tax,plan⟩:=prepare68 u x lite hq wh ok
 have td:v.t.natDegree≤5320:=by have:=led.small;omega
 obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
  (fun y hy=>(ok _ (sv hy)).st) td (by omega)
 let H:=ys.filter (BillPay70 507 u x U₀ ix)
 let E:=ys\H
 have es:E⊆ys:=Finset.sdiff_subset
 have hs:H⊆ys:=Finset.filter_subset _ _
 have sub:ys⊆U:=sy.trans sv
 have finish:∀R⊆E,E.card≤R.card+90000010000 →
   FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q) →
   ∃R⊆U,∃T⊆U\R,U.card≤ T.card+R.card+200000000000 ∧
    FamilyPayment u₀ u₁ q R P Az (4282000000000000000*q)∧∀y∈T,BillPay70 507 u x U₀ ix y:=by
  intro R re sz pay
  refine ⟨R,re.trans (es.trans sub),H,?_,?_,pay,fun y hy=>(Finset.mem_filter.mp hy).2⟩
  ·intro y hy
   exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp (re m)).2 hy⟩
  have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
  omega
 have eu:E⊆U:=es.trans sub
 have ev:E⊆V:=es.trans sy
 have no:∀y∈E,¬BillPay70 507 u x U₀ ix y:=by
  intro y h b
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)
 by_cases big:100000000000≤ E.card
 case neg=>exact finish E (Finset.Subset.refl _) (by omega) (small_payment47 (by rcases hq with rfl|rfl<;>omega))
 by_cases allPass:∀y∈E,Dual68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az y+tax y) o (Pole48.Count68.charged53 lite d) ix β
 ·obtain ⟨p0,ed,dd,tight⟩:=good E es (by omega)
  apply finish E (Finset.Subset.refl _) (by omega)
  exact escape68 u x led hq win wh (fun y h=>ceil y (eu h))
   (fun y h=>gap52 y (eu h)) (fun y h=>ok _ (eu h)) big p0 ed dd tight pa idx plan ev allPass no
 push Not at allPass
 obtain ⟨y,hy,ng⟩:=allPass
 have lm:∀a:K,mass g Az a≤(x.d u.z u.hz.mem).D.n0:=by
  intro a
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw[←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw[e]
  exact mass_low Az
 have alt:AlternativeHot71 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix (p.r u.z) U₀ lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0) (mass g Az y) (gap u y).natDegree:=by
  refine Or.resolve_left (led.offer _ _ (lm y) (ceil y (eu hy)) ?_) (no y hy)
  rcases plan.2.2.2 with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,rfl,_⟩
  ·rcases det with ⟨rfl,sm⟩|⟨rfl,fg⟩
   ·have ng:=fun p=>ng (Or.inl p)
    exact .inl ⟨by cases lite<;>simpa [Pole48.Count68.charged53] using ng,sm⟩
   ·have ng:=fun p=>ng (Or.inl p)
    exact .inr (.inl ⟨by cases lite<;>simpa [Pole48.Count68.charged53] using ng,fg y (ev hy)⟩)
  exact .inr (.inr ⟨ge,fun h=>ng (.inl h),.inl (fun h=>ng (.inr ⟨rfl,h⟩))⟩)
 obtain ⟨_,flat,_,plan'⟩:=plan
 rcases plan' with ⟨_,_,_,det⟩|⟨_,_,ge,_,rfl,cl⟩
 ·rcases det with ⟨_,sm⟩|⟨_,fg⟩
  ·exact (not_lt_of_ge sm alt.1.1).elim
  exact (ne_of_lt alt.2.1 (fg y (ev hy))).elim
 have fb:=flat rfl
 let need (a:K):=¬Pulse68 (x.d u.z u.hz.mem).D v.t
   (5580*mass g Az a+gain68 u lite a) 4 (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0
 let F₇₁:=E.filter need
 have fe:F₇₁⊆E:=Finset.filter_subset _ _
 have more:∀a∈F₇₁,(∀z∈F₇₁,(gap u z).natDegree≤(gap u a).natDegree →
    Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0 (gap u z).natDegree ((5*((x.d u.z u.hz.mem).D.n0-mass g Az a)+8*((gap u a).natDegree-(gap u z).natDegree))/8)) ∧
   (gap u a).natDegree<(p.r u.z).natDegree ∧
   Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az a+gain71 u lite a) 4
    (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0:=by
  intro a ha
  have ca:=(ok a (eu (fe ha))).mem
  have bound:(gap u a).natDegree≤(p.r u.z).natDegree:=by
   rw[u.same a ca]
   exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ ca).rn
  have pair73:=alt.2.2.2 _ _ (lm a) bound (no a (fe ha)) (Finset.mem_filter.mp ha).2
  have ex:=(pair73 _ _ le_rfl (Finset.mem_filter.mp ha).2).2
  refine ⟨fun z hz hza=>(pair73 _ _ hza (Finset.mem_filter.mp hz).2).1,?_⟩
  by_cases old:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az a+gain68 u lite a) 1
   (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0
  ·have diff:=ex old
   refine ⟨by omega,?_⟩
   clear * - old diff
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at old ⊢
   unfold gain71
   unfold gain68 at old
   cases lite<;>simp only[Pole48.Count68.factor53, Pole48.Count68.charged53, if_true, Bool.false_eq_true, if_false] at old ⊢<;>split_ifs at old ⊢<;>omega
  by_cases offered:Pulse68 (x.d u.z u.hz.mem).D v.t (5580*mass g Az a+gain71 u lite a) 4
   (Pole48.Count68.charged53 lite (p.r u.z).natDegree) ix 0
  ·refine ⟨?_,offered⟩
   by_contra notlt
   have eq:(gap u a).natDegree=(p.r u.z).natDegree:=by omega
   clear * - old offered eq
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at old offered
   unfold gain71 at offered
   unfold gain68 at old
   rw[eq] at old offered
   cases lite<;>simp only[Pole48.Count68.factor53, if_true, Bool.false_eq_true, if_false] at old offered<;>split_ifs at old offered<;>omega
  have extra:=(led.offer _ _ (lm a) (ceil a (eu (fe ha))) (.inr (.inr ⟨alt.1.1.le,old,.inr ⟨alt.1.2,offered⟩⟩))).resolve_left (no a (fe ha))
  exact ⟨extra.2.1,extra.2.2.1⟩
 have packet:∃T⊆F₇₁,F₇₁.card≤T.card+90000010000∧ResiduePacket71 u T:=by
  by_cases size:90000010000<F₇₁.card
  ·obtain ⟨z,hz,mn⟩:=Finset.exists_min_image F₇₁ (fun a=>(gap u a).natDegree) (Finset.card_pos.mp (by omega))
   have inj:=tagInj71 u hq (W:=F₇₁) (fun a ha=>(ok _ (eu (fe ha))).mem) (fun a ha=>(more a ha).2.1)
   have dv:(p.r₀*p.r₁).derivative=0:=by rw[derivative_mul,fb.1,fb.2,zero_mul,mul_zero,add_zero]
   let bonus73 (a:K):=(5*((x.d u.z u.hz.mem).D.n0-mass g Az a)+8*((gap u a).natDegree-(gap u z).natDegree))/8
   obtain ⟨a,ha,amin⟩:=Finset.exists_min_image F₇₁ bonus73 (Finset.card_pos.mp (by omega))
   have valid73 (b:K) (hb:b∈F₇₁):
     8*((gap u z).natDegree+bonus73 a)+5*mass g Az b≤8*(gap u b).natDegree+5*(x.d u.z u.hz.mem).D.n0:=by
    have best:=amin _ hb
    have low:=mn _ hb
    have hi:=lm b
    clear * - best low hi
    unfold bonus73 at best ⊢
    omega
   obtain ⟨T,tf,st,pk⟩:=(more a ha).1 z hz (mn a ha) dv F₇₁ (fe.trans (eu.trans incl))
    (by rw[Finset.card_image_of_injOn inj];exact size) mn valid73
   exact ⟨T,tf,by omega,pk⟩
  exact ⟨∅,Finset.empty_subset _,by simp;omega,0,0,by simp,by simp,by simp⟩
 obtain ⟨T,tf,st,pk⟩:=packet
 let R:=E\(F₇₁\T)
 have re:R⊆E:=Finset.sdiff_subset
 refine finish R re ?_ ?_
 ·have c:=Finset.card_sdiff_add_card_eq_card tf
  have c':R.card+(F₇₁\T).card=E.card:=Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans fe)
  omega
 by_cases sz:100000000000≤R.card
 case neg=>exact small_payment47 (by rcases hq with rfl|rfl<;>omega)
 obtain ⟨p0,ed,dd,tight⟩:=good R (re.trans es) (by omega)
 refine payHot71 u x led hq win wh (fun a ha=>ceil a (eu (re ha))) (fun a ha=>gap52 a (eu (re ha)))
  (fun a ha=>ok _ (eu (re ha))) sz p0 ed dd tight pa idx alt.1.1.le fb (fun a ha=>cl a (ev (re ha))) pk ?_ (fun a ha=>no a (re ha))
 intro a ha
 split
 ·next ht=>exact (more a (tf ht)).2.2
 next ht=>
  by_contra pos
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨re ha,pos⟩,ht⟩)
end

section
set_option maxHeartbeats 2000000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {W₇₁:Finset K} {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:JoinedLedger68 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite (Pool71 u W₇₁ (mass g Az) (x.d u.z u.hz.mem).D.n0))
include led in
theorem sliceBoth68 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5607050)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z) (incl:U⊆W₇₁)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+200000000000 ∧
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q)∧∀y∈V,BillPay70 507 u x U₀ ix y:=by
 rcases led.branch with a|b;exact slice51 u x a hq win wh ceil gap52 ok pa idx incl;exact slice68 u x b hq win wh ceil gap52 ok pa idx incl
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitSplitShape68
end ProofsSplitShape68
