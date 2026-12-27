import ProximityPrize.SubmissionBinaryLower.EighthGuard72
import ProximityPrize.SubmissionBinaryLower.PriceCut72
import ProximityPrize.SubmissionBinaryLower.GridWitness72
import ProximityPrize.SubmissionBinaryLower.EvenPrice72
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.H16PassP367
import ProximityPrize.SubmissionBinaryLower.H16PassF367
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
import ProximityPrize.SubmissionBinaryLower.GapSignal63

set_option linter.all false

section UnitPriceJoin60
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (th:x 20≤32000 → 0≤672722418-x 1-2756*z-2416*(x 4+x 5)+4836*x 6+2142*x 20 →
  10000000*x 1+22402251*x 4+11199603*x 5-11194708*x 6-1056106*z+1321508*x 20<2818405633208)
 (eg:eighthGuard72 x z) (τ:ℚ) (τ0:0≤τ) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:StrongExtraGrid72 x z db (2*dt+du) back dt τ):
   PriceCut72 (x 1) (x 4) (x 5) (x 6) db dt du ix back τ:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact Price71.toCut72 (passF367 gate fit65 mv.base53 bound ri le band fee prices band.cap) τ0
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact Price71.toCut72 (Price60.to71 (passP367 gate fit65 mv.base53 bound ri le band fee prices band.cap)) τ0
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w,fw⟩⟩|⟨ri,le,h16|⟨P,lev,_,w,extra⟩⟩
 ·exact Price71.toCut72 (Price60.to71 (priceEarly65 gate fit65 mv bound early)) τ0
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact Price71.toCut72 (activeG32y60 gate fit65 src fan72 ((gg rfl).1) low crs3 mv bound ri le ((gg rfl).2.2.old)) τ0
   ·exact Price71.toCut72 (activeG64y60 gate fit65 src fan72 ((gg rfl).1) low crs3 mv bound ri le ((gg rfl).2.2)) τ0
   ·exact Price71.toCut72 (activeG128y60 gate fit65 src fan72 ((gg rfl).1) low crs3 mv bound ri le ((gg rfl).2.2.old)) τ0
   exact Price71.toCut72 (activeG256y60 hp lev gate fit65 src fan72 low crs3 mv bound ri le ((gg rfl).2.2.old)) τ0
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact Price71.toCut72 (activeF32y60 gate fit65 low crs3 mv bound ri le w) τ0
   ·exact Price71.toCut72 (activeF64y60 gate fit65 low crs3 mv bound ri le w) τ0
   exact Price71.toCut72 (activeF128y60 hp lev gate fit65 src fan72 low crs3 mv bound ri le (fw rfl)) τ0
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact Price71.toCut72 (activeP32y60 gate fit65 src low crs3 mv bound ri le w) τ0
   exact Price71.toCut72 (activeP64y60 hp lev gate fit65 src low crs3 mv bound ri le w) τ0
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact Price71.toCut72 (activeA32y60 gate fit65 src low crs3 mv bound ri le w) τ0
   exact Price71.toCut72 (activeA64y60 hp lev gate fit65 src low crs3 mv bound ri le w) τ0
  | even => exact (ne rfl).elim
 ·exact Price71.toCut72 (activeE16y72 gate fit65 mv bound ri le h16) τ0
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact Price71.toCut72 (activeE32y60 gate fit65 src low crs3 mv bound ri le w) τ0
 exact activeE64y60 hp lev gate fit65 src fan72 th eg τ τ0 low crs3 mv bound ri le w extra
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
   (∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1921)) →
   (∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1)) →
   C.card≤D.n0→∀B:ℕ,Coupon54 l C.card B→U.card≤B
theorem collision_layer48 (price:LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (ch:Chosen u g B) (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<79201)
  (td:v.t.natDegree=0) (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree)
  (m:ℕ) (lo:2≤m) (B₀:ℕ) (pay:∀l:ℕ,m*l≤(u.drop50 g).card→Coupon54 l (u.drop50 g).card B₀):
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
 have fits:∀y∈W,1477140≤((fitsProjective47 d (Q y) 1 1)\u.drop50 g).card+loss:=by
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
  (fun y hy=>by rw[←Nat.add_assoc];exact Nat.add_le_add_right (fits y hy) 1921) sig63 smC B₀ (pay loss cm)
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
  U.card≤N*92088+5:=by
 by_cases sz:6≤U.card
 case neg=>omega
 have bound (j:RatK) (_:j∈U.image u.tag47):
    (U.filter fun y=>u.tag47 y=j).card≤92088:=by
  change (group u.tag47 U j).card≤92088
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
 exact c.trans ((Nat.mul_le_mul_right 92088 pool).trans (Nat.le_add_right _ _))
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
  (first:N 1≤170200000000000000)
  (cover:∀n:ℕ,35≤n→c≤n→size≤2*N 1+5*N 3+28*N 8+(n-35)*N 36)
  (bill:∀m:ℕ,2≤m→∀z:ℕ,(∀l:ℕ,m*l≤c→Coupon54 l c z)→N m≤z):
  size≤1330000000000000000:=by
 have p3:=bill 3 (by decide) 12000000000000000 (fun l h=>⟨_,ticket54_neg,by unfold Credit54;omega⟩)
 by_cases c0:c≤115
 ·have p8:=bill 8 (by decide) 8000000000000000 (fun l h=>⟨_,ticket54_0,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 8000000000000000 (fun l h=>⟨_,ticket54_0,by unfold Credit54;omega⟩)
  have z:=cover 115 (by decide) c0
  clear * - z first p3 p8 p36;omega
 by_cases c1:c≤177
 ·have p8:=bill 8 (by decide) 6300000000000000 (fun l h=>⟨_,ticket54_16329,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 5250000000000000 (fun l h=>⟨_,ticket54_25464,by unfold Credit54;omega⟩)
  have z:=cover 177 (by decide) c1
  clear * - z first p3 p8 p36;omega
 by_cases c2:c≤235
 ·have p8:=bill 8 (by decide) 5250000000000000 (fun l h=>⟨_,ticket54_25057,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 3800000000000000 (fun l h=>⟨_,ticket54_39075,by unfold Credit54;omega⟩)
  have z:=cover 235 (by decide) c2
  clear * - z first p3 p8 p36;omega
 by_cases c3:c≤329
 ·have p8:=bill 8 (by decide) 4400000000000000 (fun l h=>⟨_,ticket54_33222,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 2730000000000000 (fun l h=>⟨_,ticket54_51807,by unfold Credit54;omega⟩)
  have z:=cover 329 (by decide) c3
  clear * - z first p3 p8 p36;omega
 by_cases c4:c≤475
 ·have p8:=bill 8 (by decide) 3400000000000000 (fun l h=>⟨_,ticket54_46455,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 1880000000000000 (fun l h=>⟨_,ticket54_72443,by unfold Credit54;omega⟩)
  have z:=cover 475 (by decide) c4
  clear * - z first p3 p8 p36;omega
 by_cases c5:c≤850
 ·have p8:=bill 8 (by decide) 2400000000000000 (fun l h=>⟨_,ticket54_67008,by unfold Credit54;omega⟩)
  have p36:=bill 36 (by decide) 900000000000000 (fun l h=>⟨_,ticket54_104493,by unfold Credit54;omega⟩)
  have z:=cover 850 (by decide) c5
  clear * - z first p3 p8 p36;omega
 omega
theorem collisionAffine48 (price:Equiv.LayerPrice48) (x:Pin f w g P Az) (hq:q=1∨q=2)
  (u:v.Equiv w) (ch:Chosen u g B) (U:Finset K) (all:∀y∈U,u.Admit B g y)
  (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (gap63:∀y∈U,B6401FactorBound.G_val g.WF g.k (Az y)<79201)
  (first:∀W⊆U,Set.InjOn u.tag47 W→W.card≤170200000000000000):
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
 have ss:(Layer47.hits tag U 1).card≤170200000000000000:=by rw[←cr];exact first R sr ir
 by_cases small:C≤850
 ·have widths (n:ℕ) (hn:35≤n) (cn:C≤n) :=
   Layer47.charge54 tag U n hn (fun j h=>(u.widthBad51 x hq bad ch all sz td j h).trans cn)
  have paid:=counts54 (fun m=>(Layer47.hits tag U m).card) C U.card small ss widths bill
  exact ⟨∅,Finset.empty_subset _,by simpa using paid,by simp⟩
 -- Above 850 the eight-fold layer can use the last small-case ticket.
 have p8:(Layer47.hits tag U 8).card≤2400000000000000:=
  bill 8 (by decide) _ (fun l h=>⟨_,ticket54_67008,by
    unfold Credit54
    change 8*l≤C at h
    change 4*l≤C+300∧2*l≤C∧_∧_
    unfold C at *
    omega⟩)
 have p36:(Layer47.hits tag U 36).card≤90000010000:=
  bill 36 (by decide) _ (fun l h=>⟨_,ticket54_186596,by unfold Credit54;change 36*l≤C at h;change 4*l≤C+300∧2*l≤C∧_∧_;unfold C at *;omega⟩)
 obtain ⟨sub,im,_⟩:=Layer47.keep_spec tag U 36
 have cnt:=Layer47.peel48 tag U 8 36 (by decide) (by decide)
 refine ⟨_,sub,?_,(Finset.card_le_card im).trans p36⟩
 clear * - p8 ss cnt
 omega
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFourthCollision48
