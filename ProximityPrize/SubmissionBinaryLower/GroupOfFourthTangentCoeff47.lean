import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
set_option linter.all false

set_option Elab.async false
section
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
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
section
theorem collision_det47 {y a:K} (hy:y∈u.V) (ha:a∈u.V)
  (e:u.tag47 y=u.tag47 a):u.det47 y a=0:=by
 apply (mul_eq_zero.mp (show u.denom u.z*u.det47 y a=0 by
  rw[←u.detspec,(u.tags hy ha).mp e,CharTwo.add_self_eq_zero])).resolve_left u.dn0
theorem collision_char47 (hq:q=1∨q=2) {y a:K} (ne:y≠a):IsUnit (C (y^q)+C (a^q)):=by
 have one:=zc47_unit hq ne
 have e:(C (y^q)+C (a^q))^2=zc47 q y-zc47 q a:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2];rfl
 rw[←e,sq] at one
 exact isUnit_of_mul_isUnit_left one
theorem collision_cap47 (hq:q=1∨q=2) {y a:K} (hy:y∈u.V) (ha:a∈u.V)
  (e:u.tag47 y=u.tag47 a) (ne:y≠a):
  v.t.natDegree=0∧v.V.natDegree≤1048575+(p.r u.z).natDegree:=by
 have d:=u.collision_det47 hy ha e
 have h:(C (y^q)+C (a^q))*v.V=w.P y*u.denom a+w.P a*u.denom y:=
  (eq_neg_of_add_eq_zero_right d).trans (CharTwo.neg_eq _)
 have iu:=collision_char47 hq ne
 have dv:v.t∣v.V:=by
  obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp iu
  have ht:v.t∣(C (y^q)+C (a^q))*v.V:=by
   rw[h]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have t:=dvd_mul_of_dvd_left ht b
  rwa [mul_right_comm,hb,one_mul] at t
 have td:=(unit47 v.tn).mp (v.cop.isUnit_of_dvd' dvd_rfl dv)
 refine ⟨td,?_⟩
 have k:=u.height47 hy
 have l:=u.height47 ha
 have b:v.V.natDegree≤((C (y^q)+C (a^q))*v.V).natDegree:=by
  by_cases n:v.V=0
  ·simp[n]
  rw[natDegree_mul iu.ne_zero n]
  omega
 rw[h] at b
 apply b.trans
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good y hy).mem) (by omega))
 ·exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good a ha).mem) (by omega))
end
section
def shift47 (a y:K):=u.denom a*w.P y+v.u a y
theorem shift_cross47 (a y b:K):
  u.shift47 a y*u.denom b+u.shift47 a b*u.denom y=u.denom a*u.det47 y b:=by
 let c:=fun r:K=>C (r^q)
 change ((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
   ((p.r₀+c a*p.r₁)*v.t*w.P b+(c a+c b)*v.V)*((p.r₀+c y*p.r₁)*v.t)=
   (p.r₀+c a*p.r₁)*v.t*(w.P y*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c y*p.r₁)*v.t)+(c y+c b)*v.V)
 linear_combination (p.r₀*c a+p.r₁*c y*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem shift_compose47 (a y:K):
  p.r a*v.t*u.numer y+v.u u.z a*u.denom y=u.denom u.z*u.shift47 a y:=by
 let c:=fun r:K=>C (r^q)
 change (p.r₀+c a*p.r₁)*v.t*((p.r₀+c u.z*p.r₁)*v.t*w.P y+(c u.z+c y)*v.V)+
   (c u.z+c a)*v.V*((p.r₀+c y*p.r₁)*v.t)=
   (p.r₀+c u.z*p.r₁)*v.t*((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)
 linear_combination (p.r₀*c u.z+p.r₁*c a*c y)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem shift_exists47 (hq:q=1∨q=2) {y b:K} (hy:y∈u.V) (hb:b∈u.V)
  (e:u.tag47 y=u.tag47 b) (ne:y≠b) (a:K):
  ∃A:K[X],u.shift47 a y=u.denom y*A:=by
 obtain ⟨td,_⟩:=u.collision_cap47 hq hy hb e ne
 have t:∀r:K[X],IsCoprime v.t r:=by
  obtain ⟨l,h⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
  exact fun r=>⟨l,0,by rw[zero_mul,add_zero,mul_comm,h]⟩
 have cop:IsCoprime (u.denom y) (u.denom b):=
  ((p.pair_r hq ne).mul_left (t _)).mul_right (t _).symm
 have z:=u.shift_cross47 a y b
 rw[u.collision_det47 hy hb e,mul_zero] at z
 apply cop.dvd_of_dvd_mul_right
 rw[(eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)]
 exact dvd_mul_left _ _
end
end Equiv
namespace Layer47
variable {T:Type*} [DecidableEq T] (tag:K→ T) (U:Finset K)
def group (a:T):=U.filter (fun y=>tag y=a)
def hits (m:ℕ):=(U.image tag).filter (fun a=>m≤(group tag U a).card)
def keep (m:ℕ):=(hits tag U m).biUnion (group tag U)
theorem select (m:ℕ) (tilt:K→ℕ):
  ∃W⊆U,Set.InjOn tag W∧W.card=(hits tag U m).card ∧
   ∀y∈W,m≤(group tag U (tag y)).card∧∀b∈group tag U (tag y),tilt y≤ tilt b:=by
 let L:=hits tag U m
 have pick (a:T) (h:a∈L):
   ∃y∈group tag U a,∀b∈group tag U a,tilt y≤ tilt b:=by
  obtain ⟨y,hy,e⟩:=Finset.mem_image.mp (Finset.mem_filter.mp h).1
  exact Finset.exists_min_image _ _ ⟨y,Finset.mem_filter.mpr ⟨hy,e⟩⟩
 choose! rep hrep minrep using pick
 have eq (a:T) (h:a∈L):tag (rep a)=a:=(Finset.mem_filter.mp (hrep a h)).2
 refine ⟨L.image rep,?_,?_,?_,?_⟩
 ·intro y h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  exact (Finset.mem_filter.mp (hrep a ha)).1
 ·intro y hy z hz e
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
  rw[eq a ha,eq b hb] at e
  exact congrArg rep e
 ·apply Finset.card_image_of_injOn
  intro a ha b hb e
  rw[←eq a ha,e,eq b hb]
 ·intro y h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  rw[eq a ha]
  exact ⟨(Finset.mem_filter.mp ha).2,minrep a ha⟩
theorem keep_spec (m:ℕ):
  keep tag U m⊆U∧(keep tag U m).image tag ⊆ hits tag U m ∧
  (keep tag U m).card=∑a∈hits tag U m,(group tag U a).card:=by
 refine ⟨?_,?_,Finset.card_biUnion ?_⟩
 ·intro y h
  obtain ⟨a,_,hh⟩:=Finset.mem_biUnion.mp h
  exact (Finset.mem_filter.mp hh).1
 ·intro a h
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨b,hb,m⟩:=Finset.mem_biUnion.mp hy
  rw[(Finset.mem_filter.mp m).2]
  exact hb
 ·intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro y h1 h2
  exact ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
theorem sizes:
  ∑a∈U.image tag,(group tag U a).card=U.card:=by
 simpa [group] using Finset.sum_fiberwise_of_maps_to
  (s:=U) (t:=U.image tag) (g:=tag) (fun y hy=>Finset.mem_image_of_mem tag hy) (fun _=>1:K→ℕ)
end Layer47
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
section
theorem shift_graph47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
  {A:K[X]} (move:u.shift47 a y=u.denom y*A):
  let d:=(x.d a (u.good a ha).mem).D
  d.f0.eval A=d.f1.eval A*A.derivative∧d.f1.eval A≠0:=by
 dsimp only
 constructor
 ·have E:=u.pull a ha (u.numer y) (u.denom y)
  rw[u.imagecon x hy,mul_zero,u.shift_compose47 a y,move,←mul_assoc,
   show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
   p.con_mul] at E
  have d:=(mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
   (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left
   (pow_ne_zero 6 (mul_ne_zero u.dn0 (u.dn hy)))
  rw[x.cform p a (u.good a ha).mem,cOne] at d
  rw[mul_comm _ A.derivative]
  exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
 ·have nn:=w.fn y (u.good y hy).mem
  change Anchor47.graph w y≠0 at nn
  rw[formGraph p w (u.good y hy).mem] at nn
  have n:=(mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (u.good a ha).rn) (pow_ne_zero 4 v.tn))
   (right_ne_zero_of_mul nn))
  have e:v.u y a=v.u a y:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
  rw[←v.form_pull y a _ _,e,mul_one,
   show p.r a*v.t*w.P y+v.u a y=u.denom y*A from move,
   show p.r y*v.t*1=u.denom y*1 from rfl,form_scale] at n
  rw[←hOne,←x.hform p a (u.good a ha).mem]
  exact mul_ne_zero (j.hn a (u.good a ha).mem) (right_ne_zero_of_mul n)
theorem shift_degree47 {a y:K} (ha:a∈u.V) (hy:y∈u.V)
  (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree) {A:K[X]} (move:u.shift47 a y=u.denom y*A):
  A.natDegree≤1048575:=by
 by_cases n:A=0
 ·simp[n]
 have bd:(u.shift47 a y).natDegree≤1048575+(u.denom y).natDegree:=by
  unfold shift47
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·have h:=w.pd _ (u.good y hy).mem
   apply natDegree_mul_le.trans
   rw[u.height47 ha,u.height47 hy]
   omega
  ·change ((C (a^q)+C (y^q))*v.V).natDegree≤_
   rw[←map_add]
   apply natDegree_mul_le.trans
   rw[natDegree_C,u.height47 hy]
   omega
 rw[move,natDegree_mul (u.dn hy) n] at bd
 omega
end
section
def deviation47 (_u:v.Equiv w) (_g:Model u₀ u₁ q) (i:I):=
 let c:=BinaryIRSProfile.domain i
 (p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c
def bad47 (_x:Pin f w g P Az) (y:K):Finset I:=
 (Az y).filter (fun i=>u.deviation47 g i≠0)
theorem deviation_formula47 (g:Model u₀ u₁ q) (a y:K) (i:I):
  let c:=BinaryIRSProfile.domain i
  (u.denom a).eval c*(u₀ i+y^q*u₁ i)+(v.u a y).eval c+
   (u.denom y).eval c*(u₀ i+a^q*u₁ i)=(a^q+y^q)*u.deviation47 g i:=by
 let c:=BinaryIRSProfile.domain i
 change ((p.r₀+C (a^q)*p.r₁)*v.t).eval c*(u₀ i+y^q*u₁ i)+((C (a^q)+C (y^q))*v.V).eval c+
  ((p.r₀+C (y^q)*p.r₁)*v.t).eval c*(u₀ i+a^q*u₁ i)=_
 simp only[eval_add,eval_mul,eval_C,deviation47]
 change _=(a^q+y^q)*((p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c)
 linear_combination (p.r₀.eval c*u₀ i+p.r₁.eval c*a^q*y^q*u₁ i)*v.t.eval c*CharTwo.two_eq_zero (R:=K)
theorem power_ne47 (hq:q=1∨q=2) {y a:K} (ne:y≠a):y^q+a^q≠0:=by
 intro e
 have n:=(collision_char47 hq ne).ne_zero
 rw[←map_add,e,map_zero] at n
 exact n rfl
theorem denom_eval47 (td:v.t.natDegree=0) {y:K} (sn:IsCoprime (p.r y) Ndom)
  (i:I):(u.denom y).eval (BinaryIRSProfile.domain i)≠0:=by
 rw[denom,eval_mul]
 apply mul_ne_zero
 ·intro e
  obtain ⟨a,b,c⟩:=sn
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
  simp only[eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t
 ·obtain ⟨a,b⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
  intro e
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) b
  simp only[eval_mul,e,zero_mul,eval_one,zero_ne_one] at t
theorem deviation_vanish47 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
  (i:I) (hk:1≤ g.k i):u.deviation47 g i=0:=by
 let a:=u.z+1
 have ne:a≠u.z:=by simp[a]
 have z:=u.rigid x hq (U:=U) (fun y hy=>(all y hy).mem) sz i hk
  (fun y hy=>u.denom_eval47 td (all y hy).sn i) (u.denom_eval47 td ch.rn i) a
 have e:=u.deviation_formula47 g a u.z i
 have sw:v.u a u.z=v.u u.z a:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
 dsimp only at e
 rw[sw,z,mul_comm (u₀ i+a^q*u₁ i),CharTwo.add_self_eq_zero] at e
 exact (mul_eq_zero.mp e.symm).resolve_left (power_ne47 hq ne)
end
section
theorem msg_receiver47 (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I) (h:i∈Az y):
  (w.P y).eval (BinaryIRSProfile.domain i)=u₀ i+y^q*u₁ i:=by
 let d:=x.d y (u.good y hy).mem
 rw[x.msg y (u.good y hy).mem,d.D.hagree i (by rwa [d.fitSet]),d.received]
theorem bad_disjoint47 (x:Pin f w g P Az) (hq:q=1∨q=2)
  {a y:K} (ha:a∈u.V) (hy:y∈u.V) (e:u.tag47 a=u.tag47 y) (ne:a≠y):
  Disjoint (u.bad47 x a) (u.bad47 x y):=by
 rw[Finset.disjoint_left]
 intro i hi hj
 obtain ⟨ia,n⟩:=Finset.mem_filter.mp hi
 obtain ⟨iy,_⟩:=Finset.mem_filter.mp hj
 have E:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.collision_det47 ha hy e)
 simp only[det47,eval_add,eval_zero,eval_mul,u.msg_receiver47 x ha i ia,u.msg_receiver47 x hy i iy] at E
 have eq:=u.deviation_formula47 g a y i
 dsimp only at eq
 have z:(a^q+y^q)*u.deviation47 g i=0:=by linear_combination E-eq
 exact n ((mul_eq_zero.mp z).resolve_left (power_ne47 hq ne))
noncomputable def drop50 (g:Model u₀ u₁ q):=Finset.univ.filter fun i=>u.deviation47 g i≠0
theorem shifted_fits47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
  (sn:IsCoprime (p.r y) Ndom) (td:v.t.natDegree=0)
  {A:K[X]} (move:u.shift47 a y=u.denom y*A):
  1477540≤((fitsProjective47 (x.d a (u.good a ha).mem).D A 1 1)\u.drop50 g).card+(u.bad47 x y).card:=by
 let d:=x.d y (u.good y hy).mem
 have n:1477540≤(Az y).card:=by rw[←d.fitSet];have:=d.D.hAz_card;unfold B6407HybridP64.A at this;omega
 have sub:Az y ⊆ fitsProjective47 (x.d a (u.good a ha).mem).D A 1 1 \u.drop50 g ∪u.bad47 x y:=by
  intro i hi
  by_cases t:u.deviation47 g i=0
  ·refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩,by simp[drop50,t]⟩)
   rw[eval_one,mul_one,(x.d a (u.good a ha).mem).received]
   apply mul_left_cancel₀ (u.denom_eval47 td sn i)
   have eq:=u.deviation_formula47 g a y i
   dsimp only at eq
   rw[t,mul_zero] at eq
   rw[←eval_mul,←move,shift47,eval_add,eval_mul,u.msg_receiver47 x hy i hi]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
 exact n.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
end
section
open Layer47
private theorem count_mass {D:Type*} [DecidableEq D] (T:Finset K) (A:K→ Finset D) (G:Finset D)
  (pd:(T:Set K).PairwiseDisjoint A)
  (hb:∀y∈T,A y⊆G) (v m:ℕ) (hm:m≤ T.card)
  (mn:∀y∈T,v≤(A y).card):m*v≤ G.card:=by
 have sub:T.biUnion A⊆G:=by
  intro i hi
  obtain ⟨b,hb',h⟩:=Finset.mem_biUnion.mp hi
  exact hb b hb' h
 calc
  m*v≤ T.card*v:=Nat.mul_le_mul_right _ hm
  _ = ∑_b∈T,v:=(Finset.sum_const_nat (fun _ _=>rfl)).symm
  _ ≤ ∑b∈T,(A b).card:=Finset.sum_le_sum mn
  _=(T.biUnion A).card:=(Finset.card_biUnion pd).symm
  _≤ G.card:=Finset.card_le_card sub
theorem bad_pair47 (x:Pin f w g P Az) (hq:q=1∨q=2) (all:∀y∈U,u.Admit B g y) (y:K):
  ((group u.tag47 U (u.tag47 y)):Set K).PairwiseDisjoint (u.bad47 x):=by
 intro b hb c hc ne
 change b∈U.filter (fun z=>u.tag47 z=u.tag47 y) at hb
 change c∈U.filter (fun z=>u.tag47 z=u.tag47 y) at hc
 obtain ⟨mb,eb⟩:=Finset.mem_filter.mp hb
 obtain ⟨mc,ec⟩:=Finset.mem_filter.mp hc
 exact u.bad_disjoint47 x hq (all b mb).mem (all c mc).mem (eb.trans ec.symm) ne
theorem bad_mass47 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
  {a y:K} (ha:a∈u.V) (m:ℕ)
  (hit:m≤(group u.tag47 U (u.tag47 y)).card)
  (minimal:∀b∈group u.tag47 U (u.tag47 y),(u.bad47 x y).card≤(u.bad47 x b).card):
  m*(u.bad47 x y).card≤(u.drop50 g).card∧(u.drop50 g).card≤(x.d a (u.good a ha).mem).D.n0 ∧
   (∀i∈u.drop50 g,(x.d a (u.good a ha).mem).D.k i=0):=by
 let T:=group u.tag47 U (u.tag47 y)
 have pd:=u.bad_pair47 x hq all y
 let G:=Finset.univ.filter fun i:I=>g.k i=0
 have hb:∀y∈T,u.bad47 x y⊆u.drop50 g:=by
  intro b hb i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
 have g0:u.drop50 g ⊆ G:=by
  intro i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun n=>
   (Finset.mem_filter.mp h).2 (u.deviation_vanish47 x hq ch all sz td i (Nat.one_le_iff_ne_zero.mpr n))⟩
 have e:(x.d a (u.good a ha).mem).D.n0=G.card:=by unfold n0;rw[(x.d a (u.good a ha).mem).orders]
 refine ⟨count_mass T (u.bad47 x) (u.drop50 g) pd hb (u.bad47 x y).card m hit minimal,
  (Finset.card_le_card g0).trans e.symm.le,?_⟩
 intro i hi
 rw[(x.d a (u.good a ha).mem).orders]
 exact (Finset.mem_filter.mp (g0 hi)).2
end
section
theorem shift_injective47 (a:K) (ha:a∈u.V) (Q:K→ K[X])
  (all:∀y∈U,y∈u.V) (inj:Set.InjOn u.tag47 U)
  (move:∀y∈U,u.shift47 a y=u.denom y*Q y):Set.InjOn Q U:=by
 intro y hy b hb e
 apply inj hy hb
 by_contra n
 have E:=u.shift_cross47 a y b
 rw[move y hy,move b hb,e,mul_right_comm (u.denom y),
  mul_right_comm (u.denom b) (Q b),mul_comm (u.denom b) (u.denom y),CharTwo.add_self_eq_zero] at E
 exact mul_ne_zero (u.dn ha) (u.detne (all y hy) (all b hb) n) E.symm
end
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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
namespace Equiv
section
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
theorem shift_contact47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V) :
  p.con w a (u.shift47 a y) (u.denom y)=0:=by
 have E:=u.pull a ha (u.numer y) (u.denom y)
 rw[u.imagecon x hy,mul_zero,u.shift_compose47 a y] at E
 exact (mul_eq_zero.mp ((mul_eq_zero.mp (show
  j.h u.z^2*(u.denom u.z^6*p.con w a (u.shift47 a y) (u.denom y))=0 by
  rw[←p.con_mul]
  exact E)).resolve_left (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left (pow_ne_zero 6 u.dn0)
theorem joint_comp47 (a₀:K) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t) {a b:K} (ne:a≠b) :
  IsCoprime v.t (u.shift47 a₀ a*p.r b-u.shift47 a₀ b*p.r a):=by
 have ee:u.shift47 a₀ a*p.r b-u.shift47 a₀ b*p.r a=p.r a₀*u.det47 a b:=by
  apply mul_right_cancel₀ v.tn
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
  exact (u.shift_cross47 a₀ a b).trans (by unfold denom;ring)
 rw[ee]
 apply rt.symm.mul_right
 have h:IsUnit (C (a^q)+C (b^q)):=by
  have e:=(zc47_unit hq ne)
  unfold zc47 at e
  rw[sub_eq_add_neg,CharTwo.neg_eq,←add_pow_char _ _ 2,pow_two] at e
  exact isUnit_of_mul_isUnit_left e
 have c:IsCoprime v.t (C (a^q)+C (b^q)):=by
  obtain ⟨x,hx⟩:=isUnit_iff_exists_inv.mp h
  exact ⟨0,x,by rw[zero_mul,zero_add,mul_comm,hx]⟩
 have e:u.det47 a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a):=by
  unfold det47 denom
  change _+((C (a^q)+C (b^q))*v.V)=_
  ring
 rw[e]
 exact (c.mul_right v.cop).add_mul_left_right _
theorem joint_charge47 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t) :
  v.t^3∣w.M2 a₀∧v.t∣w.M1 a₀∧∃A B:K[X],f.a a₀=v.t^4*A∧f.H*f.b a₀=v.t^2*B ∧
   v.t∣v.t.derivative*A∧v.t∣v.t.derivative*B∧v.t∣v.t.derivative*f.c a₀:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 obtain ⟨A,pa⟩:v.t^4∣f.a a₀:=by rw[j.ea _ (u.good a₀ h₀).mem];exact dvd_mul_of_dvd_right v.at4 _
 obtain ⟨B,pb⟩:v.t^2∣f.H*f.b a₀:=by
  rw[p.br _ (u.good a₀ h₀).mem]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g_dvd v) _) _) _
 have l:7≤ u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^5) (m l*n i-m i*n l):=by
  exact (u.joint_comp47 a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.divis d.D v.t A B m n i
  ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb)
  ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.shift_contact47 x h₀ (e i).property))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^5∣v.t^4*R):v.t∣R :=
  (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [←pow_succ])
 refine ⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
 ·rw[x.m2 a₀ (u.good a₀ h₀).mem]
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw[←pow_add];exact sols 4)
 ·rw[x.m1 a₀ (u.good a₀ h₀).mem]
  exact one _ (sols 2)
 ·rw[x.c a₀ (u.good a₀ h₀).mem]
  exact one _ (sols 1)
end
section
variable {U:Finset K}
theorem joint_param47 (hq:q=1∨q=2) (win:ResidualWindow g) (a b:ℕ) (T:Finset K) :
  Span47.Param47 T 84 (fun z=>((g.F.coeff a).coeff b).map (evalRingHom z)):=by
 intro k
 refine ⟨((g.F.coeff a).coeff b).coeff k,?_,?_⟩
 ·by_cases zero:((g.F.coeff a).coeff b).coeff k=0
  ·simp[zero]
  have h:=(mixed_le_iff q (42*q) g.F).mp win.height a b k zero
  rcases hq with rfl|rfl<;>omega
 ·intro z hz
  rw[Polynomial.coeff_map]
  rfl
theorem joint_special47 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A) (j:Fin 3) :
  d.D.gj j=((g.F.coeff 1).coeff (2*j.val)).map (evalRingHom z) ∧
  Mi d.D j=((g.F.coeff 0).coeff (2*j.val)).map (evalRingHom z):=by
 constructor
 ·have eq:d.D.f1=(evalZContact g.F z).coeff 1:=by rw[←d.contact]; unfold KerD45Data.f1; rfl
  rw[←d.D.f1_coeff_even,eq]
  simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
 ·have eq:d.D.f0=(evalZContact g.F z).coeff 0:=by rw[←d.contact]; unfold KerD45Data.f0; rfl
  rw[Mi,←d.D.f0_coeff_even,eq]
  simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
end
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem interpolate47 {A:Type*} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (extra : Global K w W s q T →ₗ[K] (A→ K))
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧totalDegree (source q T u)≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u))∧extra u=0:=by
 classical
 let U:=TotalSlots w W s q T J→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(B6407TotalDegree.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:B6407TotalDegree.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (B6407TotalDegree.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×((ExceptionalRows B s JB T H exceptionalDepth→ K)×(A→ K))))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×((ExceptionalRows B s JB T H exceptionalDepth→ K)×(A→ K))))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)→ K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_multiples rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=B6407TotalDegree.extend w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 refine ⟨U',v,slope ▸ proper,total_source hw0 u,?_,?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T :=
   (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
  exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p => p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
theorem shear_sum (P:BiPoly K) (z:K) (i b:ℕ) :
  ((P.comp (X+C (C z*X))).coeff b).coeff i =
   ∑ j∈Finset.range (i+1),(j+b).choose b*(P.coeff (j+b)).coeff (i-j)*z^j:=by
 let D:=(hasseDeriv b P).natDegree
 rw[←taylor_apply,taylor_coeff,eval_eq_sum_range' (n:=D+(i+1)) (by unfold D;omega),
  Polynomial.finsetSum_coeff]
 have sub:Finset.range (i+1) ⊆ Finset.range (D+(i+1)) :=
  Finset.range_mono (by omega)
 refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
 ·intro j _ hj
  have le:¬ j ≤ i:=by rw[Finset.mem_range] at hj;omega
  rw[mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_right le]
 ·apply Finset.sum_congr rfl
  intro j hj
  have le:j ≤ i:=by rw[Finset.mem_range] at hj;omega
  rw[mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_left le,hasseDeriv_coeff,
   ← map_pow,← map_natCast (C:K→+*K[X]),mul_comm _ (C (z^j)),coeff_C_mul,coeff_C_mul]
  ring
def powerShear (A B:K[X]) (P:BiPoly (Polynomial K)) (i b:ℕ):K[X] :=
 ∑ j∈Finset.range (i+1),(j+b).choose b*(P.coeff (j+b)).coeff (i-j)*A^j*B^(i-j)
theorem powerShear_eval (A B:K[X]) (P:BiPoly (Polynomial K)) (i b:ℕ) (z:K)
  (hn:B.eval z≠0) (clr:powerShear A B P i b=0) :
  ((((P.map (mapRingHom (evalRingHom z))).comp
    (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff i)=0:=by
 apply mul_right_cancel₀ (pow_ne_zero i hn)
 rw[zero_mul,shear_sum,Finset.sum_mul,← eval_zero (x:=z),←clr]
 unfold powerShear
 rw[eval_finsetSum]
 apply Finset.sum_congr rfl
 intro j hj
 have le:j ≤ i:=by rw[Finset.mem_range] at hj;omega
 rw[coeff_map,coe_mapRingHom,coeff_map,coe_evalRingHom,div_pow,mul_assoc,
  show B.eval z^i=B.eval z^j*B.eval z^(i-j) from by rw[←pow_add,Nat.add_sub_of_le le],
  ←mul_assoc (A.eval z^j/B.eval z^j),div_mul_cancel₀ _ (pow_ne_zero _ hn)]
 simp only[eval_mul,eval_pow,eval_natCast]
 ring
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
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
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47
open Fibre47
theorem joint_force47 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
  (i:I) (hk:g.k i=1) {t:K[X]} (et:t.eval (BinaryIRSProfile.domain i)=0)
  (a:t^2∣d.D.gj 2) (b:t^2∣d.D.gj 1)
  (m2:t∣Mi d.D 2) (m1:t∣Mi d.D 1) (T:Finset K) (sz:6≤ T.card):i∈A:=by
 let c:=BinaryIRSProfile.domain i
 have vanish (F:K[X]) (h:t^2∣F):F.eval c=0∧F.derivative.eval c=0:=by
  obtain ⟨R,rfl⟩:=h
  rw[derivative_mul,derivative_square]
  simp[c,et]
 have mm (F:K[X]) (h:t∣F):F.eval c=0:=by
  obtain ⟨R,rfl⟩:=h
  rw[eval_mul,et,zero_mul]
 have hit:=receiver d.D i (by rw[d.orders,hk])
 have cz:(d.D.gj 0).eval c=0:=by
  have e:(liftH d.D (C (d.D.y i)) 1).eval c=0:=by rw[hOne,evalbi,eval_C];exact hit.2
  simpa [liftH,eval_mul,eval_add,eval_pow,(vanish _ a).1,(vanish _ b).1] using e
 have s (W:K[X]):(liftC d.D W 1).eval c=(Mi d.D 0).eval c+(d.D.gj 0).derivative.eval c*W.eval c:=by
  simp only[liftC,liftH,liftF,eval_add,eval_mul,eval_pow,eval_one,
   (vanish _ a).1,(vanish _ b).1,(vanish _ a).2,(vanish _ b).2,mm _ m1,mm _ m2,cz]
  ring
 have r:(liftC d.D (C (d.D.y i)) 1).eval c=0 :=
  (characterize d.D i _).mp hit _ eval_C
 have actual:(liftC d.D d.D.P 1).eval c=0:=by
  have e:liftC d.D d.D.P 1=0:=by
   have hv:evalContact d.D.F d.D.P=0:=by
    unfold KerD45Data.F
    exact d.D.hFvan
   rw[N47.shape47 d] at hv
   simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
   rw[cOne];simpa [mul_comm] using hv
  rw[e,eval_zero]
 rw[s,eval_C] at r
 rw[s] at actual
 have nz:(d.D.gj 0).derivative.eval c≠0:=by
  intro eq
  obtain ⟨W,hw⟩:=witness d i T sz
  apply hw
  rw[s,eq,zero_mul,add_zero]
  simpa [eq] using r
 rw[←d.fitSet,d.fullFits]
 apply mul_left_cancel₀ nz
 exact add_left_cancel (actual.trans r.symm)
end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
theorem ready_zero (ct:ChartNative47 D):InfReady D 0:=by
 have gl:∀j:Fin 3,D.gj j≠0 →
   (D.gj j).natDegree+2*j.val*1048575≤ N47.H D:=by
  intro j n
  have eq:(h D).coeff (2*j.val)=(D.gj j).map ι:= by
   rw[h,coeff_map,D.f1_coeff_even]
   rfl
  have m:(h D).coeff (2*j.val)≠0:=eq.symm ▸ (map_ne_zero n (f:=ι))
  have lw:=ct.hw _ m
  rw[eq,natDegree_map] at lw
  exact lw
 have w:5242875≤ D.W_F+1:=D.hWF_lo
 apply infReady47 ct (by decide)
 ·have two:=gl 2 D.g2_ne_zero
  change (D.gj 2).natDegree+4*1048575≤ D.W_F-1048574 at two
  omega
 by_cases n:D.gj 1=0
 ·rw[n,natDegree_zero]
  omega
 have one:=gl 1 n
 change (D.gj 1).natDegree+2*1048575≤ D.W_F-1048574 at one
 omega
theorem scalar (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+loss) :
  Graph47 D U P (fun _=>1) 1 1 1 1 0 loss:=by
 refine ⟨one_ne_zero,one_ne_zero,one_ne_zero,one_ne_zero,one_dvd _,one_dvd _,
  isCoprime_one_left,isCoprime_one_left,by simp,by simp,by simp[Power52,isCoprime_one_left],one_dvd _,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro j hj
  exact ⟨one_ne_zero,le_rfl,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left⟩
 ·exact fun _ _=>isCoprime_one_right
 ·simpa only [natDegree_one,add_zero] using deg
 ·intro j hj
  obtain ⟨e,n⟩:=graph j hj
  rw[one_mul,cOne,hOne,e,mul_comm (P j).derivative,CharTwo.add_self_eq_zero]
  exact ⟨rfl,n⟩
 ·exact fun j _=>⟨liftH D (P j) (1*1),by simp,isCoprime_one_right⟩
 ·exact fun j _=>⟨liftH D (P j) (1*1),by simp,isCoprime_one_right⟩
 ·simpa only [one_mul] using fits
 ·intro j hj k hk ne
  rw[mul_one,mul_one,←CharTwo.sub_eq_add]
  exact ⟨sub_ne_zero.mpr (inj.ne hj hk ne),one_dvd _⟩
