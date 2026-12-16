import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem shift_graph47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
    {A:K[X]} (move:u.shift47 a y=u.denom y*A) :
    let d:=(x.d a (u.good a ha).mem).D
    d.f0.eval A=d.f1.eval A*A.derivative ∧ d.f1.eval A≠0 := by
  dsimp only
  constructor
  · have E:=u.pull a ha (u.numer y) (u.denom y)
    rw [u.imagecon x hy,mul_zero,u.shift_compose47 a y,move,←mul_assoc,
      show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw [mul_one];rfl,
      p.con_mul] at E
    have d:=(mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
      (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left
      (pow_ne_zero 6 (mul_ne_zero u.dn0 (u.dn hy)))
    rw [x.cform p a (u.good a ha).mem,cOne] at d
    rw [mul_comm _ A.derivative]
    exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
  · have nn:=w.fn y (u.good y hy).mem
    change Anchor47.graph w y≠0 at nn
    rw [formGraph p w (u.good y hy).mem] at nn
    have n:=(mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (u.good a ha).rn) (pow_ne_zero 4 v.tn))
      (right_ne_zero_of_mul nn))

    have e:v.u y a=v.u a y:=by unfold LinearJet.Pencil.Reduced.u;rw [add_comm]
    rw [←v.form_pull y a _ _,e,mul_one,
      show p.r a*v.t*w.P y+v.u a y=u.denom y*A from move,
      show p.r y*v.t*1=u.denom y*1 from rfl,form_scale] at n
    rw [←hOne,←x.hform p a (u.good a ha).mem]
    exact mul_ne_zero (j.hn a (u.good a ha).mem) (right_ne_zero_of_mul n)

theorem shift_degree47 {a y:K} (ha:a∈u.V) (hy:y∈u.V)
    (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree) {A:K[X]} (move:u.shift47 a y=u.denom y*A) :
    A.natDegree≤1048575 := by
  by_cases n:A=0
  · simp [n]
  have bd:(u.shift47 a y).natDegree≤1048575+(u.denom y).natDegree:=by
    unfold shift47
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h:=w.pd _ (u.good y hy).mem
      apply natDegree_mul_le.trans
      rw [u.height47 ha,u.height47 hy]
      omega
    · change ((C (a^q)+C (y^q))*v.V).natDegree≤_
      rw [←map_add]
      apply natDegree_mul_le.trans
      rw [natDegree_C,u.height47 hy]
      omega
  rw [move,natDegree_mul (u.dn hy) n] at bd
  omega

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

def deviation47 (_u:v.Equiv w) (_g:Model u₀ u₁ q) (i:I) :=
  let c:=BinaryIRSProfile.domain i
  (p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c

def bad47 (_x:Pin f w g P Az) (y:K) : Finset I :=
  (Az y).filter (fun i=>u.deviation47 g i≠0)

theorem deviation_formula47 (g:Model u₀ u₁ q) (a y:K) (i:I) :
    let c:=BinaryIRSProfile.domain i
    (u.denom a).eval c*(u₀ i+y^q*u₁ i)+(v.u a y).eval c+
      (u.denom y).eval c*(u₀ i+a^q*u₁ i)=(a^q+y^q)*u.deviation47 g i := by
  let c:=BinaryIRSProfile.domain i
  change ((p.r₀+C (a^q)*p.r₁)*v.t).eval c*(u₀ i+y^q*u₁ i)+((C (a^q)+C (y^q))*v.V).eval c+
    ((p.r₀+C (y^q)*p.r₁)*v.t).eval c*(u₀ i+a^q*u₁ i)=_
  simp only [eval_add,eval_mul,eval_C,deviation47]
  change _=(a^q+y^q)*((p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c)
  linear_combination (p.r₀.eval c*u₀ i+p.r₁.eval c*a^q*y^q*u₁ i)*v.t.eval c*CharTwo.two_eq_zero (R:=K)

theorem power_ne47 (hq:q=1∨q=2) {y a:K} (ne:y≠a) : y^q+a^q≠0 := by
  intro e
  have n:=(collision_char47 hq ne).ne_zero
  rw [←map_add,e,map_zero] at n
  exact n rfl

theorem denom_eval47 (td:v.t.natDegree=0) {y:K} (sn:IsCoprime (p.r y) Ndom)
    (i:I) : (u.denom y).eval (BinaryIRSProfile.domain i)≠0 := by
  rw [denom,eval_mul]
  apply mul_ne_zero
  · intro e
    obtain ⟨a,b,c⟩:=sn
    have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
    simp only [eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t
  · obtain ⟨a,b⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
    intro e
    have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) b
    simp only [eval_mul,e,zero_mul,eval_one,zero_ne_one] at t

theorem deviation_vanish47 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
    (i:I) (hk:1≤ g.k i) : u.deviation47 g i=0 := by
  let a:=u.z+1
  have ne:a≠u.z:=by simp [a]
  have z:=u.rigid x hq (U:=U) (fun y hy=>(all y hy).mem) sz i hk
    (fun y hy=>u.denom_eval47 td (all y hy).sn i) (u.denom_eval47 td ch.rn i) a
  have e:=u.deviation_formula47 g a u.z i
  have sw:v.u a u.z=v.u u.z a:=by unfold LinearJet.Pencil.Reduced.u;rw [add_comm]
  dsimp only at e
  rw [sw,z,mul_comm (u₀ i+a^q*u₁ i),CharTwo.add_self_eq_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (power_ne47 hq ne)

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem msg_receiver47 (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I) (h:i∈Az y) :
    (w.P y).eval (BinaryIRSProfile.domain i)=u₀ i+y^q*u₁ i := by
  let d:=x.d y (u.good y hy).mem
  rw [x.msg y (u.good y hy).mem,d.D.hagree i (by rwa [d.fitSet]), d.received]

theorem bad_disjoint47 (x:Pin f w g P Az) (hq:q=1∨q=2)
    {a y:K} (ha:a∈u.V) (hy:y∈u.V) (e:u.tag47 a=u.tag47 y) (ne:a≠y) :
    Disjoint (u.bad47 x a) (u.bad47 x y) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨ia,n⟩:=Finset.mem_filter.mp hi
  obtain ⟨iy,_⟩:=Finset.mem_filter.mp hj
  have E:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.collision_det47 ha hy e)
  simp only [det47,eval_add,eval_zero,eval_mul,u.msg_receiver47 x ha i ia,u.msg_receiver47 x hy i iy] at E
  have eq:=u.deviation_formula47 g a y i
  dsimp only at eq
  have z:(a^q+y^q)*u.deviation47 g i=0:=by linear_combination E-eq
  exact n ((mul_eq_zero.mp z).resolve_left (power_ne47 hq ne))

theorem shifted_fits47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
    (sn:IsCoprime (p.r y) Ndom) (td:v.t.natDegree=0)
    {A:K[X]} (move:u.shift47 a y=u.denom y*A) :
    1479061≤(fitsProjective47 (x.d a (u.good a ha).mem).D A 1 1).card+(u.bad47 x y).card := by
  let d:=x.d y (u.good y hy).mem
  have n:1479061≤(Az y).card:=by rw [←d.fitSet];have :=d.D.hAz_card;unfold B6407HybridP64.A at this;omega
  have sub:Az y ⊆ fitsProjective47 (x.d a (u.good a ha).mem).D A 1 1 ∪u.bad47 x y:=by
    intro i hi
    by_cases t:u.deviation47 g i=0
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩)
      rw [eval_one,mul_one,(x.d a (u.good a ha).mem).received]
      apply mul_left_cancel₀ (u.denom_eval47 td sn i)
      have eq:=u.deviation_formula47 g a y i
      dsimp only at eq
      rw [t,mul_zero] at eq
      rw [←eval_mul,←move,shift47,eval_add,eval_mul,u.msg_receiver47 x hy i hi]
      exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
  exact n.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

open Layer47
private theorem count_mass {D:Type*} [DecidableEq D] (T:Finset K) (A:K→ Finset D) (G:Finset D)
    (pd:(T:Set K).PairwiseDisjoint A)
    (hb:∀y∈T,A y⊆G) (v m:ℕ) (hm:m≤ T.card)
    (mn:∀y∈T,v≤(A y).card) : m*v≤ G.card:=by
  have sub:T.biUnion A⊆G:=by
    intro i hi
    obtain ⟨b,hb',h⟩:=Finset.mem_biUnion.mp hi
    exact hb b hb' h
  calc
    m*v≤ T.card*v:=Nat.mul_le_mul_right _ hm
    _ = ∑_b∈T,v := (Finset.sum_const_nat (fun _ _=>rfl)).symm
    _ ≤ ∑b∈T,(A b).card := Finset.sum_le_sum mn
    _ = (T.biUnion A).card := (Finset.card_biUnion pd).symm
    _ ≤ G.card := Finset.card_le_card sub


theorem bad_pair47 (x:Pin f w g P Az) (hq:q=1∨q=2) (all:∀y∈U,u.Admit B g y) (y:K) :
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
    (minimal:∀b∈group u.tag47 U (u.tag47 y),(u.bad47 x y).card≤(u.bad47 x b).card) :
    m*(u.bad47 x y).card≤(x.d a (u.good a ha).mem).D.n0 := by
  let T:=group u.tag47 U (u.tag47 y)
  have pd:=u.bad_pair47 x hq all y
  let G:=Finset.univ.filter fun i:I=>g.k i=0
  have hb:∀y∈T,u.bad47 x y⊆G:=by
    intro b hb i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun n=>
      (Finset.mem_filter.mp h).2 (u.deviation_vanish47 x hq ch all sz td i (Nat.one_le_iff_ne_zero.mpr n))⟩
  have e:(x.d a (u.good a ha).mem).D.n0=G.card:=by unfold n0;rw [(x.d a (u.good a ha).mem).orders]
  have z:=count_mass T (u.bad47 x) G pd hb (u.bad47 x y).card m hit minimal
  exact z.trans e.symm.le

theorem bad_anchor47 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
    {a:K} (ha:a∈u.V) : (u.bad47 x a).card≤(x.d a (u.good a ha).mem).D.a0 := by
  let d:=x.d a (u.good a ha).mem
  rw [a0,d.fitSet,d.orders]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h,n⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h,Classical.byContradiction fun e=>
    n (u.deviation_vanish47 x hq ch all sz td i (Nat.one_le_iff_ne_zero.mpr e))⟩

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem shift_injective47 (a:K) (ha:a∈u.V) (Q:K→ K[X])
    (all:∀y∈U,y∈u.V) (inj:Set.InjOn u.tag47 U)
    (move:∀y∈U,u.shift47 a y=u.denom y*Q y) : Set.InjOn Q U := by
  intro y hy b hb e
  apply inj hy hb
  by_contra n
  have E:=u.shift_cross47 a y b
  rw [move y hy,move b hb,e,mul_right_comm (u.denom y),
    mul_right_comm (u.denom b) (Q b),mul_comm (u.denom b) (u.denom y),CharTwo.add_self_eq_zero] at E
  exact mul_ne_zero (u.dn ha) (u.detne (all y hy) (all b hb) n) E.symm

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
