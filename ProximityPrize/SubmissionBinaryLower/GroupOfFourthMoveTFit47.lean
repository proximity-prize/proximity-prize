import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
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
    1479141≤(fitsProjective47 (x.d a (u.good a ha).mem).D A 1 1).card+(u.bad47 x y).card := by
  let d:=x.d y (u.good y hy).mem
  have n:1479141≤(Az y).card:=by rw [←d.fitSet];exact d.D.hAz_card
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

theorem budget_gate47 {D:KerD45Data} {r:KerD45Syzygy D} (h:GTame47 r)
    (fit:Tangent47.Fits47 D) (m loss:ℕ) (lm:m*loss≤ D.n0)
    (mode:m=2∨m=3∨m=5∨m=7∨m=12) (l:loss≤ D.a0) : LayerBudget47 D m loss := by
  apply LayerBudget47.g47 h.1 h.2 m loss lm (Or.inr mode)
  rcases fit with ⟨e,b⟩|⟨e,b⟩
  · exact Or.inl ⟨e,by omega⟩
  · exact Or.inr ⟨e,by omega⟩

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

def LayerPrice47 : Prop :=
  ∀{D:KerD45Data}, ChartNative47 D → (∀i,D.k i≤3) → Area D →
    ∀(U:Finset K) (P:K→ K[X]), Set.InjOn P U → (∀y∈U,(P y).natDegree≤1048575) →
    (∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative ∧ D.f1.eval (P y)≠0) →
    ∀(m loss:ℕ), (∀y∈U,1479141≤(fitsProjective47 D (P y) 1 1).card+loss) →
      loss≤ D.n0 → LayerBudget47 D m loss → U.card≤ LayerBound47 m

theorem collision_layer47 (price:LayerPrice47) (x:Pin f w g P Az) (hq:q=1∨q=2)
    (ch:Chosen u g B) (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
    (td:v.t.natDegree=0) (cap:v.V.natDegree≤1048575+(p.r u.z).natDegree)
    (m k:ℕ) (lo:2≤ m)
    (side:((m=2∨m=3∨m=5∨m=7∨m=12) ∧ k=m ∧ SideG x p B ∧
       (∀z h,Tangent47.Fits47 (x.d z h).D)) ∨ (k=12 ∧ SideA x)) :
    (hits u.tag47 U m).card ≤ LayerBound47 k := by
  obtain ⟨W,sub,inj,eq,pick⟩:=Layer47.select u.tag47 U m (fun y=>(u.bad47 x y).card)
  rw [←eq]
  by_cases ne:W.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp ne]

  obtain ⟨a,ma,mx⟩:=Finset.exists_max_image W (fun y=>(u.bad47 x y).card) ne
  have sv:W⊆u.V:=fun y hy=>(all y (sub hy)).mem
  have ha:=sv ma
  have hm:=(u.good a ha).mem
  let d:=(x.d a hm).D
  have base (y:K) (hy:y∈W) : ∃A:K[X],u.shift47 a y=u.denom y*A := by
    have low:1<(group u.tag47 U (u.tag47 y)).card:=lo.trans (pick y hy).1
    obtain ⟨b,hb,nb⟩:=Finset.exists_mem_ne low y
    obtain ⟨mb,eb⟩:=Finset.mem_filter.mp hb
    exact u.shift_exists47 hq (sv hy) (all b mb).mem eb.symm nb.symm a
  choose! Q move using base
  have eqQ:=u.shift_injective47 a ha Q (fun y hy=>sv hy) inj move
  have deg : ∀y∈W,(Q y).natDegree≤1048575:=fun y h=>u.shift_degree47 ha (sv h) cap (move y h)
  have graph : ∀y∈W,d.f0.eval (Q y)=d.f1.eval (Q y)*(Q y).derivative ∧ d.f1.eval (Q y)≠0 :=
    fun y h=>u.shift_graph47 x ha (sv h) (move y h)
  let loss:=(u.bad47 x a).card
  have fits:∀y∈W,1479141≤(fitsProjective47 d (Q y) 1 1).card+loss:=by
    intro y hy
    exact (u.shifted_fits47 x ha (sv hy) (all y (sub hy)).sn td (move y hy)).trans
      (Nat.add_le_add_left (mx y hy) _)

  have lm:m*loss≤ d.n0:=u.bad_mass47 x hq ch all sz td ha m (pick a ma).1 (pick a ma).2
  have sm:loss≤ d.n0:=(Nat.le_mul_of_pos_left _ (by omega:0< m)).trans lm
  apply price (x.chart a hm) (x.kcap a hm) (x.area a hm) W Q eqQ deg graph k loss fits sm
  rcases side with ⟨mode,rfl,gside,fs⟩|⟨rfl,aside⟩
  · obtain ⟨s,t⟩:=gside.1 a hm
    exact budget_gate47 t (fs a hm) _ loss lm mode (u.bad_anchor47 x hq ch all sz td ha)
  · obtain ⟨s,t⟩:=aside a hm
    exact LayerBudget47.ab47 t loss sm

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


open B6407Prefix.Sphere47

theorem collisionAffine47 (price:Equiv.LayerPrice47) : CollisionAffine47 := by
  intro u₀ u₁ q S g P Az f w j p v hq hd wide win x B rate side u ch U all coll first
  by_cases sz:6≤ U.card
  case neg =>
    exact ⟨U,Finset.Subset.refl U,by omega,Finset.card_image_le.trans (by omega)⟩
  have pair:∃y∈U,∃a∈U,u.tag47 y=u.tag47 a ∧ y≠a:=by
    by_contra! h
    exact coll (fun y hy a ha e=>h y hy a ha e)
  obtain ⟨y,hy,a,ha,e,ne⟩:=pair
  obtain ⟨td,cap⟩:=u.collision_cap47 hq (all y hy).mem (all a ha).mem e ne
  have one:=first td cap
  rcases side with ⟨gside,fit,rfl⟩|⟨aside,rfl⟩
  · apply Layer47.useG u.tag47 U one
    intro m mode
    have low:2≤ m:=by omega
    exact u.collision_layer47 price x hq ch all sz td cap m m low (Or.inl ⟨mode,rfl,gside,fit⟩)
  · apply Layer47.useA u.tag47 U one
    exact u.collision_layer47 price x hq ch all sz td cap 2 12 (by decide) (Or.inr ⟨rfl,aside.1⟩)

end LinearJet.Pencil.Reduced
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 42000000

section
theorem move_tag47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (db dt du ix sl : ℚ) (dn:0≤ db) (tn:0≤ dt) (un:0 ≤ du) (ixn:0 ≤ ix) (sln:0 ≤ sl)
    (ht : z+4*dt ≤ x 8)
    (ha : x 8+4*ix+sl≤ x 1) (hb : x 9+2*ix+sl+2≤ x 1)
    (hm : x 10+4*ix+sl+5≤2*x 1)
    (ar : GrowsMove47 db (2*dt+du) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    dt=0 → ix=0 → sl=0 → 24000≤ ee+x 4+x 5+x 6 → 325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8223387500*db+9665000000*dt+8580000000*ix+1086000000*(sl+du) +8451200000*loss ≤ 5100000000000 := by
  intro dtz ixz slz big
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem move_tag_cap47 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤299825000+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301000000+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    T₀.natDegree=0 → ix=0 → sl=0 → 24000≤ B6407H16Total.nativeExceptional D+D.n0+D.n1+D.n3 →
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+
        (D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8223387500*(cut.natDegree:ℤ)+9665000000*(T₀.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((sl:ℤ)+(U.natDegree:ℤ)) +8451200000*(loss:ℤ) ≤ 5100000000000 := by
  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have d := move_tag47 rows hz hshort htight ri cor le cut.natDegree T₀.natDegree U.natDegree ix sl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [terminalCoordinates];exact_mod_cast ht)
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx)
    proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  intro dtz ixz slz big
  have dd:=d (by exact_mod_cast dtz) (by exact_mod_cast ixz) (by exact_mod_cast slz) (by simp only [terminalCoordinates];exact_mod_cast big)
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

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


section
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

private theorem step1 (a b w i:ℕ)
    (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w) :
    let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
    a+4*i+sl+5242874≤ w ∧ b+2*i+sl+2+5242874≤2097152+w := by
  dsimp only
  omega

private theorem step2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : a+b+c+i+l≤9000 := by omega

private theorem span2 {a b c i l n:ℕ} (h:2*(a+b+i)+c≤1266) (u:l≤ n) (v:n≤7152) : 3*(a+b+i)+2*l≤20000 := by omega

theorem Spec47.move_tag_budget47 {s:KerD45Syzygy D} {wR:f.Rich}
    (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
    (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^84333)
    (ix:ℕ)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    T₀.natDegree=0 → ix=0 → 24000≤ B6407H16Total.nativeExceptional D+D.n0+D.n1+D.n3 →
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*((p.r y).natDegree:ℤ)+9665000000*(T₀.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(U.natDegree:ℤ))+
    8451200000*(loss:ℤ) ≤ 5100000000000 := by
  obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
  have moved (d:A.TerminalData B w) : ChargeSupport47 d (p.r y) (T₀^2*U) := by
    apply a.support47 b input d g flat c tp.tn cp hu cv du
    intro x h kind site pr hx
    exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
  obtain ⟨_,_,a0,b0,e,_⟩:=tp.charges
  have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e⟩
  let sl:=HeightSlack47 D ix
  obtain ⟨la,lb⟩:=step1 _ _ _ _ ha hb
  have det:=det_cap input data ix sl la lb
  intro dtz ixz big
  have slz:sl=0:=by simp [sl,HeightSlack47,ixz]
  exact move_tag_cap47 _ _ _ g.rn tp.tn un input sh tg bad zero moved
    ix sl ht la lb det tail loss lm gate dtz ixz slz big

end Pencil

end LinearJet
end

end Family47
end
section
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem det_id (a b:K) :
    u.numer a*p.r b+u.numer b*p.r a=p.r u.z*u.det47 a b := by
  apply mul_right_cancel₀ v.tn
  calc
    _=u.numer a*u.denom b+u.numer b*u.denom a:=by rw [add_mul,mul_assoc,mul_assoc];rfl
    _=u.denom u.z*u.det47 a b:=u.detspec a b
    _=_:=by unfold denom;ring

theorem pr_deg {a:K} (ha:a∈u.V) :
    (u.numer a).natDegree ≤ 1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z := by
  have e : (v.u u.z a).natDegree≤ v.V.natDegree := by
    change ((C (u.z^q)+C (a^q))*v.V).natDegree≤_
    rw [←map_add]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add])
  unfold numer excess
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ?_
  · have:=w.pd _ (u.good a ha).mem
    apply natDegree_mul_le.trans
    have d:=natDegree_mul_le (p:=p.r u.z) (q:=v.t)
    norm_num [wY] at *
    omega
  · norm_num [wY] at *;omega

theorem pr_ha (x:Pin f w g P Az) (ch:Chosen u g B) :
    let D:=(x.d u.z u.hz.mem).D
    (D.gj 2).natDegree+4*excess v u.z+5242874≤ D.W_F ∧
    (D.gj 1).natDegree+2*excess v u.z+2+5242874≤2097152+D.W_F := by
  dsimp only
  obtain ⟨a,b⟩:=ch.safe
  have t:=(x.d u.z u.hz.mem).D.hWF_lo
  rw [←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,(x.d u.z u.hz.mem).weight]
  rw [(x.d u.z u.hz.mem).weight] at t
  norm_num [wY] at *
  omega

theorem pr_t (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B) :
    TInput47 (x.d u.z u.hz.mem).D v.t := by
  refine ⟨v.tn,?_,?_⟩
  · rw [←x.m2 u.z u.hz.mem,←x.m1 u.z u.hz.mem,←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,←x.c u.z u.hz.mem]
    exact u.tcharges47 x hq ch.rt
  · rw [(x.d u.z u.hz.mem).orders]
    exact fun i hi=>u.tclear47 x hq i hi ch.rt

theorem pr_cop (hq:q=1∨q=2) (ch:Chosen u g B) {a b:K} (ne:a≠b) :
    IsCoprime v.t (u.numer a*p.r b+u.numer b*p.r a) := by
  rw [u.det_id,det47,denom,denom,←mul_assoc,←mul_assoc,←add_mul]
  have gu:IsUnit (gap (q:=q) a b):=(unit47 (gapn hq ne)).mpr (gapd _ _)
  have ug:IsCoprime v.t (v.u a b):=((isCoprime_zero_left.mpr gu).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right v.cop
  exact ch.rt.symm.mul_right (ug.mul_add_right_right _)

set_option maxHeartbeats 480000 in

theorem pr_data (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84333) (hc:IsCoprime (p.r u.z) V)
    {loss:ℕ} (lostB:∀y∈W,(u.lost x y).card≤ loss) :
    Projective47 (x.d u.z u.hz.mem).D W u.numer p.r (p.r u.z) v.t U (excess v u.z) loss := by
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
  refine ⟨u.hz.rn,v.tn,un,ur,ch.rt,ch.rn,(u.pr_t x hq ch).clear,
    u.movdivbig x (all l hl).mem (all l hl).rx ⟨_,hu⟩ ur,?_,?_,?_,?_,?_⟩
  · intro y hy
    have d:=all y hy
    exact ⟨d.good.rn,(u.same y d.mem).symm,d.sn,by rw [←x.a u.z u.hz.mem];exact d.sa,d.st,d.sr⟩
  · exact fun y hy=>u.pr_deg (all y hy).mem
  · intro y hy
    refine ⟨?_,u.hprofile x ch (all y hy).mem (all y hy).rg hu hc⟩
    rw [←x.cform p u.z u.hz.mem]
    exact u.imagecon x (all y hy).mem
  · exact fun y hy=>(u.many x y (all y hy).mem).trans (Nat.add_le_add_left (lostB y hy) _)
  · intro y hy z hz ne
    rw [u.det_id]
    have n:u.tag47 y≠u.tag47 z:=fun eq=>ne (inj hy hz eq)
    exact ⟨mul_ne_zero u.hz.rn (u.detne (all y hy).mem (all z hz).mem n),dvd_mul_right _ _⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
open B6407Prefix.Sphere47 (Tloss47 Tloss47_n Tloss47_t)
set_option maxHeartbeats 42000000

section
theorem move_tfit47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (db dt du ix sl : ℚ) (dn:0≤ db) (tn:0≤ dt) (un:0 ≤ du) (ixn:0 ≤ ix) (sln:0 ≤ sl)
    (ht : z+4*dt ≤ x 8)
    (ha : x 8+4*ix+sl≤ x 1) (hb : x 9+2*ix+sl+2≤ x 1)
    (hm : x 10+4*ix+sl+5≤2*x 1)
    (ar : GrowsMove47 db (2*dt+du) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:loss≤ x 4)
    (j:ℚ) (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss+200000*j ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss+200000*j ≤29989006000+119716*x 6)) :
    2*(db+dt+ix)+du≤1266 ∧ 325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8223387500*db+9665000000*dt+8580000000*ix+1086000000*(sl+du) +8451200000*loss+5600000000*j ≤ 5160000000000 := by
  have sz:=move_area47 row hz short39 tight42 ri cor le db dt du ix sl dn tn un ixn sln ht ha hb hm ar cheap ee en tail
  refine ⟨sz.1,?_⟩
  clear sz
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem move_tfit_cap47 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤299825000+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301000000+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ)+200000*(Tloss47 D T₀:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ)+200000*(Tloss47 D T₀:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    2*(cut.natDegree+T₀.natDegree+ix)+U.natDegree≤1266 ∧
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+
        (D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8223387500*(cut.natDegree:ℤ)+9665000000*(T₀.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((sl:ℤ)+(U.natDegree:ℤ)) +8451200000*(loss:ℤ)+5600000000*(Tloss47 D T₀:ℤ) ≤ 5160000000000 := by
  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have d := move_tfit47 rows hz hshort htight ri cor le cut.natDegree T₀.natDegree U.natDegree ix sl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [terminalCoordinates];exact_mod_cast ht)
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx)
    proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm)
    (Tloss47 D T₀) (by positivity) (by exact_mod_cast Tloss47_t D tn)
    (by simp only [terminalCoordinates];exact_mod_cast Tloss47_n D T₀) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  obtain ⟨de,dd⟩:=d
  refine ⟨by exact_mod_cast de,?_⟩
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
