import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDues51
import ProximityPrize.SubmissionBinaryLower.FourthJetMark49
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

def mode51 (hit:Bool) (n:ℕ) : Bool := (hit && decide (n=4)) || decide (n=3)
def billRate (hit:Bool) (n j M:ℕ) : ℕ :=
  if hit ∧ n=3 ∧ j=2 ∧ M=4 then 7 else tStep (mode51 hit n) j M
def billMass (plan hit:Bool) (n j M:ℕ) : ℕ :=
  if hit ∧ n=4 ∧ j=1 then (if plan then 43 else 44)
  else earned plan hit M (billRate hit n j M)

def last51 (m:ℕ→ℕ) (r cap:ℕ) : ℕ :=
  (Finset.range cap).sup (fun i=>if m i< r then i+1 else 0)
def depth51 (hit:Bool) (m:ℕ→ℕ) (r cap:ℕ) : ℕ :=
  max (if hit ∧ m 1=4 then 2 else 1) (last51 m r cap)
def rate51 (hit:Bool) (m:ℕ→ℕ) (r cap:ℕ) : ℕ :=
  billRate hit (m 1) (depth51 hit m r cap) r

namespace CurveBill
variable (s:v.Sect cap)
theorem moves {i j:ℕ} (a:i≤ j) : s.M i≤ s.M j := by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k _ ih=>exact ih.trans (s.mono k)

theorem falls {i j:ℕ} (a:i≤ j) : s.m j≤ s.m i := by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k _ ih=>exact le_trans (s.conc (k+1) (by omega)) (by simpa)

theorem live (j:ℕ) (u:0< s.m j) : j+1≤ s.M (j+1) := by
  induction j with
  | zero=>have:=s.step 0;rw [s.zero] at this;omega
  | succ j ih=>
    have h:=ih (u.trans_le (falls s (Nat.le_succ j)))
    have e:=s.step (j+1)
    omega

omit [CharP K 2] in
theorem lastBound : last51 s.M s.r cap≤ cap := by
  apply Finset.sup_le
  intro i hi
  rw [Finset.mem_range] at hi
  split_ifs<;> omega

theorem cutAfter (i:ℕ) (l:last51 s.M s.r cap ≤ i) : s.M i=s.r := by
  apply le_antisymm (s.leR _)
  by_contra! less
  by_cases b:i< cap
  · have e:=(Finset.sup_le_iff.mp l) (b:=i) (Finset.mem_range.mpr b)
    rw [ite_eq_left less] at e
    omega
  have:=moves s (le_of_not_gt b);rw [s.full] at this
  omega
theorem cutBefore (i:ℕ) (l:i< last51 s.M s.r cap) : 0< s.m i:= by
  by_contra! h
  have stop (j:ℕ) (a:i≤ j) : s.M j=s.M i:= by
    induction j,a using Nat.le_induction with
    | base=>rfl
    | succ k le ih=>
      have:=falls s le
      rw [←s.step,ih,show s.m k=0 by omega,add_zero]
  have:=lastBound s
  have e:= stop cap (by omega)
  rw [s.full] at e
  apply (not_le_of_gt l)
  apply Finset.sup_le
  intro j _
  by_cases u:j < i
  · split_ifs<;> omega
  rw [stop j (by omega),←e,ite_eq_right (lt_irrefl _)]
  omega

theorem done (hit:Bool) :
    let j:=depth51 hit s.M s.r cap
    0< j ∧ j≤ cap+1 ∧ s.M j=s.r ∧
      (0< s.m (j-1) ∨ (hit ∧ ((j=1 ∧ s.M 1=0) ∨ (j=2 ∧ s.M 1=4))) ∨ s.r=0) := by
  have first:=s.leR 1
  have lim:=s.rc
  have b:=lastBound s
  let j:=depth51 hit s.M s.r cap
  have lo:last51 s.M s.r cap≤ j:=le_max_right _ _
  have top:0< j ∧ j≤ cap+1:=by unfold j depth51;split_ifs<;> omega
  refine ⟨top.1,top.2,cutAfter s j lo,?_⟩
  by_cases eq:j=last51 s.M s.r cap
  · exact Or.inl (cutBefore s (j-1) (by omega))
  have a:=cutAfter s (j-1) (by omega)
  right
  by_cases z:hit ∧ s.M 1=4
  · have hj:j=2:=by unfold j depth51 at *;rw [ite_eq_left z] at *;omega
    exact Or.inl ⟨z.1,Or.inr ⟨hj,z.2⟩⟩
  have hj:j=1:=by unfold j depth51 at *;rw [ite_eq_right z] at *;omega
  rw [hj,show 1-1=0 by decide,s.zero] at a
  exact Or.inr a.symm

end CurveBill

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

section
def bounty (grid:Bool) (n:ℕ) (off:Bool) :=
  if grid then
    if n=0 then 1706 else if n≤2 then 3412 else
    if n=5 then 6392 else if n=4 ∧ off then 4160 else 3992
  else 0

def fit51 (grid:Bool) (p:K[X]) : Bool := grid && decide (p.eval 0=0)

structure Rack (K:Type) [Field K] where
  roots : Finset K
  bed : K→ Garden K (ℕ×K[X])

def Rack.cost (a:Rack K) := ∑k∈a.roots,(a.bed k).cost

def Rack.pays (a:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (mass rate:ℕ) :=
  ∃k∈a.roots,(a.bed k).serves (R51 h f) y (value51 h f d y) mass rate

def Rack.built (a:Bool→ Rack K) (grid:Bool) (b:Scene v cap h f)
    (d:Hasse E) (S:Finset (v.Sect cap)) :=
  ∀s∈S,∀y:E,V(y) f=V(y) h*d.d1 y→ high (8*cap+100) (y-φ (b.point s))→
    let hit:=fit51 grid s.P
    let t:=rate51 hit s.M s.r cap
    (hit=true ∨ 0< s.r)→∀plan,(a plan).pays h f d y (earned plan hit s.r t) t

open B6401KerDOrders B6407Prefix

def Scene.inputs (v:Curve K) (grid:Bool) (n:ℕ) (off:Bool) :=
  v.a≠0 ∧ v.Prim ∧ resultant v.f v.h 5 4≠0 ∧
  (grid=true→ v.Core n ∧
    (n=3→ OrdinaryOrder (B6407Prefix.corrected v.f v.h) 5) ∧
    (n=4 → off=false→ v.a.eval 0 ≠ 0→∃z:K,OrdinaryOrder (v.f+C (C z)*v.h) 5))

def Rack.contract (b:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
    (d:Hasse E) (S:Finset (v.Sect cap)) :=
  ∃a:Bool→ Rack K,145*(a false).cost+263*(a true).cost≤
    408*(bounty grid n off+120*(resultant v.f v.h 5 4).rootMultiplicity 0) ∧
    Rack.built a grid b d S

end
section
theorem rateBand51 (mode:Bool) (j r:ℕ) (lo:2≤ j) (hi:j≤ r) :
    3*r≤2*tStep mode j r ∧ tStep mode j r≤2*r := by
  simp only [tStep,tRate,rRate]
  cases mode <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> split_ifs <;> omega

theorem rateBounds51 (hit:Bool) (s:v.Sect cap) (hp:v.Prim) :
    3*s.r≤2*rate51 hit s.M s.r cap ∧ rate51 hit s.M s.r cap≤2*s.r := by
  let j:=depth51 hit s.M s.r cap
  have q:=CurveBill.done s hit
  change 0< j ∧ j≤ cap+1 ∧ s.M j=s.r ∧ _ at q
  change 3*s.r≤2*billRate hit (s.M 1) j s.r ∧ billRate hit (s.M 1) j s.r≤2*s.r
  by_cases z:j=1
  · have e:s.M 1=s.r:=by rw [←z];exact q.2.2.1
    have le:=s.le_first hp
    rw [Curve.Sect.m,s.zero,Nat.sub_zero,e] at le
    rw [z,e]
    generalize s.r=x at *
    interval_cases x <;> cases hit<;> decide +kernel
  have hi:j≤ s.r:=by
    rcases q.2.2.2 with pos|⟨_,u⟩|zero
    · have l:=CurveBill.live s (j-1) pos
      rw [Nat.sub_add_cancel q.1] at l
      exact l.trans (s.leR _)
    · have h:=s.leR 1
      omega
    have le:j≤1:=by
      have l:last51 s.M s.r cap≤1:=by
        apply Finset.sup_le
        intro i _
        rw [ite_eq_right (by rw [zero];omega : ¬s.M i< s.r)]
        omega
      unfold j depth51
      have h:=s.leR 1
      split_ifs<;> omega
    omega
  unfold billRate
  split_ifs
  · omega
  exact rateBand51 _ _ _ (by omega) hi

end
section
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}

theorem gridMarked (u:Scene.inputs v grid n off) (s:v.Sect cap)
    (ht:fit51 grid s.P=true) (eq:s.M 1=3) : s.marked51 := by
  simp only [fit51,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨core,co,_⟩:=u.2.2.2 ht.1
  have en:=core.first s ht.2
  rw [Curve.Sect.m,s.zero,Nat.sub_zero,eq] at en
  have o:=co en.symm
  have h:v.h.coeff 1=0:=by simp [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  have z:cut v.v 2:=by
    rw [cut,X_pow_dvd_iff]
    intro i hi
    have e:=o (i+1) 2 (by omega)
    rw [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at e
    simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
  have b1:cut v.b 1:=(cutB _ cap).down (show 1≤ Curve.Sect.b v cap by have:=s.cb 1;omega)
  have x:cut s.P 1:=by rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ht.2
  have bi:cut (v.b*s.P).derivative 2:=by
    obtain ⟨p,hp⟩:=b1.mul x
    rw [hp,show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
      CharTwo.add_self_eq_zero,zero_mul,zero_add]
    rw [cut,sq];exact dvd_mul_right _ _
  have K:=s.leR 1
  have:=s.rc
  exact ⟨eq,(z.add bi).toOrd (by omega)⟩

theorem markedLevel (u:Scene.inputs v grid n off) (s:v.Sect cap)
    (ht:fit51 grid s.P=true) : s.M 1=n := by
  simp only [fit51,Bool.and_eq_true,decide_eq_true_eq] at ht
  simpa [Curve.Sect.m] using (u.2.2.2 ht.1).1.first s ht.2

end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
structure Stands (v:Curve K) (cap:ℕ) (grid:Bool) (n:ℕ) (off:Bool) where
  p:v.Forest cap
  u:Scene.inputs v grid n off
  added:ℕ→ Finset (v.Sect cap)
  zero:∀j s,s∈added j→ s.m j=0 ∧ fit51 grid s.P=true ∧ ((j=0 ∧ n=0) ∨ (j=1 ∧ n=4))
  inj:∀j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(added j)

namespace Stands
variable (w:Stands v cap grid n off)
def all (j:ℕ) := w.p.S j ∪ w.added j
def cover (S:Finset (v.Sect cap)) := ∀s∈S,∀j,s.m j=0→ fit51 grid s.P=true→
  ((j=0 ∧ n=0) ∨ (j=1 ∧ n=4)) → ∃t∈w.added j,t.key j=s.key j
def keys := (w.all 0).image (fun s=>s.P.eval 0)
def part (y:K) (j:ℕ) := (w.all j).filter (fun s=>s.P.eval 0=y)
theorem disj (j:ℕ) : Disjoint (w.p.S j) (w.added j) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  exact ((w.p.row j).pos s hs).ne' (w.zero j s ht).1

theorem unique (j:ℕ) : Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(w.all j) := by
  intro s hs t ht k
  change s.key j=t.key j at k
  have eq:=s.same_m t k
  rcases Finset.mem_union.mp hs with hs|hs <;> rcases Finset.mem_union.mp ht with ht|ht
  · exact (w.p.row j).inj hs ht k
  · have:= (w.p.row j).pos s hs;have:=(w.zero j t ht).1;omega
  · have:= (w.p.row j).pos t ht;have:=(w.zero j s hs).1;omega
  exact w.inj j hs ht k

theorem once {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)) : 0< s.m j:= by
  rcases Finset.mem_union.mp hs with pos|z
  · exact ((w.p.row _).pos s pos).trans_le (CurveBill.falls s (Nat.le_succ j))
  obtain ⟨_,u,k⟩:=w.zero _ s z
  have e:=markedLevel w.u s u
  rw [show j=0 by omega,Curve.Sect.m,s.zero,e]
  omega

theorem before {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)) :
    ∃t∈w.all j,t.key j=s.key j := by
  obtain ⟨t,ht,u⟩:=(w.p.row j).cover s (w.once s hs)
  exact ⟨t,Finset.mem_union_left _ ht,u⟩
theorem firstKey {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
    s.P.eval 0=t.P.eval 0 := by
  have e:s.key 0=t.key 0:=(s.keyeq t 0).mpr (((s.keyeq t j).mp u).down (by omega))
  simpa only [Curve.Sect.key0,List.cons.injEq,and_true] using e

theorem included {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j) : s.P.eval 0∈w.keys:=by
  induction j generalizing s with
  | zero=>exact Finset.mem_image_of_mem _ hs
  | succ j ih=>
    obtain ⟨t,ht,u⟩:=w.before s hs
    rw [←firstKey u];exact ih t ht

theorem selects (p:v.Forest cap) (u:Scene.inputs v grid n off) (S:Finset (v.Sect cap)) :
    ∃w:Stands v cap grid n off,w.p=p ∧ w.cover S := by
  let R (j:ℕ) := S.filter fun s=>s.m j=0 ∧ fit51 grid s.P=true ∧ ((j=0 ∧ n=0) ∨ (j=1 ∧ n=4))
  have pick (j:ℕ) : ∃added⊆R j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑added ∧
      ∀s∈R j,∃t∈added,t.key j=s.key j := by
    let W:=(R j).image (fun s=>s.key j)
    have ok (x:↥W):∃t∈R j,t.key j=x.val:=Finset.mem_image.mp x.property
    choose b hb e using ok
    refine ⟨W.attach.image b,?_,?_,?_⟩
    · intro s hs
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
      exact hb x
    · intro s hs t ht he
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
      obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp ht
      exact congrArg b (Subtype.ext ((e x).symm.trans (he.trans (e y))))
    intro s hs
    let x:↥W:=⟨s.key j,Finset.mem_image_of_mem _ hs⟩
    exact ⟨b x,Finset.mem_image_of_mem _ (Finset.mem_attach _ x),e x⟩
  choose added sub inj cov using pick
  refine ⟨⟨p,u,added,fun j s h=>(Finset.mem_filter.mp (sub j h)).2,inj⟩,rfl,?_⟩
  exact fun s hs j eq ht hj=>cov j s (Finset.mem_filter.mpr ⟨hs,eq,ht,hj⟩)
end Stands

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off)
section

theorem reaches (S:Finset (v.Sect cap)) (cov:w.cover S)
    (s:v.Sect cap) (hs:s∈S) (u:fit51 grid s.P=true ∨ 0< s.r) :
    let hit:=fit51 grid s.P
    ∃j≤ cap,depth51 hit s.M s.r cap=j+1 ∧ ∃t∈w.all j,t.key j=s.key j := by
  let hit:=fit51 grid s.P
  let k:=depth51 hit s.M s.r cap
  obtain ⟨pk,kb,_,h⟩:=CurveBill.done s hit
  change 0< k at pk
  change k≤ cap+1 at kb
  refine ⟨k-1,by omega,Nat.sub_add_cancel pk |>.symm,?_⟩
  by_cases z:0< s.m (k-1)
  · obtain ⟨t,ht,u⟩:=(w.p.row (k-1)).cover s z
    exact ⟨t,Finset.mem_union_left _ ht,u⟩
  have flag:hit=true ∧ ((k=1 ∧ s.M 1=0) ∨ (k=2 ∧ s.M 1=4)):=by
    rcases h with l|l|l
    · exact (z l).elim
    · exact l
    have hu:hit=true:=u.resolve_right (by omega)
    have m0:s.M 1=0:=by have:=s.leR 1;omega
    have one:last51 s.M s.r cap≤1:=by
      apply Finset.sup_le
      intro i _
      rw [ite_eq_right (by rw [l];omega : ¬s.M i< s.r)]
      omega
    have eq:k=1:=by unfold k depth51;rw [m0,ite_eq_right (by omega),max_eq_left one]
    exact ⟨hu,Or.inl ⟨eq,m0⟩⟩
  have:=markedLevel w.u s flag.1
  obtain ⟨t,ht,u⟩:=cov s hs (k-1) (by omega) flag.1 (by omega)
  exact ⟨t,Finset.mem_union_right _ ht,u⟩

theorem reachCap {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j) : j≤ cap:=by
  cases j with
  | zero=>omega
  | succ j=>
    have h:=CurveBill.live s j (w.once s hs)
    exact (h.trans (s.leR _)).trans s.rc
theorem firstFit {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
    fit51 grid s.P=fit51 grid t.P := by rw [fit51,fit51,firstKey u]

theorem firstMode {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
    s.M 1=t.M 1:=s.same t 1 (((s.keyeq t j).mp u).down (by omega))

theorem terminalPay (plan:Bool) (s:v.Sect cap) :
    let hit:=fit51 grid s.P
    let j:=depth51 hit s.M s.r cap
    billMass plan hit (s.M 1) j s.r=earned plan hit s.r (billRate hit (s.M 1) j s.r) := by
  dsimp only [billMass]
  split
  · next h =>
      have hh:=h.2.2
      rw [depth51,ite_eq_left ⟨h.1,h.2.1⟩] at hh
      omega
  rfl
end
section
def mode (y:K) := decide (∃s∈w.all 0,s.P.eval 0=y ∧ mode51 (fit51 grid s.P) (s.M 1)=true)

theorem modeAt {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j) : w.mode (s.P.eval 0)=mode51 (fit51 grid s.P) (s.M 1) := by
  obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp (w.included s hs)
  have key (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0) : u.key 0=s.key 0:=by
    simp [Curve.Sect.key0,v0]
  have same (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0):
      mode51 (fit51 grid u.P) (u.M 1)=mode51 (fit51 grid s.P) (s.M 1):=by
    rw [firstFit (key u v0),firstMode (key u v0)]
  apply Bool.eq_iff_iff.mpr
  rw [mode,decide_eq_true_iff]
  constructor
  · rintro ⟨u,_,e,a⟩
    rwa [same u e] at a
  exact fun h=>⟨t,ht,eq,(same t eq).trans h⟩

def narrow (grid:Bool) (x:K) (s:v.Sect cap) :=
  s.P.eval 0=x ∧ fit51 grid s.P=true ∧ s.marked51 ∧ s.m 1=1

theorem narrowEq (s t:v.Sect cap) (x:K) (u:narrow grid x s) (b:narrow grid x t) :
    s.key 1=t.key 1 := by
  obtain ⟨es,_,qs,ms⟩:=u
  obtain ⟨et,_,_,mt⟩:=b
  exact s.unique51 t qs (by simp [Curve.Sect.key0,es,et]) (by omega) (by omega)

def chooseDial (grid:Bool) (v:Curve K) (cap:ℕ) (x:K) :=
  if u:∃s:v.Sect cap,narrow grid x s then
    (Scene.cExist _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose
  else 0

theorem specDial (x:K) :
    (X^3∣chooseDial grid v cap x) ∧ (chooseDial grid v cap x=0 ∧ (¬ ∃s:v.Sect cap,narrow grid x s) ∨
      ∃s:v.Sect cap,narrow grid x s ∧ X*chooseDial grid v cap x=v.h.eval s.P) := by
  unfold chooseDial
  split
  · next u=>
      have t:=(Scene.cExist _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose_spec
      exact ⟨t.1,Or.inr ⟨_,u.choose_spec,t.2⟩⟩
  exact ⟨dvd_zero _,Or.inl ⟨rfl,by assumption⟩⟩
end
section
def peer (grid:Bool) (j:ℕ) (s:v.Sect cap) :=
  fit51 grid s.P=true ∧ s.M 1=3 ∧ j+1=2 ∧ s.M (j+1)=4

theorem peerNarrow {j:ℕ} (s:v.Sect cap) (u:Scene.inputs v grid n off) (h:peer grid j s) :
    narrow grid (s.P.eval 0) s := by
  obtain ⟨hit,eq,k,p⟩:=h
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  rw [k] at p
  exact ⟨rfl,hit,gridMarked u s hit eq,by omega⟩

theorem horizon (s:v.Sect cap) {j:ℕ} (hs:s∈w.all j) (jp:0< j)
    (t:v.Sect cap) (u:narrow grid (s.P.eval 0) t) :
    peer grid j s ∧ t.key 1=s.key 1 := by
  obtain ⟨e,ft,q,m⟩:=u
  have key:t.key 0=s.key 0:=by simp [Curve.Sect.key0,e]
  have fit:fit51 grid s.P=true:=(firstFit key).symm.trans ft
  have eq:s.M 1=3:=(firstMode key).symm.trans q.1
  have pos:0< s.m j:=by
    rcases Finset.mem_union.mp hs with a|a
    · exact (w.p.row j).pos s a
    have:=(w.zero j s a).2.2
    have:=markedLevel w.u s fit
    omega
  obtain ⟨rfl,z,f⟩:=t.finish51 s m q key j jp pos
  exact ⟨⟨fit,eq,rfl,f⟩,z⟩

theorem plainBefore {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)) :
    ¬peer grid j s := by
  intro h
  have m:=(peerNarrow s w.u h).2.2.2
  obtain ⟨ht,k,z,eq⟩:=h
  have q:=s.short51 (gridMarked w.u s ht k) m
  have u:=w.once s hs
  have hit:=markedLevel w.u s ht
  have pos:0< s.m (j+1):=by
    rcases Finset.mem_union.mp hs with b|b
    · exact (w.p.row _).pos s b
    have:=(w.zero _ s b).2.2;omega
  have:=s.step (j+1)
  have:=s.leR (j+1+1)
  omega
theorem boundedBefore {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
    (nz:chooseDial grid v cap (s.P.eval 0)≠0) :
    tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1)) ≤ 3+rRate (j+1) (s.M (j+1)) := by
  obtain ⟨_,⟨z,_⟩|⟨t,u,_⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
  · exact (nz z).elim
  obtain ⟨⟨ht,k,m,_⟩,_⟩:=w.horizon s hs (Nat.succ_pos _) t u
  rw [show j=0 by omega,show 0+1=1 by decide,k,ht]
  decide

end
section
variable (a:Scene v cap h f)

def cell (a:Scene v cap h f) (grid plan:Bool) (j:ℕ) (s:v.Sect cap) :=
  if hj:j≤ cap then
    let x:=fit51 grid s.P
    let H:=s.M 1
    let M:=s.M (j+1)
    (((a.atLevel s (j+1) (by omega) (by omega)).stamp (mode51 x H)
      (billMass plan x H (j+1) M)).bend
      (chooseDial grid v cap (s.P.eval 0)) (billRate x H (j+1) M))
  else empty K

theorem coreCell {j:ℕ} (plan:Bool) (s:v.Sect cap) (hj:j≤ cap) :
    let x:=fit51 grid s.P
    let H:=s.M 1
    let M:=s.M (j+1)
    cell a grid plan j s =
    (((a.atLevel s (j+1) (by omega) (by omega)).stamp (mode51 x H)
      (billMass plan x H (j+1) M)).bend
      (chooseDial grid v cap (s.P.eval 0)) (billRate x H (j+1) M)) := by
  rw [cell,dite_eq_left hj]

theorem ties (p q:Stamp K) (h:p.link q) (c:K[X]) (sz:X^3∣c)
    (le:c≠0→ p.t≤3+p.r) (d:ℕ) : (p.bend c p.t).link (q.bend c d) := by
  by_cases z:c=0
  · subst c
    rw [p.bendZero _ rfl]
    refine ⟨h.step,h.share,?_,h.dw,?_,h.sw⟩
    · simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.dg
    simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.sg
  exact p.bendLink q sz h (le z) d

theorem firstLink (plan:Bool) (s:v.Sect cap) :
    (empty K).link (cell a grid plan 0 s) := by
  rw [coreCell _ _ _ (Nat.zero_le cap)]
  apply Stamp.bendRoot _ (specDial _).1
  apply Patch.root
  rfl
theorem nextLink (plan:Bool) {j:ℕ} (s t:v.Sect cap) (hs:s∈w.all (j+1))
    (key:t.key j=s.key j) :
    (cell a grid plan j t).link (cell a grid plan (j+1) s) := by
  have hj:=w.reachCap s hs
  have d:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp key)
  have e:billRate (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))=
      tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right (w.plainBefore s hs)
  rw [coreCell _ _ _ (by omega : j≤ cap),coreCell _ _ _ hj,firstKey key,firstFit key,firstMode key,d,e,←d]
  refine ties _ _ ?_ _ (specDial _).1 ?_ _
  · exact Patch.attach _ _ a.plane _ _ _ rfl (a.share s t _ key.symm)
  intro z
  have r:=w.boundedBefore s hs z
  rw [←d] at r
  exact r
end
section
variable (a:Scene v cap h f)
def entries (y:K) :=
  (Finset.range (cap+1)).biUnion fun j=>(w.part y j).image (Prod.mk j)

theorem memEntries (y:K) (j:ℕ) (s:v.Sect cap) :
    (j,s)∈w.entries y ↔ s∈w.all j ∧ s.P.eval 0=y := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩:=Finset.mem_biUnion.mp h
    obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp e
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
    exact Finset.mem_filter.mp ht
  intro h
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ.mpr (w.reachCap _ h.1)),
    Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr h,rfl⟩⟩

def prev (plan:Bool) (j:ℕ) (s:v.Sect cap) :=
  match j with
  | 0=>empty K
  | i+1=>if hs:s∈w.all (i+1) then cell a grid plan i (w.before s hs).choose else empty K
def bed (plan:Bool) (y:K) : Garden K (ℕ×v.Sect cap) where
  rows:=w.entries y
  prev:=fun i=>w.prev a plan i.1 i.2
  node:=fun i=>cell a grid plan i.1 i.2
  link:=by
    rintro ⟨j,s⟩ h
    obtain ⟨hs,_⟩:=(w.memEntries y j s).mp h
    cases j with
    | zero=>exact firstLink a plan s
    | succ i=>
      dsimp only
      rw [prev,dite_eq_left hs]
      exact w.nextLink a plan s _ hs (w.before s hs).choose_spec.2
  before:=by
    rintro ⟨j,s⟩ h
    obtain ⟨hs,he⟩:=(w.memEntries y j s).mp h
    cases j with
    | zero=>exact Or.inl rfl
    | succ i=>
      let t:=(w.before s hs).choose
      obtain ⟨ht,k⟩:=(w.before s hs).choose_spec
      right
      exact ⟨(i,t),(w.memEntries _ _ _).mpr ⟨ht,(firstKey k).trans he⟩,by simp [prev,hs,t]⟩
  H:=altered (w.mode y) h (chooseDial grid v cap y)
  sq:=by
    obtain ⟨z,e⟩:=tiltAtSq (w.mode y) h
    refine ⟨z+C (chooseDial grid v cap y),?_⟩
    rw [altered,e,CharTwo.add_sq]

end
end Stands
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
