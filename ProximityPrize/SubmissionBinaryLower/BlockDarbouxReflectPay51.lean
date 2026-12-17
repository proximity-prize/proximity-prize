import ProximityPrize.SubmissionBinaryLower.BlockDarbouxCellGarden51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectClip51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Garden
variable {I J:Type} (p:Garden K I) (f:I→ J) (inj:Function.Injective f)
def replace (f:I→ J) (q:I→ Stamp K) (j:J):=
  if h:∃i,f i=j then q h.choose else empty K

include inj in
theorem replaceAt (q:I→ Stamp K) (i:I):replace f q (f i)=q i:=by
  have e:∃a,f a=f i:=⟨i,rfl⟩
  rw [replace,dite_eq_left e,inj e.choose_spec]

def relabel (inj:Function.Injective f):Garden K J where
  rows:=p.rows.image f
  prev:=replace f p.prev
  node:=replace f p.node
  link:=by
    intro x h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    rw [replaceAt f inj,replaceAt f inj]
    exact p.link i hi
  before:=by
    intro x h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    rw [replaceAt f inj]
    rcases p.before i hi with a|⟨j,hj,b⟩
    · exact Or.inl a
    exact Or.inr ⟨f j,Finset.mem_image_of_mem _ hj,(replaceAt f inj _ _).trans b⟩
  H:=p.H
  sq:=p.sq
theorem relabelCost:(p.relabel f inj).cost=p.cost:=by
  simp only [cost,relabel]
  rw [Finset.sum_image inj.injOn]
  simp only [replaceAt f inj]

theorem relabelHit {R:BiPoly K} {y z:E} {m t:ℕ} (a:p.serves R y z m t):
    (p.relabel f inj).serves R y z m t:=by
  obtain ⟨i,hi,a⟩:=a
  refine ⟨f i,Finset.mem_image_of_mem _ hi,?_⟩
  simpa only [relabel,replaceAt f inj] using a
end Garden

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
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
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
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
variable (y:FractionRing K[X])

include N in
theorem shortHit {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
    (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))) (peak:peer grid j s):
    (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
      (chooseDial grid v cap (s.P.eval 0))) d y:=by
  obtain ⟨sz,⟨_,no⟩|⟨t,nt,ht⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
  · exact (no ⟨s,peerNarrow s w.u peak⟩).elim
  have q:=(peerNarrow s w.u peak)
  obtain ⟨hts,eq,jq,_⟩:=peak
  obtain rfl:j=1:=by omega
  have s4:s.M (1+1)=4:=(s.short51 q.2.2.1 q.2.2.2).2.2
  have key:=narrowEq s t _ q nt
  have good:=rebase _ _ 2 5 _ (a.share s t _ key) (a.cover t nt.2.2.1 ht)
  have late:=high.chartOrder good hy
  rw [map_add,show V(y) (C (X*chooseDial grid v cap (s.P.eval 0)))=
    φ (X*chooseDial grid v cap (s.P.eval 0)) from eval₂_C φ y,map_mul] at late
  rw [coreCell _ _ _ (w.reachCap s hs),w.modeAt s hs,hts,eq,s4]
  refine Patch.peakHit N (a.atLevel s (1+1) (by decide) (Nat.succ_le_succ (w.reachCap _ hs))) y
    a.plane (billMass plan true 3 (1+1) 4) dy hy (Scene.axis sz) ?_ late
  change 3=rRate (1+1) (s.M (1+1))
  rw [s4];decide

include N in
theorem cellHit {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
    (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))):
    (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
      (chooseDial grid v cap (s.P.eval 0))) d y:=by
  by_cases peak:peer grid j s
  · exact w.shortHit N a y plan s hs dy hy peak
  have e:billRate (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))=
      tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right peak
  rw [coreCell _ _ _ (w.reachCap s hs),w.modeAt s hs,e]
  obtain ⟨sz,⟨z,_⟩|⟨t,nt,_⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
  · let u:=a.atLevel s (j+1) (by omega) (Nat.succ_le_succ (w.reachCap _ hs))
    let mode:=mode51 (fit51 grid s.P) (s.M 1)
    let pay:=billMass plan (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))
    rw [z,altered,map_zero,zero_pow (by decide:2≠0),add_zero]
    change ((u.stamp mode pay).bend 0 (u.stamp mode pay).t).hit h f (tiltAt mode h) d y
    rw [(u.stamp mode pay).bendZero _ rfl]
    exact Patch.hit N u y a.plane mode pay dy hy
  have jz:j=0:=by
    by_contra! h
    exact peak (w.horizon s hs (Nat.pos_of_ne_zero h) t nt).1
  obtain ⟨key,ft,q,_⟩:=nt
  have eq:t.key 0=s.key 0:=by simp [Curve.Sect.key0,key]
  have first:s.M 1=3:=(firstMode eq).symm.trans q.1
  have hit:fit51 grid s.P=true:=(firstFit eq).symm.trans ft
  refine Patch.shiftedHit N (a.atLevel s (j+1) (by omega) (Nat.succ_le_succ (w.reachCap _ hs))) y
    a.plane (mode51 (fit51 grid s.P) (s.M 1)) (billMass plan (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1)))
    dy hy (Scene.axis sz) ?_
  change tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1))≤3+rRate (j+1) (s.M (j+1))
  rw [jz,show 0+1=1 by decide,first,hit];decide
end
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
def tag (u:ℕ×v.Sect cap):=(u.1,u.2.P)

theorem tagInj:Function.Injective (tag (v:=v) (cap:=cap)):=by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  obtain ⟨rfl,e⟩:=Prod.mk.inj h
  dsimp only at e
  cases s;cases t;dsimp only at e;congr

def rack (plan:Bool):Rack K where
  roots:=w.keys
  bed:=fun y=>(w.bed a plan y).relabel tag tagInj

theorem near {y:E} {p q:K[X]} {i:ℕ} (u:high i (y-φ p)) (e:X^i∣q-p):
    high i (y-φ q):=by
  have v:high i (φ q-φ p):=by
    obtain ⟨r,f⟩:=e
    rw [←map_sub,f,map_mul]
    exact ((high.axis (K:=K) i).mul (high.basic r)).down (by omega)
  simpa only [sub_sub_sub_cancel_right] using u.sub v
theorem matchAt (plan:Bool) (s t:v.Sect cap) (j:ℕ) (u:j≤ cap)
    (key:t.key j=s.key j)
    (last:depth51 (fit51 grid s.P) s.M s.r cap=j+1):
    let k:=cell a grid plan j t
    let x:=fit51 grid s.P
    let r:=rate51 x s.M s.r cap
    k.mass=earned plan x s.r r∧k.t=r:=by
  let x:=fit51 grid s.P
  have eq:t.M (j+1)=s.r:=(t.same s _ ((t.keyeq s j).mp key)).trans
    (by rw [←last];exact (CurveBill.done s x).2.2.1)
  have pay:=terminalPay (grid:=grid) plan s
  dsimp only [rate51] at *
  rw [last] at pay
  rw [coreCell _ _ _ u,firstFit key,firstMode key,eq,pay,last]
  exact ⟨rfl,rfl⟩

include N in
theorem built (S:Finset (v.Sect cap)) (cov:w.cover S):Rack.built (w.rack a) grid a d S:=by
  intro s hs y dy hy hit t u plan
  obtain ⟨j,hj,e,Q,hQ,key⟩:=w.reaches S cov s hs u
  let x:=Q.P.eval 0
  have l:=near (hy.down (show j+1≤8*cap+100 by omega)) (a.share Q s j key)
  have good:=w.cellHit N a y plan Q hQ dy l
  obtain ⟨eq1,eq2⟩:=matchAt (grid:=grid) a plan s Q j hj key e
  refine ⟨x,w.included Q hQ,?_⟩
  refine (w.bed a plan x).relabelHit tag tagInj ?_
  exact ⟨(j,Q),(w.memEntries _ _ _).mpr ⟨hQ,rfl⟩,eq1,eq2,good⟩
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
def cfee (plan hit:Bool) (H j x z:ℕ):ℕ:=
  fee (if j=0 then 0 else billMass plan hit H j x)
      (if j=0 then 0 else billRate hit H j x)
      (if j=0 then 0 else rRate j x)
      (billMass plan hit H (j+1) z) (billRate hit H (j+1) z) (rRate (j+1) z)

def cost (grid plan:Bool) (j:ℕ) (s:v.Sect cap):=
  cfee plan (fit51 grid s.P) (s.M 1) j (s.M j) (s.M (j+1))
def mix (grid:Bool) (j:ℕ) (s:v.Sect cap):=
  145*cost grid false j s+263*cost grid true j s

theorem standard (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all j):
    (w.prev a plan j s).charge (cell a grid plan j s)=cost grid plan j s:=by
  have b:=w.reachCap _ hs
  rw [coreCell _ _ _ b]
  cases j with
  | zero=>rfl
  | succ j=>
    have h:=(w.before s hs).choose_spec
    let t:=(w.before s hs).choose
    have e:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp h.2)
    rw [prev,dite_eq_left hs,coreCell _ _ _ (by omega:j≤ cap),
      firstFit h.2,firstMode h.2,e]
    simp only [Stamp.charge,Stamp.bend,Patch.stamp,Scene.atLevel,cost,cfee,Nat.succ_ne_zero,ite_false]
    rw [e]

theorem bedCost (plan:Bool) (x:K):
    (w.bed a plan x).cost=∑j∈Finset.range (cap+1),∑s∈w.part x j,cost grid plan j s:=by
  have pair:Set.PairwiseDisjoint (↑(Finset.range (cap+1)):Set ℕ)
      (fun j=>(w.part x j).image (Prod.mk j)):=by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro k s t
    obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp s
    obtain ⟨_,_,e⟩:=Finset.mem_image.mp t
    exact ij (Prod.mk.inj e).1.symm
  simp only [Garden.cost,bed,entries]
  rw [Finset.sum_biUnion pair]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_image (fun _ _ _ _ e=>(Prod.mk.inj e).2)]
  exact Finset.sum_congr rfl fun s hs=>w.standard a plan j s (Finset.mem_filter.mp hs).1
theorem rackCost (plan:Bool):
    (w.rack a plan).cost=∑j∈Finset.range (cap+1),∑s∈w.all j,cost grid plan j s:=by
  simp only [Rack.cost,rack,Garden.relabelCost,bedCost]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [part,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_ite_eq,ite_eq_left (w.included s hs)]

theorem costTotal:
    145*(w.rack a false).cost+263*(w.rack a true).cost=
      ∑j∈Finset.range (cap+1),∑s∈w.all j,mix grid j s:=by
  simp only [rackCost,mix,Finset.sum_add_distrib,Finset.mul_sum]

end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
theorem usual (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
    (no4: ¬ (fit51 grid s.P=true∧s.M 1=4∧j=0))
    (notop:¬peer grid (j+1) s):
    cost grid plan (j+1) s=rising plan (fit51 grid s.P)
      (mode51 (fit51 grid s.P) (s.M 1)) (s.M (j+1)) (j+1) (s.m (j+1)):=by
  have v:¬ (fit51 grid s.P=true∧s.M 1=4∧j+1=1):=by
    rintro ⟨x,y,z⟩;exact no4 ⟨x,y,by omega⟩
  have lo:=w.plainBefore s hs
  unfold cost cfee rising billMass billRate
  unfold peer at lo notop
  simp only [Nat.succ_ne_zero,ite_false,v,lo,notop,show j+1+1≠1 by omega,
    and_false,ite_false]
  rw [s.step (j+1)]

theorem ordinary (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
    (no4: ¬ (fit51 grid s.P=true∧s.M 1=4∧j=0))
    (notop:¬peer grid (j+1) s):
    mix grid (j+1) s≤58752*(s.m (j+1))^2:=by
  rw [mix,w.usual false j s hs no4 notop,w.usual true j s hs no4 notop]
  have pos:0< s.m (j+1):=by
    rcases Finset.mem_union.mp hs with x|x
    · exact (w.p.row _).pos s x
    obtain ⟨_,u,k⟩:=w.zero _ s x
    have e:=markedLevel w.u s u
    exact (no4 ⟨u,by omega,by omega⟩).elim
  exact extraPrice _ _ _ _ _ (CurveBill.live s j (w.once s hs)) pos (s.upper51 w.p.hp _)

theorem second (s:v.Sect cap) (hs:s∈w.all 1)
    (ht:fit51 grid s.P=true) (eq:s.M 1=3):
    mix grid 1 s≤48960*(s.m 1)^2:=by
  have lp:0< s.m 1:=by
    rcases Finset.mem_union.mp hs with x|x
    · exact (w.p.row _).pos s x
    have:=w.zero _ s x
    have:=markedLevel w.u s ht;omega
  have hi:=(gridMarked w.u s ht eq).bds.2.2
  have st:=s.step 1
  unfold mix cost
  rw [ht,eq,←st,eq]
  rcases (show s.m 1=1∨s.m 1=2 by omega) with u|u <;> rw [u]<;> decide +kernel

end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
def budget (j:ℕ) (s:v.Sect cap):=9792*(pay51 1 j*(s.m j)^2)

def hitSet (j:ℕ):=(w.all j).filter (fun s=>fit51 grid s.P=true)

theorem lowFirst (x:ℕ) (le:x≤5):
    145*cfee false false x 0 0 x+263*cfee true false x 0 0 x≤48960*x^2:=by
  interval_cases x <;> decide +kernel

theorem hitFirst (x:ℕ) (le:x≤5) (k:x≠3) (v:x≠4) (off:Bool):
    145*cfee false true x 0 0 x+263*cfee true true x 0 0 x≤
      48960*x^2+408*bounty true x off:=by
  interval_cases x <;> cases off<;> first|contradiction|decide +kernel

include w in
theorem early (s:v.Sect cap) (miss:fit51 grid s.P=false):
    mix grid 0 s≤ budget 0 s:=by
  have h:=s.le_first w.p.hp
  rw [Curve.Sect.m,s.zero,Nat.sub_zero] at h
  simp only [mix,cost,budget,miss,s.zero,Curve.Sect.m,Nat.sub_zero]
  rw [show 0+1=1 by decide]
  have z:=lowFirst (s.M 1) h
  rw [show pay51 1 0=5 from rfl]
  omega

theorem late {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
    (ok:fit51 grid s.P=false∨j≠0∨(n≠3∧n≠4)):
    mix grid (j+1) s≤ budget (j+1) s:=by
  have v: ¬ (fit51 grid s.P=true∧s.M 1=4∧j=0):=by
    rintro ⟨ft,eq,rfl⟩
    have e:=markedLevel w.u s ft
    rcases ok with a|a|a <;> first|contradiction|omega|simp_all
  have h: ¬peer grid (j+1) s:=by
    rintro ⟨ft,eq,k,_⟩
    have e:=markedLevel w.u s ft
    rcases ok with a|a|a <;> first|omega|simp_all
  rw [budget,show pay51 1 (j+1)=6 by unfold pay51;split_ifs<;> omega]
  have:=w.ordinary j s hs v h
  omega

theorem rowBound (j:ℕ):
    (∑s∈w.all j,mix grid j s)+(∑s∈w.hitSet j,budget j s)≤
    (∑s∈w.all j,budget j s)+(∑s∈w.hitSet j,mix grid j s):=by
  simp only [hitSet,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  cases e:fit51 grid s.P
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    cases j with
    | zero=>exact w.early s e
    | succ i=>exact w.late s hs (Or.inl e)
  simp only [ite_true,add_comm];exact le_rfl

theorem rowDeep (j:ℕ):
    (∑s∈w.all (j+2),mix grid (j+2) s) ≤ ∑s∈w.all (j+2),budget (j+2) s:=by
  exact Finset.sum_le_sum (fun s hs=>w.late s hs (Or.inr (Or.inl (by omega))))
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
def premiumCost (j:ℕ):= ∑s∈w.hitSet j,mix grid j s
def premiumBase (j:ℕ):= ∑s∈w.hitSet j,budget j s
def gross:=9792*(∑j∈Finset.range cap,pay51 1 j*∑s∈w.p.S j,(s.m j)^2)

theorem finalEnd:w.all (cap+1)=∅ :=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  have:=w.reachCap _ hs;omega

theorem atEnd:w.p.S cap=∅ :=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  have h:=CurveBill.live s cap ((w.p.row cap).pos s hs)
  have:=s.leR (cap+1)
  have:=s.rc;omega

theorem budgetAll (j:ℕ):
    (∑s∈w.all j,budget j s)=9792*(pay51 1 j*∑s∈w.p.S j,(s.m j)^2):=by
  rw [all,Finset.sum_union (w.disj j),Finset.sum_eq_zero (s:=w.added j)
    (fun s h=>by simp [budget,(w.zero _ s h).1]),add_zero]
  simp only [budget,Finset.mul_sum]
theorem grossAll:
    (∑j∈Finset.range (cap+1+1),∑s∈w.all j,budget j s)=w.gross:=by
  rw [Finset.sum_range_succ,w.finalEnd,Finset.sum_empty,add_zero]
  rw [Finset.sum_range_succ,w.budgetAll cap,w.atEnd,Finset.sum_empty,mul_zero,mul_zero,add_zero]
  simp only [w.budgetAll,gross,Finset.mul_sum]

theorem paidAll:
    (∑j∈Finset.range (cap+1+1),∑s∈w.all j,mix grid j s)=
      145*(w.rack a false).cost+263*(w.rack a true).cost:=by
  rw [Finset.sum_range_succ,w.finalEnd,Finset.sum_empty,add_zero,w.costTotal a]

theorem compare:
    145*(w.rack a false).cost+263*(w.rack a true).cost+w.premiumBase 0+w.premiumBase 1 ≤
       w.gross+w.premiumCost 0+w.premiumCost 1:=by
  rw [←w.paidAll a,←w.grossAll,Finset.sum_range_succ',Finset.sum_range_succ',
    Finset.sum_range_succ',Finset.sum_range_succ']
  have h:=Finset.sum_le_sum (s:=Finset.range cap) fun j _=>w.rowDeep j
  have b:=w.rowBound 0
  have c:=w.rowBound 1
  unfold premiumBase premiumCost
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
theorem firstSolo (s:v.Sect cap) (hs:s∈w.hitSet 0):w.hitSet 0={s}:=by
  ext t;rw [Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
    obtain ⟨sa,sk⟩:=Finset.mem_filter.mp hs
    apply w.unique 0 ta sa
    simp only [fit51,Bool.and_eq_true,decide_eq_true_eq] at tk sk
    simp [Curve.Sect.key0,tk.2,sk.2]
  exact fun h=>h.symm ▸ hs

theorem noHit (e:w.hitSet 0=∅):
    w.premiumCost 0=0∧w.premiumCost 1=0:=by
  have b:w.hitSet 1=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    obtain ⟨u,h⟩:=Finset.mem_filter.mp hs
    obtain ⟨t,ht,key⟩:=w.before s u
    have r:t∈w.hitSet 0:=Finset.mem_filter.mpr ⟨ht,(firstFit key).trans h⟩
    simp [e] at r
  simp [premiumCost,e,b]
theorem firstStatus (s:v.Sect cap) (hs:s∈w.hitSet 0):
    grid=true∧s.P.eval 0=0∧s.M 1=n∧n≤5:=by
  have v:=(Finset.mem_filter.mp hs).2
  have eq:=markedLevel w.u s v
  simp only [fit51,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨v.1,v.2,eq,(w.u.2.2.2 v.1).1.top⟩

theorem lit (s:v.Sect cap) (hs:s∈w.hitSet 0):
    w.premiumCost 0=145*cfee false true n 0 0 n+263*cfee true true n 0 0 n ∧
    w.premiumBase 0=48960*n^2:=by
  have v:=(Finset.mem_filter.mp hs).2
  have eq:=markedLevel w.u s v
  simp only [premiumCost,premiumBase,w.firstSolo s hs,Finset.sum_singleton,mix,cost,budget,
    v,show 0+1=1 by decide,eq,s.zero,show pay51 1 0=5 from rfl,Curve.Sect.m,Nat.sub_zero]
  constructor <;> first|trivial|ring

def balanced:=
  w.gross+w.premiumCost 0+w.premiumCost 1 ≤
   408*(bounty grid n off+120*(resultant v.f v.h 5 4).rootMultiplicity 0)+w.premiumBase 0+w.premiumBase 1

theorem plain
    (b:w.gross≤48960*(resultant v.f v.h 5 4).rootMultiplicity 0)
    (s:v.Sect cap) (hs:s∈w.hitSet 0) (n3:n≠3) (n4:n≠4):w.balanced:=by
  obtain ⟨ft,_,_,le⟩:=w.firstStatus s hs
  obtain ⟨fst0,fst1⟩:=w.lit s hs
  have hc:=hitFirst n le n3 n4 off
  have sec:w.premiumCost 1≤ w.premiumBase 1:=by
    exact Finset.sum_le_sum (fun t ht=>w.late (j:=0) t (Finset.mem_filter.mp ht).1
      (Or.inr (Or.inr ⟨n3,n4⟩)))
  unfold balanced
  subst grid
  omega
end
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
set_option maxHeartbeats 180000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')

def paidUp (P:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (S T:ℕ):=
   P.pays h f d y S T∨(S=0∧high 0 y)

omit [CharP K 2] in
theorem easy {y:E} (hy:high 0 y) (p l r:BiPoly K):high 0 (V(y) p+V(y) l*V(y) r):=by
   have u:=high.ev hy p
   have v:=high.ev hy l
   have z:=high.ev hy r
   have a:=high.mul v z
   exact high.add u a

omit [FiniteDimensional K M] in
include N in
theorem zeroOrders (F:Box K M) (u:M) (h f:BiPoly K) {y:E} (hy:high 0 y) (T:ℕ):
    orders44 F h f d u y 0 T:=by
   have r (j:Fin 4):high 0 (row F u y (V(y) (R51 h f)) j):=by
     unfold row
     have e:=easy hy (F j 0 u) (F j 1 u) (R51 h f)
     exact e
   have z:high 0 (value51 h f d y):=by
     unfold value51
     have e:=(((hy.ev h).pow 3).mul (hy.reg2 N)).add (hy.ev (S51 h f))
     exact e
   intro i
   simp only [Nat.zero_sub,mul_zero]
   have a1:=high.mul (r 1) z
   have a2:=high.mul (r 2) (high.pow z 2)
   have a3:=high.mul (r 3) (high.pow z 3)
   have a4:=high.mul (r 3) (high.pow z 2)
   have a5:=high.mul (r 3) z
   have b1:=high.add (r 0) a1
   have b2:=high.add b1 a2
   have b3:=high.add b2 a3
   have b4:=high.add (r 1) a4
   have b5:=high.add (r 2) a5
   fin_cases i
   · exact b3
   · exact b4
   · exact b5

include N a in
theorem reserveUp [IsAlgClosed K] (P:Rack K) (h f:BiPoly K) (r m:K[X]):
    Budget K P.cost (fun u=>∀(y:E) (S T:ℕ),paidUp P h f d y S T→
      orders44 (upper q w H z δ r m h f) h f d u y S T):=by
   have b:=Budget.all P.roots (fun i _=>(P.bed i).reserve
       (upper q w H z δ r m h f) (a.pure _ _ _ _) (R51 h f))
   refine b.map ?_
   intro u hu y S T hp
   rcases hp with ⟨i,hi,c⟩|⟨rfl,hy⟩
   · exact hu i hi y (value51 h f d y) S T c
   · exact zeroOrders N _ _ _ _ hy _
#print axioms reserveUp

end Mirror51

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
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace Mirror51
open Move51
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => liftRat K L
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}

variable [IsAlgClosed L] [IsGalois K L]
variable {q:Layout} {w H b z δ:ℕ} {r m B:K[X]} {h f:BiPoly K} {h' f':BiPoly L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')

def earns44 (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
     (r B:K[X]) (dL:Hasse EL) (y:E) (w D z δ S T:ℕ):=
   ∃ c A F C G:ℕ,B.natDegree+c=D ∧
     P.provided h f r dL y A F∧paidUp R h' f' dL (revTag w (σ y)) C G ∧
     S+5*δ+z+2≤A+C+49*c∧F+G≤ T

def work44 (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
     (r m:K[X]) (dL:Hasse EL) (q:Layout) (w H z δ:ℕ) (u:q.space L):=
   (∀i∈P.rows,P.collects q (μ r) (μ m) (h.map μ) (f.map μ) dL i u) ∧
     (∀(x:EL) (S T:ℕ),paidUp R h' f' dL x S T→
       orders44 (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u x S T)

include NL a v in
theorem reserve44' (P:Planting L I J) (R:Rack L) (r m:K[X]):
    Budget L (P.cost+R.cost) (work44 P R h f h' f' r m dL q w H z δ):=
    (P.reserve q (μ r) (μ m) (h.map μ) (f.map μ) v.pl dL).add
      (reserveUp NL a R h' f' (μ r) (μ m))

include N NL a v in
theorem pay44 (P:Planting L I J) (R:Rack L) {k j S T:ℕ} (kp:0< k) (jp:0< j)
   (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
    (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
    (dy:equiv44 h f y dL) (st:2*T≤ S)
    (p₀:2*q.L+12*q.D<2*S)
    (p₁:2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+(S-2*T))+2*(q.W+3*q.D))
    (ok:earns44 P R h f h' f' r B dL y w q.D z δ S T)
    (U:Submodule L (q.space L)) (all:∀u∈U,work44 P R h f h' f' r m dL q w H z δ u):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   obtain ⟨c,X₀,Y₀,X₁,Y₁,bd,⟨B',fee,sc⟩,up,lower,cap⟩:=ok
   obtain ⟨A₀,n₀,c₀,d₀,v₀⟩:=B'.realize fee 0
   obtain ⟨A₁,n₁,c₁,d₁,v₁⟩:=B'.realize fee 1
   obtain ⟨A₂,n₂,c₂,d₂,v₂⟩:=B'.realize fee 2
   refine clipTall N NL a v kp jp tt md rn bn rd bd dy n₀ n₁ n₂ c₀ c₁ c₂
        (S:=X₁) (T:=Y₁) ?_ ?_ ?_ U ?_ (fun u hu=>(all u hu).2 _ _ _ up)
   · norm_num [tilt44,cut44];omega
   · norm_num [tilt44,cut44];omega
   · norm_num [tilt44,cut44];omega
   intro u hu
   have e (x:L) (hx:x∈B'.sites):=P.yield51 NL q (μ r) (μ m) (h.map μ) (f.map μ)
        x u (all _ hu).1 (σ y) _ _ (sc x hx)
   refine ⟨v₀ _ ?_,v₁ _ ?_,v₂ _ ?_⟩
   · intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
   · intro x hx;simpa only [Bill.scale,one_mul] using (e x hx).2.1
   · exact fun x hx=>(e x hx).2.2
include N NL a v in
theorem payPole44 (P:Planting L I J) (R:Rack L) {k j S T:ℕ} (kp:0< k) (jp:0< j)
    (t:K[X]) (g:ℕ) (tn:t≠0) (tb:t∣B)
   (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
    (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
    (dy:equiv44 h f y dL) (st:2*T≤ S)
    (p₀:2*q.L+12*q.D<2*(S+g*t.natDegree))
    (p₁:2*q.L+12*q.D<2*(k+(S+g*t.natDegree-T))+q.W+3*q.D)
    (p₂:2*q.L+12*q.D<2*(j+(S+g*t.natDegree-2*T))+2*(q.W+3*q.D))
    (ok:earns44 P R h f h' f' (r*t) B dL y w q.D z δ S T)
    (U:Submodule L (q.space L)) (all:∀u∈U,work44 P R h f h' f' r m dL q w H z δ u)
    (cols:∀u∈U,q.poleColumns (μ t) g u):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   obtain ⟨c,X₀,Y₀,X₁,Y₁,bd,⟨B',fee,sc⟩,up,lower,cap⟩:=ok
   obtain ⟨A₀,n₀,c₀,d₀,v₀⟩:=B'.realize fee 0
   obtain ⟨A₁,n₁,c₁,d₁,v₁⟩:=B'.realize fee 1
   obtain ⟨A₂,n₂,c₂,d₂,v₂⟩:=B'.realize fee 2
   have gn:=pow_ne_zero g tn
   refine clipTallConstraints N NL a v kp jp md rn bn rd bd dy
        (mul_ne_zero n₁ gn) (mul_ne_zero n₂ gn) (T₀:=A₀*t^g)
        (S:=X₁) (T:=Y₁) ?_ ?_ ?_ U ?_ (fun u hu=>(all u hu).2 _ _ _ up)
   · rw [natDegree_mul n₀ gn,natDegree_pow]
     norm_num [tilt44,cut44];omega
   · rw [natDegree_mul n₁ gn,natDegree_pow]
     norm_num [tilt44,cut44];omega
   · rw [natDegree_mul n₂ gn,natDegree_pow]
     norm_num [tilt44,cut44];omega
   intro u hu
   obtain ⟨tl⟩:=tt.extend51 N NL
   have p:=Layout.poleConstraints tl (map_dvd μ tb) u (cols u hu)
   have finite:q.impact (h.map μ) (f.map μ) (μ r) (μ m) (μ A₀) (μ A₁) (μ A₂)
       (σ y) (value51 (h.map μ) (f.map μ) dL (σ y)) u:=by
     have e (x:L) (hx:x∈B'.sites):=P.yield51 NL q (μ r) (μ m) (h.map μ) (f.map μ)
          x u (all _ hu).1 (σ y) _ _ (sc x hx)
     refine ⟨v₀ _ ?_,v₁ _ ?_,v₂ _ ?_⟩
     · intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
     · intro x hx;simpa only [Bill.scale,one_mul] using (e x hx).2.1
     · exact fun x hx=>(e x hx).2.2
   have c:=Layout.constrain tl (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero n₁)
     (Polynomial.map_ne_zero n₂) (c₀.of_mul_right_left.map μ)
     (c₁.of_mul_right_left.map μ) (c₂.of_mul_right_left.map μ) u finite
   simp only [map_mul,map_pow]
   exact ⟨c.1.combineFactors p.1 (Polynomial.map_ne_zero rn) (c₀.of_mul_right_right.map μ).pow_right,
       c.2.1.combineFactors p.2.1 (Polynomial.map_ne_zero rn) (c₁.of_mul_right_right.map μ).pow_right,
       c.2.2.combineFactors p.2.2 (Polynomial.map_ne_zero rn) (c₂.of_mul_right_right.map μ).pow_right⟩
#print axioms pay44

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
