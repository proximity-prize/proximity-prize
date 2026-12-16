import ProximityPrize.SubmissionBinaryLower.FourthJetHead49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B:ℕ} {j:ℕ}
structure Layer (g:Curve L) (B j:ℕ) where
  S:Finset (g.Sect B)
  pos:∀s∈S,0< s.m j
  inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑S
  cover:∀s:g.Sect B,0< s.m j→∃t∈S,t.key j=s.key j
namespace Layer
variable (p:Layer g B j)
def children (j:ℕ) (S:Finset (g.Sect B)) (a:g.Sect B):= S.filter (fun s=>s.key j=a.key j)

theorem sibling (S:Finset (g.Sect B))
    (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
    {s t:g.Sect B} (hs:s∈children j S a) (ht:t∈children j S a) (ne:s≠t) :
    Exact (s.P+t.P) (j+1):=by
  obtain ⟨sm,se⟩:=Finset.mem_filter.mp hs
  obtain ⟨tm,te⟩:=Finset.mem_filter.mp ht
  exact ⟨(s.keyeq t j).mp (se.trans te.symm), fun h=>ne (inj sm tm ((s.keyeq t _).mpr h))⟩

theorem childBound (S:Finset (g.Sect B))
    (pos:∀s∈S,0< s.m (j+1))
    (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B) :
    (∑s∈children j S a,s.m (j+1))≤ a.m j:=by
  let A:=children j S a
  change (∑s∈A,s.m (j+1))≤_
  by_cases q:A.Nonempty
  · obtain ⟨s,hs⟩:=q
    have act (t:g.Sect B) (ht:t∈A) := pos t (Finset.mem_of_mem_filter t ht)
    have h:s.m j=a.m j := s.same_m a (Finset.mem_filter.mp hs).2
    rw [←h]
    by_cases v:∃t∈A,s≠t
    · obtain ⟨t,ht,st⟩:=v
      have ex:=sibling S inj a hs ht st
      have pair:A={s,t}:=by
        ext u
        simp only [Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro hu
          by_contra! e
          exact s.two t (Nat.succ_pos j) ex (act s hs) (act t ht) u
            (sibling S inj a hs hu e.1.symm) (sibling S inj a ht hu e.2.symm) (act u hu)
        rintro (rfl|rfl) <;> assumption
      rw [pair,Finset.sum_pair st]
      simpa using s.fork t (Nat.succ_pos j) ex (act s hs) (act t ht)
    push_neg at v
    have one:A={s}:=by
      ext t;rw [Finset.mem_singleton]
      exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
    rw [one,Finset.sum_singleton]
    simpa using s.conc (j+1) (Nat.succ_pos j)
  simp [Finset.not_nonempty_iff_eq_empty.mp q]

theorem group {M:Type*} [AddCommMonoid M] (S:Finset (g.Sect B))
    (pos:∀s∈S,0< s.m (j+1)) (F:g.Sect B→ M) :
    (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s := by
  have H:Set.MapsTo (fun s:g.Sect B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
    intro s hs
    have ms:=s.conc (j+1) (Nat.succ_pos j)
    simp only [Nat.succ_sub_one] at ms
    exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (pos s hs) ms))
  have a:=Finset.sum_fiberwise_of_maps_to H F
  rw [Finset.sum_image p.inj] at a
  exact a

theorem next_bound (S:Finset (g.Sect B)) (pos:∀s∈S,0< s.m (j+1))
    (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) :
    (∑s∈S,s.m (j+1))≤∑a∈p.S,a.m j := by
  rw [←p.group S pos]
  exact Finset.sum_le_sum (fun a _=>childBound S pos inj a)

theorem build (cap:∀S:Finset (g.Sect B),(∀s∈S,0< s.m j)→
    Set.InjOn (fun s:g.Sect B=>s.key j) ↑S→(∑s∈S,s.m j)≤5) :
    ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
  let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.Sect B),(∀s∈S,0< s.m j)∧
    Set.InjOn (fun s:g.Sect B=>s.key j) ↑S ∧ S.card=n)
  have ex:A.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
    simp
  obtain ⟨n,hn,hi⟩:=Finset.exists_max_image A id ex
  obtain ⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn
  refine ⟨⟨S,pos,inj,?_⟩,cap S pos inj⟩
  intro s hs
  by_contra! h
  have fresh:s∉S:=fun sm=>h s sm rfl
  have jp:∀t∈insert s S,0< t.m j:=by
    intro t ht;rcases Finset.mem_insert.mp ht with rfl|tm
    · exact hs
    exact pos _ tm
  have ji:Set.InjOn (fun t:g.Sect B=>t.key j) ↑(insert s S):=by
    intro a ha b hb k
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · rfl
    · exact False.elim (h b hb' k.symm)
    · exact False.elim (h a ha' k)
    · exact inj ha' hb' k
  have le:(insert s S).card≤5:=by
    apply le_trans _ (cap _ jp ji)
    simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
      (g:=fun t=>t.m j) (fun t ht=>jp t ht)
  have upper:(insert s S).card≤ S.card:=hi (insert s S).card (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),_,jp,ji,rfl⟩)
  rw [Finset.card_insert_of_notMem fresh] at upper
  omega

theorem exists_layer (g:Curve L) (hp:g.Prim) (B j:ℕ) :
    ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
  induction j with
  | zero=> exact build (fun S _ inj=>(Sect.head_sum hp S inj).trans (by unfold firstCap;split_ifs<;> decide))
  | succ j ih=>
    obtain ⟨p,hp⟩:=ih
    exact build (fun S pos inj=>(p.next_bound S pos inj).trans hp)
end Layer
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
