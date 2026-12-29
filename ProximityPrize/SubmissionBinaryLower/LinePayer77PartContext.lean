import ProximityPrize.SubmissionBinaryLower.LinePayer77PartPin
set_option Elab.async false
set_option linter.all false
noncomputable section
section PoleLines77
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" =>AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" =>N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K-> K}
open ucD.uc3.udI.Pole77
open Line77
variable (x : Pin f w g P Az) (hq : q=1 ∨ q=2) (ch : Chosen u g B)
 (all : ∀ a ∈ W,u.Admit B g a) (sz:6 ≤ W.card) {s:ℕ}
 (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (book:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros77 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real : ∀ a ∈ E,ρ a ∈ H/\u.umI A R a (ρ a)) (sub:E ⊆ W)
 (avoid : ∀ a ∈ E,∀ o ∈ book.uks M,zmap o (p.r a)≠0)
 (clear : ∀ a ∈ E,∀ i ∈ zeros77 g,¬ u.obstruction77 x i a)
include graph hq ch all sz in
theorem facts77 (ha:a ∈ W) (hi:i ∈ H) (e:u.umI A R a i) :
 let D:=(x.d u.z u.hz.mem).D
 (udl.gap u a).natDegree+(R i).natDegree=(p.r u.z).natDegree/\
 1476740<=Ledger.good D A R v.t i (zeros77 g)+udl.mass g Az a+ucL D v.t/\
 udl.mass g Az a<=D.n0:=by
 let d:=x.d u.z u.hz.mem
 refine ⟨?_,?_,?_⟩
 ·obtain ⟨mem,d0,na,ra⟩:=e
  exact Pole77.degree (u.good a mem).rn na ra (graph.cop _ hi) (u.same a mem)
 ·have fit:=u.uxw x hq ch all sz a ha
  exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.match77 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
 rw [<- zeroCount77 d]
 exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
include graph hq ch all sz real sub avoid clear in
theorem path77 :
 PathData (x.d u.z u.hz.mem).D (p.r u.z) v.t (excess v u.z) (zeros77 g) book.d M
  u₀ u₁ q E P ρ (fun a => (Az a).filter fun i => g.k i=0)
  (fun a => (udl.gap u a).map μ) (u.motion77 hq):=by
 let d:=x.d u.z u.hz.mem
 refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_,?_,?_⟩
 ·intro box bw a ha
  have ad:=all _ (sub ha)
  rw [<- (x.d a ad.good.mem).message,<- x.msg a ad.good.mem]
  exact ⟨natDegree_map_le.trans (w.pd _ ad.good.mem),u.cut77 hq box bw ad⟩
 ·exact fun a ha o ho => u.coprime77 a o (avoid a ha o ho)
 obtain ⟨f₁,f₂,pm,across⟩:=u.u5D x hq ch all sz book real avoid
 refine ⟨f₁,f₂,pm,?_⟩
 intro a ha
 have ad:=all _ (sub ha)
 obtain ⟨hi,ex⟩:=real _ ha
 let T:=(Az a).filter fun i => g.k i=0
 have st:T ⊆ zeros77 g:=fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 rw [<- (x.d a ad.good.mem).message,<- x.msg a ad.good.mem]
 refine ⟨across a ha,st,?_,?_⟩
 ·intro i h
  refine ⟨?_,u.zeroScore77 x graph book ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
  rw [d.orders]
  exact (Finset.mem_filter.mp h).2
 intro i h
 apply u14
 apply u.uuh x ad.mem
 rcases Finset.mem_union.mp h with l|l
 ·exact (Finset.mem_filter.mp l).1
 exact u.pilot77 x hq ad sz i l
include graph hq ch all sz real sub avoid clear ground in
theorem pay77 {plan:Plan} (valid:plan.Valid) (big:1000000000<=E.card)
 (paid : ∀ a ∈ E,Bought plan (x.d u.z u.hz.mem).D A R (p.r u.z) v.t (excess v u.z)
  (zeros77 g) book.d M (ρ a) (udl.mass g Az a) (udl.gap u a).natDegree) :
 FamilyPayment u₀ u₁ q E P Az (0x3f8f6dbbef4a0000*q):=by
 let d:=x.d u.z u.hz.mem
 have lim:=x.kcap u.z u.hz.mem
 have lo : ∀ i ∈ zeros77 g,d.D.k i=0:=by
  intro i hi
  rw [d.orders]
  exact (Finset.mem_filter.mp hi).2
 have key:=makeMarks lim lo book.mark book.mark13
 have zeros : ∀ i,d.D.k i=0->i ∈ zeros77 g:=by
  intro i hi
  rw [d.orders] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
 apply gate77 valid graph ground lim key book.dry zeros (zeroCount77 d) hq big
  (fun a ha => (real a ha).1) (u.path77 x hq ch all sz graph book real sub avoid clear)
 intro a ha
 rw [natDegree_map]
 exact paid _ ha
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end PoleLines77
end
