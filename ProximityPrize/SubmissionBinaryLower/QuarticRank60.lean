import ProximityPrize.SubmissionBinaryLower.QuarticDrop60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51
open Polynomial B6401ContactKerD FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem fourthBound61 (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (no:¬∃F g:BiPoly K,Recovered d h f F g 1300 s)
  (ac:A.natDegree≤248) (bc:B.natDegree≤248)
  (eq:∀y∈s,V(y) B=V(y) A*Z h d y^4):A=0∧B=0:=by
 by_cases an:A=0
 ·refine ⟨an,sep (bc.trans_lt (by omega:248<s.card)) ?_⟩
  intro y hy
  rw[eq _ hy,an,map_zero,zero_mul]
 exact (no (fourthDrop60 N p hn root hm fm an ac bc many dy eq)).elim
include N in
theorem quarticRank60 (p:Plane51 h f) (hn:h≠0)
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:12000<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (P:M→Block K) (q:∀u,(P u).holds h d s)
  (inj:∀u,(P u).mid=0→(P u).e=0→(P u).top=0→u=0)
  (tc:∀u,(P u).cap 124) (pc:∀u,(P u).top.natDegree≤14)
  (topRows:∀w:Finset E,∃t⊆w,t.card≤13∧∀u,(∀y∈t,V(y) (P u).top=0)→
   ∀y∈w,V(y) (P u).top=0)
  (find:∀r:Finset E,r⊆s→ r.card≤13→
    ∃u:M,u≠0∧∀y∈r,V(y) (P u).mid=0):
  ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 by_contra no
 have fr:=fun {A B:BiPoly K}=>fourthBound61 (A:=A) (B:=B) N p hn root hm fm many dy no
 have base (u:M) (un:u≠0):(P u).top≠0:=by
  intro z
  have jj:(P u).mid=0∧(P u).e=0:=by
   refine fr ((tc u).1.trans (by decide)) ((tc u).2.1.trans (by decide)) ?_
   intro y hy
   rw[q u y hy,z,map_zero,zero_mul,add_zero]
  exact un (inj u jj.1 jj.2 z)
 obtain ⟨u,hu,_⟩:=find ∅ (Finset.empty_subset _) (by simp)
 have mn:(P u).mid≠0:=by
  intro z
  apply no
  refine eightDrop61 N p hn root hm fm (base u hu) (tc u).2.2 (tc u).2.1 many dy ?_
  intro y hy
  rw[q u y hy,z,map_zero,zero_mul,zero_add]
 let W:=s.filter (fun y=>V(y) (P u).mid≠0)
 have sz:15≤W.card:=by
  have bound:(s\W).card≤124:=by
   by_contra! z
   apply mn
   refine sep ((tc u).1.trans_lt z) ?_
   intro y hy
   obtain ⟨ys,n⟩:=Finset.mem_sdiff.mp hy
   exact Classical.byContradiction fun h=>n (Finset.mem_filter.mpr ⟨ys,h⟩)
  have:=Finset.card_sdiff_add_card_eq_card (show W⊆s from Finset.filter_subset _ _)
  omega
 obtain ⟨r,rw,rc,rt⟩:=topRows W
 obtain ⟨v,hv,dv⟩:=find r (rw.trans (Finset.filter_subset _ _)) rc
 have cross:(P u).top*(P v).mid-(P v).top*(P u).mid=0:=by
  apply (fr (A:=(P u).top*(P v).mid-(P v).top*(P u).mid)
    (B:=(P u).top*(P v).e-(P v).top*(P u).e)
    (ds (dm (tc u).2.2 (tc v).1) (dm (tc v).2.2 (tc u).1))
    (ds (dm (tc u).2.2 (tc v).2.1) (dm (tc v).2.2 (tc u).2.1)) ?_).1
  intro y hy
  simp only[map_sub,map_mul,q u y hy,q v y hy]
  ring
 apply base v hv
 apply sep (c:=W) ((pc v).trans_lt (by omega))
 apply rt v
 intro y hy
 have a:=congrArg (V(y)) (sub_eq_zero.mp cross)
 rw[map_mul,map_mul,dv y hy,mul_zero] at a
 exact (mul_eq_zero.mp a.symm).resolve_right (Finset.mem_filter.mp (rw hy)).2
