import ProximityPrize.SubmissionBinaryLower.QuarticDrop60
set_option Elab.async false
set_option maxHeartbeats 3200000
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
theorem squareBound60 (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0→∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:10648<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (no:¬∃F g:BiPoly K,Recovered d h f F g 1300 s)
  (ac:A.natDegree≤248) (bc:B.natDegree≤248)
  (eq:∀y∈s,V(y) B=V(y) A*Z h d y^2):A=0∧B=0:=by
 by_cases an:A=0
 ·refine ⟨an,sep (bc.trans_lt (by omega:248<s.card)) ?_⟩
  intro y hy
  rw[eq _ hy,an,map_zero,zero_mul]
 obtain ⟨C,F,n,c,f,q⟩:=squareDrop N p hn root hm fm an ac bc s (by omega) dy eq
 exact (no (recover N p hn root hm fm C F n (c.trans (by decide:_≤1285))
   (f.trans (by decide)) s (by omega) dy q)).elim
include N in
theorem quarticRank60 (p:Plane51 h f) (hn:h≠0)
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (many:10648<s.card) (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (P:M→Block K) (q:∀u,(P u).holds h d s)
  (inj:∀u,(P u).a=0→(P u).b=0→(P u).c=0→(P u).e=0→(P u).top=0→u=0)
  (tc:∀u,(P u).cap 124) (pc:∀u,(P u).top.natDegree≤66)
  (topRows:∀w:Finset E,∃t⊆w,t.card≤65∧∀u,(∀y∈t,V(y) (P u).top=0)→
   ∀y∈w,V(y) (P u).top=0)
  (find:∀r:Finset E,r⊆s→ r.card≤65→
    ∃u:M,u≠0∧(∀y∈s,(P u).d₁ h d y=0)∧∀y∈r,(P u).d₂ h d y=0):
  ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 by_contra no
 have sq:=fun {A B:BiPoly K}=>squareBound60 (A:=A) (B:=B) N p hn root hm fm many dy no
 let even (u:M):=u≠0∧(∀y∈s,(P u).d₁ h d y=0)
 have odd (u:M) (e:even u):
     (P u).a=0∧(P u).c=0:=
   sq ((tc u).1.trans (by decide)) ((tc u).2.2.1.trans (by decide)) fun y hy=>
    CharTwo.add_eq_zero.mp (e.2 y hy)
 have res (u:M) (e:even u) (y:E) (hy:y∈s):
    V(y) (P u).e=V(y) (P u).b*Z h d y^2+V(y) (P u).top*Z h d y^4:=by
  rw[q u y hy,(odd u e).1,(odd u e).2,map_zero,zero_mul,zero_mul,zero_add,add_zero]
 have base (u:M) (e:even u):(P u).top≠0:=by
  intro z
  have jj:(P u).b=0∧(P u).e=0:=by
   refine sq ((tc u).2.1.trans (by decide)) ((tc u).2.2.2.1.trans (by decide)) ?_
   intro y hy
   rw[res u e y hy,z,map_zero,zero_mul,add_zero]
  exact e.1 (inj u (odd u e).1 jj.1 (odd u e).2 jj.2 z)
 obtain ⟨u,hu,ku,_⟩:=find ∅ (Finset.empty_subset _) (by simp)
 have eu:even u:=⟨hu,ku⟩
 have bn:(P u).b≠0:=by
  intro z
  apply no
  refine fourthDrop60 N p hn root hm fm (base u eu) (tc u).2.2.2.2 (tc u).2.2.2.1 many dy ?_
  intro y hy
  rw[res u eu y hy,z,map_zero,zero_mul,zero_add]
 let W:=s.filter (fun y=>V(y) (P u).b≠0)
 have sz:67≤W.card:=by
  have bound:(s\W).card≤124:=by
   by_contra! z
   apply bn
   refine sep ((tc u).2.1.trans_lt z) ?_
   intro y hy
   obtain ⟨ys,n⟩:=Finset.mem_sdiff.mp hy
   exact Classical.byContradiction fun h=>n (Finset.mem_filter.mpr ⟨ys,h⟩)
  have:=Finset.card_sdiff_add_card_eq_card (show W⊆s from Finset.filter_subset _ _)
  omega
 obtain ⟨r,rw,rc,rt⟩:=topRows W
 obtain ⟨v,hv,kv,dv⟩:=find r (rw.trans (Finset.filter_subset _ _)) rc
 have ev:even v:=⟨hv,kv⟩
 have cross:(P u).top*(P v).b-(P v).top*(P u).b=0:=by
  apply (sq (A:=(P u).top*(P v).b-(P v).top*(P u).b)
    (B:=(P u).top*(P v).e-(P v).top*(P u).e)
    (ds (dm (tc u).2.2.2.2 (tc v).2.1) (dm (tc v).2.2.2.2 (tc u).2.1))
    (ds (dm (tc u).2.2.2.2 (tc v).2.2.2.1) (dm (tc v).2.2.2.2 (tc u).2.2.2.1)) ?_).1
  intro y hy
  simp only[map_sub,map_mul,res u eu y hy,res v ev y hy]
  ring
 apply base v ev
 apply sep (c:=W) ((pc v).trans_lt (by omega))
 apply rt v
 intro y hy
 have a:=congrArg (V(y)) (sub_eq_zero.mp cross)
 have b:=dv y hy
 rw[Block.d₂,(odd v ev).1,map_zero,zero_mul,add_zero] at b
 rw[map_mul,map_mul,b,mul_zero] at a
 exact (mul_eq_zero.mp a.symm).resolve_right (Finset.mem_filter.mp (rw hy)).2
