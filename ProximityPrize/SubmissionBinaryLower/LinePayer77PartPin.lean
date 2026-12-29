import ProximityPrize.SubmissionBinaryLower.LineH73
import ProximityPrize.SubmissionBinaryLower.LinePayer77PartAccount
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
section
theorem avoidUnique77 {α:Type} (T:Finset α) (P:α->K->Prop)
 (h:∀i∈T,∀a b,P i a->P i b->a=b):
 ∃F:Finset K,F.card<=T.card/\∀a∉F,∀i∈T,¬P i a:=by
 let w (i:α):K:=if e:∃a,P i a then e.choose else 0
 refine ⟨T.image w,Finset.card_image_le,?_⟩
 intro a ha i hi p
 have e:∃a,P i a:=⟨a,p⟩
 exact ha (Finset.mem_image.mpr ⟨i,hi,h i hi _ _ (by simpa only [w,dif_pos e] using e.choose_spec) p⟩)
theorem avoidUnion77 {α:Type} (T:Finset α) (P:α->K->Prop) (n:ℕ)
 (h:∀i∈T,∃F:Finset K,F.card<=n/\∀a∉F,¬P i a):
 ∃F:Finset K,F.card<=T.card*n/\∀a∉F,∀i∈T,¬P i a:=by
 choose! F small ok using h
 refine ⟨T.biUnion F,Finset.card_biUnion_le.trans ?_,?_⟩
 ·exact (Finset.sum_le_sum small).trans (by rw[Finset.sum_const,smul_eq_mul])
 intro a ha i hi
 exact ok i hi a (fun h=>ha (Finset.mem_biUnion.mpr ⟨_,hi,h⟩))
def obstruction77 (x:Pin f w g P Az) (i:I) (a:K):Prop:=
 v.t.eval (BinaryIRSProfile.domain i)≠0/\
 ∃c:K,upD.val (x.d u.z u.hz.mem).D i c/\u.u3o x i a c
theorem exceptional77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B):
 ∃F:Finset K,F.card<=(x.d u.z u.hz.mem).D.n0*5/\
  ∀a∉F,∀i∈(Finset.univ.filter fun i=>g.k i=0),¬u.obstruction77 x i a:=by
 let d:=x.d u.z u.hz.mem
 unfold ubN.n0
 rw[d.orders]
 apply avoidUnion77
 intro k hk
 have zero:d.D.k k=0:=by rw[d.orders];exact (Finset.mem_filter.mp hk).2
 obtain ⟨T,sz,ok⟩:=upD.few d k
 obtain ⟨F,sm,free⟩:=avoidUnique77 T
  (fun c a=>v.t.eval (BinaryIRSProfile.domain k)≠0/\upD.val d.D k c/\u.u3o x k a c)
  (by
   rintro c _ a b ⟨tn,val,ea⟩ ⟨_,_,eb⟩
   by_contra ne
   have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
    rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) tn
   have ev:=u.uAl3 x hq k zn ea eb ne
   rw[ev] at val
   exact uD2O d k zero val)
 refine ⟨F,sm.trans sz,?_⟩
 rintro a ha ⟨tn,c,hc,ec⟩
 exact free a ha c (ok _ hc) ⟨tn,hc,ec⟩
theorem zeroScore77 (x:Pin f w g P Az) {s:ℕ}
 (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:u.umI A R a i) (hi:i∈H)
 {k:I} (hk:k∈Z₀) (hit:k∈Az a) (free:¬u.obstruction77 x k a):
 (b.d (some (N47.x k))).ugd i=0:=by
 by_cases t:v.t.eval (BinaryIRSProfile.domain k)=0
 ·rw[b.dry _ t,uc7.ugd]
  have e:uc7.blank.wmR i=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro k hk
   exact (Finset.mem_filter.mp hk).2.1
  rw[e,Finset.sum_empty]
 apply uc7.wl6
 by_contra! pos
 let Q:=R i*v.t
 let o:=BinaryIRSProfile.domain k
 have n:Q.eval o≠0:=by
  rw[show Q=R i*v.t from rfl,eval_mul]
  exact mul_ne_zero (usH (graph.base _ hi).2.2.1 k) t
 let c:=(A i).eval o/Q.eval o
 have fit:(A i).eval o=c*Q.eval o:=(div_mul_cancel₀ _ n).symm
 have fibre:=uCC1 _ k _ _ _ n fit (graph.graph i hi).1 (pos.trans_le (b.low k hk i hi))
 apply free
 refine ⟨t,c,fibre,?_⟩
 obtain ⟨ha,d,na,ra⟩:=real
 have e:(u.numer a).eval o=c*(u.denom a).eval o:=by
  rw[na,denom,ra,mul_assoc,eval_mul,fit]
  change _=c*(d*Q).eval o
  simp only[Q,eval_mul]
  ring
 rw[numer,eval_add,eval_mul,u.uuh x ha k hit] at e
 change (u.denom u.z).eval o*(u₀ k+a^q*u₁ k)+(v.u u.z a).eval o=c*(u.denom a).eval o at e
 unfold u3o
 change (u.denom a).eval o*c+(v.u u.z a).eval o=(u₀ k+a^q*u₁ k)*(u.denom u.z).eval o
 rw[mul_comm _ c,<-e,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
end
section
def motion77 (hq:q=1\/q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree<=box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
  0,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
  natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
  natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
  natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem cut77 (hq:q=1\/q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.motion77 hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))/\IsCoprime G N.u/\IsCoprime G N.v/\
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
  ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
   ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
theorem coprime77 (a:K) (x:L) (ok:zmap x (p.r a)≠0):
 IsCoprime (X-C x) ((udl.gap u a).map μ):=by
 have h:IsCoprime (X-C x) ((p.r a).map μ):=
  (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun h=>ok (dvd_iff_isRoot.mp h))
 exact h.of_isCoprime_of_dvd_right (Polynomial.map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
theorem poles77 (p:j.Pencil) (hq:q=1\/q=2) (M:Finset L):
 ∃F:Finset K,F.card<=M.card/\∀a∉F,∀o∈M,zmap o (p.r a)≠0:=by
 apply avoidUnique77 M (fun o a=>zmap o (p.r a)=0)
 intro o _ a b ha hb
 by_contra ne
 exact (((zcop _ _).mp (p.zS7 hq ne) o).resolve_left (not_not.mpr ha)) hb
theorem pilot77 (x:Pin f w g P Az) (hq:q=1\/q=2) (ad:u.Admit B g a)
 (sz:6<=W.card) (i:I) (hi:i∈J60 (x.d u.z u.hz.mem).D v.t):i∈Az a:=by
 have h:=(Finset.mem_filter.mp hi).2
 rw[(x.d u.z u.hz.mem).orders] at h
 have t:i∈udl.sites g (normalize v.t):=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
  change (normalize v.t).IsRoot _
  rw[<-Polynomial.dvd_iff_isRoot,dvd_normalize_iff,Polynomial.dvd_iff_isRoot]
  exact h.2
 exact (udl.zGQ (x.d a ad.good.mem) (udl.charges u x hq ad.mem ad.st) i t W sz).1
end
theorem match77 (D:ubN) (ad:u.Admit B g a) (e:u.umI A R a i):
 uff D (u.numer a) (u.denom a) v.t⊆uff D (A i) (R i*v.t) v.t:=by
 obtain ⟨_,d,na,ra⟩:=e
 intro k hk
 obtain ⟨m,w,h⟩:=Finset.mem_filter.mp hk
 have n:=usH (ad.sn.of_isCoprime_of_dvd_left (show d∣p.r a from ⟨_,ra⟩)) k
 refine Finset.mem_filter.mpr ⟨m,w,?_⟩
 rw[denom,na,ra,mul_assoc,eval_mul,eval_mul] at h
 apply mul_left_cancel₀ n
 rw[h]
 ring
def zeros77 (g:Model u₀ u₁ q):=Finset.univ.filter fun i=>g.k i=0
theorem zeroCount77 {a:K} {P:K[X]} {A:Finset I} (d:NativeAt g a P A):
 (zeros77 g).card=d.D.n0:=by unfold ubN.n0;rw[d.orders];rfl
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end PoleLines77
end
