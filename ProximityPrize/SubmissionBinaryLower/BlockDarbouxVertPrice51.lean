import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
set_option Elab.async false
set_option linter.all false
section UnitBlockDarbouxPushInf51
section
section
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
lemma a5s {R:Type} [Field R] (p:R[X]) (n:ℕ) (u v:R) (d:v≠0)
  (c:p.natDegree<=n):form p n u v=v^n*p.eval (u/v):=by
 rw[eval_eq_sum_range' (by exact Nat.lt_succ_of_le c),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i a
 have b:i<=n:=Nat.le_of_lt_succ (Finset.mem_range.mp a)
 rw[div_pow,show v^n=v^(n-i)*v^i by rw[<-pow_add,Nat.sub_add_cancel b]]
 field_simp
lemma bro {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u:R)
  (a:p.natDegree<=n):form p n u 1=p.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le a)]
 simp[form]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
def RG (w t:ℕ) (g:L[X][X]):Option L-> L[X][X]
 | some x=>g.map (Xd x)
 | none=>aya w t g
def uni (t:ℕ) (p:L[X]):Option L-> L[X]
 | some x=>taylor x p
 | none=>reflect t p
def up (w:ℕ) (P Q:I-> L[X]) (x:Option L) (i:I):=uni (w+(Q i).natDegree) (P i) x
def dn (Q:I-> L[X]) (x:Option L) (i:I):=uni (Q i).natDegree (Q i) x
def agb (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (x:Option L) (i:I):=
 (form (RG w G g x) d (up w P Q x i) (dn Q x i)).rootMultiplicity 0
structure aoV (w G J d e:ℕ) (g B:L[X][X]) (P Q:I-> L[X]):Prop where
 gd:g.natDegree<=d
 alW:d*w<=G\/e*w<=J
 gn:g≠0
 bd:B.natDegree<=e
 gc:amw w G g
 bc:amw w J B
 b4V:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
 rn:resultant g B d e≠0
 prim:∀x:L,g.map (evalRingHom x)≠0\/B.map (evalRingHom x)≠0
 qn:∀i,Q i≠0
 pq:∀i,∀x:L,(P i).eval x≠0\/(Q i).eval x≠0
 pd:∀i,(P i).natDegree<=w+(Q i).natDegree
 fn:∀i,form g d (P i) (Q i)≠0
 sep:∀i j,i≠j-> P i*Q j-Q i*P j≠0
def MA (V:Finset L):=insert none (V.image some)
end
section
omit [CharP L 2] in
private lemma iWj {I:Type*} (s:Finset I) (W:ℕ) (f:I-> L[X]):
  reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i):=by
 induction s using Finset.induction_on with
 | empty=> simp only[Finset.sum_empty,reflect_zero]
 | @insert a s h ih=>
  rw[Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]
omit [CharP L 2] in
private lemma f1Z (p:L[X]) (w n:ℕ) (a:p.natDegree<=w):
  reflect (n*w) (p^n)=(reflect w p)^n:=by
 induction n with
 | zero=> simp[reflect_C]
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ a) a,ih,pow_succ]
variable {w G d:ℕ} {g:L[X][X]} {p q:L[X]}
omit [CharP L 2] in
lemma bGp (cap:amw w G g) (j:p.natDegree<=w+q.natDegree):
 (form g d p q).natDegree<=G+d*q.natDegree:=by
 unfold form
 apply natDegree_sum_le_of_forall_le
 intro i f
 have h:i<=d:=Nat.le_of_lt_succ (Finset.mem_range.mp f)
 by_cases e:g.coeff i=0
 ·simp[e]
 have b:=cap i e
 have u:=natDegree_mul_le (p:=g.coeff i) (q:=p^i)
 have v:=natDegree_mul_le (p:=g.coeff i*p^i) (q:=q^(d-i))
 rw[natDegree_pow] at u v
 rw[Nat.sub_mul] at v
 have c:=Nat.mul_le_mul_right q.natDegree h
 have a:=Nat.mul_le_mul_left i j
 rw[mul_add] at a
 omega
omit [CharP L 2] in
lemma iMR (d:ℕ) (cap:amw w G g) (h:p.natDegree<=w+q.natDegree):
 form (aya w G g) d (reflect (w+q.natDegree) p) (reflect q.natDegree q)=
   reflect (G+d*q.natDegree) (form g d p q):=by
 rw[form,form,iWj]
 apply Finset.sum_congr rfl
 intro i j
 rw[usI]
 by_cases e:g.coeff i=0
 ·simp[e,reflect_zero]
 have b:=cap i e
 have k:i<=d:=Nat.le_of_lt_succ (Finset.mem_range.mp j)
 have c:=Nat.mul_le_mul_right q.natDegree k
 have f:G+d*q.natDegree=(G-i*w)+i*(w+q.natDegree)+(d-i)*q.natDegree:=by
  rw[mul_add,Nat.sub_mul]
  omega
 have a:(g.coeff i).natDegree<=G-i*w:=by omega
 have z:=(natDegree_mul_le (p:=g.coeff i) (q:=p^i)).trans
   (Nat.add_le_add a (natDegree_pow_le_of_le i h))
 rw[f,reflect_mul _ _ z (natDegree_pow_le_of_le _ le_rfl),
   reflect_mul _ _ a (natDegree_pow_le_of_le _ h),f1Z _ _ _ h,f1Z _ _ _ le_rfl]
omit [CharP L 2] in
lemma aIo (d:ℕ) (cap:amw w G g) (a:p.natDegree<=w+q.natDegree) (x:Option L):
 form (RG w G g x) d (uni (w+q.natDegree) p x) (uni q.natDegree q x)=
  uni (G+d*q.natDegree) (form g d p q) x:=by
 cases x with
 | some x=>exact(aGb (Xd x) g d p q).symm
 | none=>exact iMR d cap a
end
section
omit [CharP L 2] in
lemma ay3 {p:L[X]} (a:p≠0) (t:ℕ) (x:Option L):uni t p x≠0:=by
 cases x
 ·exact mt reflect_eq_zero_iff.mp a
 ·exact mt (taylor_eq_zero _ _).mp a
lemma bhQ {p:L[X]} (a:p≠0) (t:ℕ) (x:L):
 rootMultiplicity 0 (uni t p (some x))=rootMultiplicity x p:=by
 have e (m:ℕ):m<=rootMultiplicity 0 (uni t p (some x))↔m<=rootMultiplicity x p:=by
  rw[le_rootMultiplicity_iff (ay3 a _ _),le_rootMultiplicity_iff a,C_0,sub_zero]
  exact uqU _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
omit [CharP L 2] in
lemma itD (V:Finset L) (f:Option L->ℕ):
  (∑x∈MA V,f x)=f none+∑x∈V,f (some x):=by
  rw[MA,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L-> Option L) from fun _ _ h=>Option.some.inj h).injOn]
omit [CharP L 2] in
lemma cTX [IsAlgClosed L] (V:Finset L) (p:L[X]) (a:p.roots.toFinset⊆V):
  (∑x∈V,rootMultiplicity x p)=p.natDegree:=by
  simp_rw[<-count_roots]
  rw[<-Finset.sum_subset a]
  ·rw[Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
  ·intro x _ c
   exact Multiset.count_eq_zero.mpr (fun b=>c (Multiset.mem_toFinset.mpr b))
lemma eDc [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (c:p≠0)
 (b:p.natDegree<=t) (a:p.roots.toFinset⊆V):
 (∑x∈MA V,rootMultiplicity 0 (uni t p x))=t:=by
 rw[itD,uni,uuo _ _ c b]
 simp_rw[bhQ c]
 rw[cTX V p a,Nat.sub_add_cancel b]
lemma dzl [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (b:p≠0)
 (a:p.natDegree<=t):(∑x∈MA V,rootMultiplicity 0 (uni t p x))<=t:=by
 apply le_trans _ (eDc (V∪p.roots.toFinset) b a Finset.subset_union_right).le
 apply Finset.sum_le_sum_of_subset
 exact Finset.insert_subset_insert _ (Finset.image_mono _ Finset.subset_union_left)
end
section
omit [CharP L 2] in
lemma bdf (g:L[X][X]) (w G:ℕ) (x:Option L) (i:ℕ):
 (RG w G g x).coeff i=uni (G-i*w) (g.coeff i) x:=by
 cases x
 ·exact usI _ _ _ _
 ·rw[RG,coeff_map];rfl
omit [CharP L 2] in
lemma aUL {g:L[X][X]} (a:g≠0) (w G:ℕ) (x:Option L):
 RG w G g x≠0/\(RG w G g x).natDegree=g.natDegree:=by
 have e:(RG w G g x).coeff g.natDegree≠0:=by
  rw[bdf];exact ay3 (leadingCoeff_ne_zero.mpr a) _ _
 refine⟨fun h=>e (by rw[h,coeff_zero]),le_antisymm ?_ (le_natDegree_of_ne_zero e)⟩
 cases x
 ·exact uuZ _ _ _
 ·exact natDegree_map_le
omit [CharP L 2] in
lemma fGH {p:L[X]} (a:p≠0):(reflect p.natDegree p).eval 0≠0:=by
 rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
 exact leadingCoeff_ne_zero.mpr a
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
include h
omit [CharP L 2] in
lemma epv (x:Option L):
 (RG w G g x).map (evalRingHom 0)≠0\/(RG w J B x).map (evalRingHom 0)≠0:=by
 cases x with
 | some x=>
  have t (g:L[X][X]) (G:ℕ):
    (RG w G g (some x)).map (evalRingHom 0)=g.map (evalRingHom x):=by
   apply Polynomial.ext
   intro j
   rw[coeff_map,coeff_map,bdf,uni,coe_evalRingHom,coe_evalRingHom,taylor_eval,zero_add]
  rw[t,t]
  exact h.prim x
 | none=>
  have b {p:L[X][X]} {t:ℕ} (a:∃j:ℕ,p.coeff j≠0/\(p.coeff j).natDegree+j*w=t):
    (RG w t p none).map (evalRingHom 0)≠0:=by
   obtain⟨j,n,e⟩:=a
   intro z
   have a:=congrArg (·.coeff j) z
   rw[coeff_map,bdf,uni,coe_evalRingHom,coeff_zero,show t-j*w=(p.coeff j).natDegree by omega] at a
   exact fGH n a
  exact h.b4V.imp b b
omit [CharP L 2] in
lemma brn (x:Option L) (i:I):
 (up w P Q x i).eval 0≠0\/(dn Q x i).eval 0≠0:=by
 cases x with
 | none=>exact Or.inr (fGH (h.qn i))
 | some x=>
  rw[up,dn,uni,uni,taylor_eval,taylor_eval,zero_add]
  exact h.pq i x
end aoV
end
section
variable {p q r s:L[X]} {w:ℕ}
omit [CharP L 2] in
lemma iFt (c:p.natDegree<=w+q.natDegree) (d:r.natDegree<=w+s.natDegree):
 (p*s-q*r).natDegree<=w+q.natDegree+s.natDegree:=by
 have a:=natDegree_mul_le (p:=p) (q:=s)
 have b:=natDegree_mul_le (p:=q) (q:=r)
 exact(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
omit [CharP L 2] in
lemma hH4 (a:p.natDegree<=w+q.natDegree) (b:r.natDegree<=w+s.natDegree) (x:Option L):
  uni (w+q.natDegree) p x*uni s.natDegree s x-uni q.natDegree q x*uni (w+s.natDegree) r x=
    uni (w+q.natDegree+s.natDegree) (p*s-q*r) x:=by
  cases x with
  | some x=>simp only[uni,map_sub,taylor_mul]
  | none=>
   rw[uni,uni,uni,uni,uni,reflect_sub,reflect_mul _ _ a le_rfl]
   rw[show w+q.natDegree+s.natDegree=q.natDegree+(w+s.natDegree) by omega,
     reflect_mul _ _ le_rfl b]
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
open ukp
omit [CharP L 2] in
lemma bRV {p:L[X][X]} (a:amw w G p):wdegBi w p<=G:=by
 unfold wdegBi
 exact Finset.sup_le fun i b=>a i (mem_support_iff.mp b)
include h
omit [CharP L 2] in
lemma lower:d*e*w<=e*G+d*J:=by
  rcases h.alW with l|l
  ·have u:=Nat.mul_le_mul_right e l
   rw[show d*w*e=d*e*w by ring,mul_comm G e] at u
   omega
  have u:=Nat.mul_le_mul_left d l
  rw[<-mul_assoc] at u
  omega
omit [CharP L 2] in
lemma balance:G*e+J*d=(e*G+d*J-d*e*w)+w*(d*e):=by
 rw[show w*(d*e)=d*e*w by ring,Nat.sub_add_cancel h.lower]
 ring
omit [CharP L 2] in
lemma f3h:(resultant g B d e).natDegree<=e*G+d*J-d*e*w:=
 urX _ _ _ _ _ g B (bRV h.gc) (bRV h.bc) h.gd h.bd
omit [CharP L 2] in
lemma fQ2 (x:Option L):resultant (RG w G g x) (RG w J B x) d e=
  uni (e*G+d*J-d*e*w) (resultant g B d e) x:=by
 cases x with
 | some x=>rw[RG,RG,resultant_map_map];rfl
 | none=>exact efO _ _ _ _ _ _ _ _ h.gc h.bc h.f3h h.balance
end aoV
end
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
variable [IsAlgClosed L]
include h
lemma mJu (V:Finset L):
 (∑x∈MA V,(resultant (RG w G g x) (RG w J B x) d e).rootMultiplicity 0)
  <= e*G+d*J-d*e*w:=by
 simp_rw[h.fQ2]
 exact dzl V h.rn h.f3h
lemma iIo (V:Finset L) (i:I)
 (a:(form g d (P i) (Q i)).roots.toFinset⊆V):
 (∑x∈MA V,agb w G d g P Q x i)=G+d*(Q i).natDegree:=by
 simp_rw[agb,up,dn,aIo d h.gc (h.pd i)]
 exact eDc V (h.fn i) (bGp h.gc (h.pd i)) a
lemma sum_pair (V:Finset L) {i j:I} (n:i≠j):
 (∑x∈MA V,(up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0)
  <= w+(Q i).natDegree+(Q j).natDegree:=by
 simp_rw[up,dn,hH4 (h.pd i) (h.pd j)]
 exact dzl V (h.sep i j n) (iFt (h.pd i) (h.pd j))
omit [CharP L 2] [IsAlgClosed L] in
lemma iXD (x:Option L) {i j:I} (n:i≠j):
 up w P Q x i*dn Q x j-dn Q x i*up w P Q x j≠0:=by
 rw[up,dn,dn,up,hH4 (h.pd i) (h.pd j)]
 exact ay3 (h.sep i j n) _ _
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type}
def dwU (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k:I->ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree<=e/\g∣B'-B/\(g.natDegree< d->B'.coeff e=B.coeff e) /\
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0 ->
   X^(2*a j+k j)∣form B' e (P j) (Q j)
def kernel (P Q:I-> L[X]) (M:I->ℕ) (i j:I):ℝ:=
 if P i*Q j-Q i*P j=0 then (min (M i) (M j):ℕ)
 else (min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0):ℕ)
structure aiO (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k M:I->ℕ):Prop where
 gd:g.natDegree<=d
 gn:g≠0
 bd:B.natDegree<=e
 rn:resultant g B d e≠0
 prim:g.map (evalRingHom 0)≠0\/B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form g d (P i) (Q i)≠0
 eq: ∀i,a i=(form g d (P i) (Q i)).rootMultiplicity 0
 cap: ∀i,2*a i+k i<=M i
 charge:dwU g B d e P Q a k
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
def cEm (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (k:Option L-> I->ℕ) (x:Option L) (i:I):=
 2*agb w G d g P Q x i+k x i
def depth (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (k:Option L-> I->ℕ) (x:Option L):=
 kernel (up w P Q x) (dn Q x) (cEm w G d g P Q k x)
def bHH (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) [Fintype I]
 (k:Option L-> I->ℕ) (x:Option L) (b:ℝ):Prop:=
 Cover (depth w G d g P Q k x) (fun i=>(k x i:ℝ)) b
def bWN (w G J d e:ℕ) (g B:L[X][X]) (P Q:I-> L[X])
 (k:Option L-> I->ℕ) (x:Option L):Prop:=
 dwU (RG w G g x) (RG w J B x) d e (up w P Q x) (dn Q x)
  (agb w G d g P Q x) (k x)
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
variable {k:Option L-> I->ℕ}
include h in
omit [CharP L 2] in
lemma inputs (x:Option L) (c:bWN w G J d e g B P Q k x):
  aiO (RG w G g x) (RG w J B x) d e (up w P Q x) (dn Q x)
   (agb w G d g P Q x) (k x) (cEm w G d g P Q k x):=by
  have n:=aUL h.gn w G x
  refine⟨n.2.trans_le h.gd,n.1,?_,?_,h.epv x,fun i=>ay3 (h.qn i) _ _,h.brn x,
   ?_,fun _=>rfl,fun _=>le_rfl,c⟩
  ·by_cases a:B=0
   ·subst B
    cases x
    ·exact(uuZ _ _ _).trans h.bd
    ·exact natDegree_map_le.trans h.bd
   exact(aUL a w J x).2.trans_le h.bd
  ·rw[h.fQ2]
   exact ay3 h.rn _ _
  intro i
  rw[up,dn,aIo d h.gc (h.pd i)]
  exact ay3 (h.fn i) _ _
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 600000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Gj
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("p")" => eval₂RingHom φ p
def bQG (P Q:L[X]):=
 hasseDeriv 2 P*Q^2 -
 hasseDeriv 1 P*hasseDeriv 1 Q*Q +
 P*(hasseDeriv 1 Q)^2-P*hasseDeriv 2 Q*Q
variable {dL:Om (FractionRing L[X])}
lemma iaN (N:Ra (F:=L) dL) (P Q:L[X]) (c:Q≠0):
  φ (bQG P Q)=(φ Q)^3*dL.d2 (φ P/φ Q):=by
 let y:=φ P/φ Q
 have n:φ Q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero c)
 have e:y*φ Q=φ P:=div_mul_cancel₀ _ n
 have a:=dL.m1 y (φ Q)
 have b:=dL.m2 y (φ Q)
 rw[e] at a b
 rw[bQG,map_sub,map_add,map_sub]
 change _=_*dL.d2 y
 simp only[map_mul,map_pow,<-N.map1,<-N.map2,a,b]
 rw[<-e]
 ring
lemma hPK (P Q:L[X]) (d:bQG P Q≠0):
  (bQG P Q).natDegree+2<=P.natDegree+2*Q.natDegree:=by
 let D:=P.natDegree+2*Q.natDegree
 have f:2<=D:=by
  by_contra! h
  have q:Q.natDegree=0:=by unfold D at h;omega
  have p:P.natDegree<2:=by unfold D at h;omega
  apply d
  simp only[bQG,hasseDeriv_eq_zero_of_lt_natDegree P 2 p,
   hasseDeriv_eq_zero_of_lt_natDegree Q 1 (by omega),
   hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega)]<;>simp
 have l (P Q R:L[X]) (a b c:ℕ)
   (de:P.natDegree+Q.natDegree+R.natDegree=D) (su:a+b+c=2):
   (hasseDeriv a P*hasseDeriv b Q*hasseDeriv c R).natDegree<=D-2:=by
  by_cases h:P.natDegree< a
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree P a h]
  by_cases k:Q.natDegree< b
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree Q b k]
  by_cases j:R.natDegree< c
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree R c j]
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_hasseDeriv_le P a) (natDegree_hasseDeriv_le Q b))) (natDegree_hasseDeriv_le R c)).trans
  omega
 have e:P.natDegree+Q.natDegree+Q.natDegree=D:=by unfold D;omega
 have p:=l P Q Q 2 0 0 e rfl
 have q:=l P Q Q 1 1 0 e rfl
 have r:=l P Q Q 0 1 1 e rfl
 have s:=l P Q Q 0 2 0 e rfl
 simp only[hasseDeriv_zero'] at p q r s
 have h:(bQG P Q).natDegree<=D-2:=by
  unfold bQG
  rw[sq,sq,<-mul_assoc (hasseDeriv 2 P),<-mul_assoc P (hasseDeriv 1 Q)]
  exact(natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le p q)) r)) s)
 unfold D at *
 omega
lemma cqj (f:L[X][X]) (p q:L[X]) {n:ℕ} (c:q≠0) (a:f.natDegree<=n):
  φ (form f n p q)=(φ q)^n*V(φ p/φ q) f:=by
 have b:φ q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero c)
 rw[aGb,a5s _ _ _ _ b (natDegree_map_le.trans a),eval_map]
 rfl
namespace aoV
variable {w G J d e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
  (v:aoV w G J d e g B P Q) (N:Ra (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
lemma bPu (i:I):
  form B e (P i) (Q i)*Q i^(2*d+15)=
  (form g d (P i) (Q i))^2*(form h 4 (P i) (Q i))^3*bQG (P i) (Q i)*Q i^e:=by
 apply IsFractionRing.injective L[X] E
 simp only[map_mul,map_pow,cqj _ _ _ (v.qn i) v.gd,cqj _ _ _ (v.qn i) v.bd,
  cqj _ _ _ (v.qn i) hd,iaN N _ _ (v.qn i),eq i]
 ring
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
end UnitBlockDarbouxPushInf51
section UnitBlockDarbouxPushVal51
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Gj
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Om (FractionRing L[X])}
namespace aoV
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
  (v:aoV w G J 0 e g B P Q) (N:Ra (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
lemma iO5 (i:I) (l:amw w H h)
  (m:2*G+3*H+w<=J+2)
  (c:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*G+3*(H+4*(Q i).natDegree) <=
   J+e*(Q i).natDegree+2*(form g 0 (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.bPu N hd eq i
 have j:=mul_ne_zero c (pow_ne_zero (2*0+15) (v.qn i))
 rw[r] at j
 have b:=left_ne_zero_of_mul j
 have a:=left_ne_zero_of_mul b
 have k:=congrArg natDegree r
 rw[natDegree_mul c (pow_ne_zero _ (v.qn i)),
  natDegree_mul b (pow_ne_zero _ (v.qn i)),
  natDegree_mul a (right_ne_zero_of_mul b),
  natDegree_mul (left_ne_zero_of_mul a) (right_ne_zero_of_mul a),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at k
 have f:=bGp (d:=4) l (v.pd i)
 have n:=hPK _ _ (right_ne_zero_of_mul b)
 have o:=v.pd i
 omega
include v N hd eq in
lemma gbD (i:I) (f:amw w H h)
  (j:2*G+3*H+w<=J+2) (k:form h 4 (P i) (Q i)≠0):
  X^(3*agb w H 4 h P Q none i+2*agb w G 0 g P Q none i)∣
  form (RG w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[agb,agb,up,dn,aIo e v.bc (v.pd i),
  aIo 0 v.gc (v.pd i),aIo 4 f (v.pd i)]
 simp only[uni]
 by_cases c:form B e (P i) (Q i)=0
 ·simp[c,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=ay3 c (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[<-sub_zero (X:L[X]),<-C_0 (R:=L)]
 apply(le_rootMultiplicity_iff (a:=0) n).mp
 have a:=bGp (d:=0) v.gc (v.pd i)
 have b:=bGp (d:=4) f (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ k b,
  uuo _ _ c (bGp v.bc (v.pd i))]
 have l:=v.iO5 N hd eq i f j c
 rw[zero_mul,add_zero] at a
 omega
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
open ukp
variable {w t:ℕ} {g B:L[X][X]}
structure cqv (w t:ℕ) (g B:L[X][X]) where
 G:ℕ
 J:ℕ
 d:ℕ
 e:ℕ
 gd:g.natDegree<=d
 bd:B.natDegree<=e
 top:g.natDegree=d\/B.natDegree=e/\B≠0
 low:2*d+14<=e
 high:e<=2*d+15
 dm:d<=8
 bg:(e=2*d+15-> 2*(d*w)+2*w<=2*G+3*t)
 ge:2*G+3*(4*w+t)+w<=J+2
 le:J+1<=2*G+3*(4*w+t)+w
 alW:d*w<=G+46916/\(d*w<=G\/2*(d*w)+w<=2*G+3*t)
 gc:amw w G g
 bc:amw w J B
 b4V:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
omit [CharP L 2] in
lemma fQ1 (g:L[X][X]) (a:g≠0) (w:ℕ):
 ∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=wdegBi w g:=by
 obtain⟨j,b,s⟩:=g.support.exists_mem_eq_sup (support_nonempty.mpr a)
  (fun j=>(g.coeff j).natDegree+j*w)
 exact⟨j,mem_support_iff.mp b,s.symm⟩
omit [CharP L 2] in
lemma esj (g:L[X][X]) (w:ℕ):amw w (wdegBi w g) g:=by
 intro i a
 exact Finset.le_sup (f:=fun i=>(g.coeff i).natDegree+i*w) (mem_support_iff.mpr a)
omit [CharP L 2] in
lemma cQn (g:L[X][X]) (w:ℕ):g.natDegree*w<=wdegBi w g:=by
 by_cases n:g=0
 ·rw[n,natDegree_zero,zero_mul];omega
 exact(Nat.le_add_left _ _).trans (esj g w g.natDegree (leadingCoeff_ne_zero.mpr n))
omit [CharP L 2] in
lemma fRn (A:g≠0) (M:g.natDegree<=8) (bd:B.natDegree<=31)
  (P:1048575<=w) (O:t<=380802):∃c:cqv w t g B,B.natDegree<=14->c.d=0->c.e<=14:=by
  let d:=max g.natDegree ((B.natDegree-14)/2)
  let e:=max B.natDegree (2*d+14)
  let z:=3*(4*w+t)+w
  let G:=max (wdegBi w g) ((wdegBi w B+2-z)/2)
  let J:=max (wdegBi w B) (2*G+z-2)
  have l:g.natDegree<=d:=le_max_left _ _
  have f:B.natDegree<=e:=le_max_left _ _
  have H:2*d+14<=e:=le_max_right _ _
  have s:wdegBi w g<=G:=le_max_left _ _
  have q:wdegBi w B<=J:=le_max_left _ _
  have D:J+1<=2*G+3*(4*w+t)+w:=by unfold J G z;omega
  have x:2*G+3*(4*w+t)+w<=J+2:=by unfold J z;omega
  have b:g.natDegree=d\/B.natDegree=e/\B≠0:=by
   by_cases n:B=0
   ·left;unfold d;rw[n,natDegree_zero];omega
   by_cases r:g.natDegree=d
   ·exact Or.inl r
   right;refine⟨?_,n⟩
   unfold e d;unfold d at r
   omega
  have o (ep:B.natDegree=e) (k:ℕ) (kb:2*d+14+k<=e):
    (2*d+14+k)*w<=J:=(Nat.mul_le_mul_right w (kb.trans_eq ep.symm)).trans ((cQn B w).trans q)
  refine⟨⟨G,J,d,e,l,f,b,H,by unfold e d;omega,by unfold d;omega,?_,x,D,?_,
    fun j n=>(esj g w j n).trans s,fun j n=>(esj B w j n).trans q,?_⟩,?_⟩
  ·intro K
   have ep:B.natDegree=e:=by unfold e at *;omega
   have h:=o ep 1 (by omega)
   rw[show (2*d+14+1)*w=2*(d*w)+15*w by ring] at h
   omega
  ·rcases b with a|⟨ep,_⟩
   ·rw[<-a];have u:=(cQn g w).trans s;omega
   have h:=o ep 0 (by omega)
   rw[show (2*d+14+0)*w=2*(d*w)+14*w by ring] at h
   omega
  ·by_cases n:G=wdegBi w g
   ·left;rw[n];exact fQ1 g A w
   right
   have m:J=wdegBi w B:=by unfold J G;unfold G at n;omega
   have v:B≠0:=by
    intro I
    rw[I] at m
    simp[wdegBi] at m
    omega
   rw[m]
   exact fQ1 B v w
  ·intro N C
   change d=0 at C
   change e<=14
   unfold e
   omega
omit [CharP L 2] in
lemma f3C (b:g≠0) (a:g.natDegree<=8) (bd:B.natDegree<=31)
 (d:1048575<=w) (c:t<=380802):Nonempty (cqv w t g B):=
 ⟨(fRn b a bd d c).choose⟩
end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {p q r s:L[X]} {A:L[X][X]} {d:ℕ}
omit [CharP L 2] in
lemma dC9 (e:q≠0) (b:A.natDegree<=d)
 (c:V(ψ p/ψ q) A≠0):form A d p q≠0:=by
 have n:ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr e
 intro z
 apply mul_ne_zero (pow_ne_zero d n) c
 have a:=congrArg ψ z
 rw[aGb,a5s _ _ _ _ n (natDegree_map_le.trans b),eval_map,_root_.map_zero] at a
 exact a
omit [CharP L 2] in
lemma f2x (a:q≠0) (c:s≠0) (b:ψ p/ψ q≠ψ r/ψ s):p*s-q*r≠0:=by
 have n (q:L[X]) (a:q≠0):ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr a
 intro z
 apply b
 apply(div_eq_div_iff (n q a) (n s c)).mpr
 rw[<-map_mul,<-map_mul,sub_eq_zero.mp z,mul_comm q]
omit [CharP L 2] in
lemma cal (d:IsCoprime p q) (x:L):p.eval x≠0\/q.eval x≠0:=by
 by_contra! h
 obtain⟨a,b,e⟩:=d
 have c:=congrArg (eval x) e
 simp only[eval_add,eval_mul,h.1,h.2,mul_zero,zero_add,eval_one] at c
 exact zero_ne_one c
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Gj
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Om (FractionRing L[X])}
section
def api (T:L[X]) (x:Option L):ℕ:=Option.elim x 0 (fun x=>rootMultiplicity x T)
def bNw (h g:L[X][X]) (T Q:L[X]):Prop:=
 ∃R:L[X],Q∣R*T/\R≠0/\IsCoprime R T/\IsCoprime R (h.coeff 4*g.coeff 0)
omit [CharP L 2] in
lemma exR (p:L[X][X]) (d:ℕ) (u v:L[X]) (x:L) (e:v.eval x=0):
  (form p d u v).eval x=(p.coeff d).eval x*(u.eval x)^d:=by
  rw[<-coe_evalRingHom,aGb,form]
  rw[Finset.sum_eq_single d]
  ·rw[coeff_map,Nat.sub_self,pow_zero,mul_one]
  ·intro i b f
   have a:(d-i)≠0:=by have:=Finset.mem_range.mp b;omega
   rw[coe_evalRingHom,e,zero_pow a,mul_zero]
  ·intro c
   exact(c (Finset.mem_range.mpr (by omega))).elim
omit [CharP L 2] in
lemma fRj {h g:L[X][X]} {T P Q:L[X]} (x:L) (sp:bNw h g T Q)
  (c:P.eval x≠0\/Q.eval x≠0) (f:T≠0):
  rootMultiplicity x Q<=rootMultiplicity x T \/
    rootMultiplicity x (form h 4 P Q)=0/\rootMultiplicity x (form g 0 P Q)=0:=by
  obtain⟨R,d,e,j,a⟩:=sp
  by_cases r:R.eval x=0
  ·by_cases q:Q.eval x=0
   ·right
    have b:=(cal a x).resolve_left (not_not.mpr r)
    rw[eval_mul] at b
    have p:=c.resolve_right (not_not.mpr q)
    refine⟨rootMultiplicity_eq_zero ?_,rootMultiplicity_eq_zero ?_⟩
    ·change (form h 4 P Q).eval x≠0
     rw[exR _ _ _ _ _ q]
     exact mul_ne_zero (left_ne_zero_of_mul b) (pow_ne_zero _ p)
    ·change (form g 0 P Q).eval x≠0
     rw[exR _ _ _ _ _ q]
     exact mul_ne_zero (right_ne_zero_of_mul b) (pow_ne_zero _ p)
   left;rw[rootMultiplicity_eq_zero q];exact Nat.zero_le _
  left
  have n:=mul_ne_zero e f
  have l:rootMultiplicity x Q<=rootMultiplicity x (R*T):=
   (le_rootMultiplicity_iff n).mpr ((pow_rootMultiplicity_dvd Q x).trans d)
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero r,zero_add] at l
end
namespace aoV
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
section
variable (v:aoV w G J 0 e g B P Q) (N:Ra (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
omit [CharP L 2] in
lemma u4t (x:L) {p:L[X]} (a:p≠0) (m:ℕ):
 rootMultiplicity x (p^m)=m*rootMultiplicity x p:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ a) a),ih,Nat.succ_mul]
include v N hd eq in
lemma lWQ (i:I) (x:L) (T:L[X]) (n:T≠0) (sp:bNw h g T (Q i))
 (top:13<=e)
 (j:form B e (P i) (Q i)≠0):
 3*rootMultiplicity x (form h 4 (P i) (Q i))+2*rootMultiplicity x (form g 0 (P i) (Q i))<=
  rootMultiplicity x (form B e (P i) (Q i))+2*rootMultiplicity x T:=by
 rcases fRj x sp (v.pq i x) n with m|⟨a,b⟩
 case inr=>rw[a,b];omega
 have r:=v.bPu N hd eq i
 have f:=mul_ne_zero j (pow_ne_zero (2*0+15) (v.qn i))
 rw[r] at f
 have d:=left_ne_zero_of_mul f
 have c:=left_ne_zero_of_mul d
 have k:=congrArg (rootMultiplicity x) r
 have l:=fun a:L[X]=>show a^3≠0-> a≠0 from fun e z=>e (by rw[z];simp)
 rw[rootMultiplicity_mul (mul_ne_zero j (pow_ne_zero _ (v.qn i))),
  rootMultiplicity_mul f,rootMultiplicity_mul d,rootMultiplicity_mul c,
  u4t x (v.qn i),u4t x (v.qn i),u4t x (v.fn i),
  u4t x (l _ (right_ne_zero_of_mul c))] at k
 have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q i)) top
 omega
include v N hd eq in
lemma jdL (i:I) (x:L) (T:L[X]) (n:T≠0) (sp:bNw h g T (Q i))
 (top:14<=e)
 (j:form B e (P i) (Q i)≠0):
 3*rootMultiplicity x (form h 4 (P i) (Q i))+2*rootMultiplicity x (form g 0 (P i) (Q i))<=
  rootMultiplicity x (form B e (P i) (Q i))+rootMultiplicity x T:=by
 rcases fRj x sp (v.pq i x) n with m|⟨a,b⟩
 case inr=>rw[a,b];omega
 have r:=v.bPu N hd eq i
 have f:=mul_ne_zero j (pow_ne_zero (2*0+15) (v.qn i))
 rw[r] at f
 have d:=left_ne_zero_of_mul f
 have c:=left_ne_zero_of_mul d
 have k:=congrArg (rootMultiplicity x) r
 have l:=fun a:L[X]=>show a^3≠0-> a≠0 from fun e z=>e (by rw[z];simp)
 rw[rootMultiplicity_mul (mul_ne_zero j (pow_ne_zero _ (v.qn i))),
  rootMultiplicity_mul f,rootMultiplicity_mul d,rootMultiplicity_mul c,
  u4t x (v.qn i),u4t x (v.qn i),u4t x (v.fn i),
  u4t x (l _ (right_ne_zero_of_mul c))] at k
 have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q i)) top
 omega
end
section
variable (v:aoV w G J 0 e g B P Q) (N:Ra (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
lemma ito (T:L[X]) (j:T≠0) (sp:∀i,bNw h g T (Q i))
  (top:13<=e) (c:amw w H h)
  (f:2*G+3*H+w<=J+2) (d:∀i,form h 4 (P i) (Q i)≠0) (x:Option L) (i:I):
  X^(3*agb w H 4 h P Q x i+2*agb w G 0 g P Q x i) ∣
  X^(2*api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i):=by
  cases x with
  | none=>
   change _∣X^(2*0)*_
   rw[mul_zero,pow_zero,one_mul]
   exact v.gbD N hd eq i c f (d i)
  | some x=>
   rw[agb,agb,up,dn,aIo e v.bc (v.pd i),
    aIo 0 v.gc (v.pd i),aIo 4 c (v.pd i),
    bhQ (d i),bhQ (v.fn i)]
   by_cases b:form B e (P i) (Q i)=0
   ·simp[uni,b]
   have n:=ay3 b (J+e*(Q i).natDegree) (some x)
   rw[mul_comm (X^_),<-sub_zero (X:L[X]),<-C_0 (R:=L)]
   apply(le_rootMultiplicity_iff (a:=0) (mul_ne_zero n
     (pow_ne_zero _ (by simp:(X:L[X])-C 0≠0)))).mp
   rw[rootMultiplicity_mul_X_sub_C_pow n,bhQ b]
   exact v.lWQ N hd eq i x T j (sp i) top b
include v N hd eq in
lemma imz (T:L[X]) (j:T≠0) (sp:∀i,bNw h g T (Q i))
  (top:14<=e) (c:amw w H h)
  (f:2*G+3*H+w<=J+2) (d:∀i,form h 4 (P i) (Q i)≠0) (x:Option L) (i:I):
  X^(3*agb w H 4 h P Q x i+2*agb w G 0 g P Q x i) ∣
  X^(api T x)*form (RG w J B x) e (up w P Q x i) (dn Q x i):=by
  cases x with
  | none=>
   change _∣X^0*_
   rw[pow_zero,one_mul]
   exact v.gbD N hd eq i c f (d i)
  | some x=>
   rw[agb,agb,up,dn,aIo e v.bc (v.pd i),
    aIo 0 v.gc (v.pd i),aIo 4 c (v.pd i),
    bhQ (d i),bhQ (v.fn i)]
   by_cases b:form B e (P i) (Q i)=0
   ·simp[uni,b]
   have n:=ay3 b (J+e*(Q i).natDegree) (some x)
   rw[mul_comm (X^_),<-sub_zero (X:L[X]),<-C_0 (R:=L)]
   apply(le_rootMultiplicity_iff (a:=0) (mul_ne_zero n
     (pow_ne_zero _ (by simp:(X:L[X])-C 0≠0)))).mp
   rw[rootMultiplicity_mul_X_sub_C_pow n,bhQ b]
   exact v.jdL N hd eq i x T j (sp i) top b
end
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable [Fintype I]
def aPq (G d:ℕ) (Q:I-> L[X]):ℝ:=
 (Fintype.card I:ℝ)*G+d*(∑i,((Q i).natDegree:ℝ))
def aHA (V:Finset L) (k:Option L-> I->ℕ):ℝ:= ∑x∈MA V,∑i,(k x i:ℝ)
def bn3 (w:ℕ) (Q:I-> L[X]):ℝ:=
 ((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*w+2*(∑i,((Q i).natDegree:ℝ)))
lemma iVU (D:I-> I->ℝ) (M b:I->ℝ) (W:ℝ)
 (d:∀i,D i i=M i) (a:∀i j,i≠j-> D i j<=W+b i+b j):
 ∑i,∑j,D i j<=(∑i,M i)+((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*W+2*∑i,b i):=by
 have e (i j:I):D i j<=(W+b i+b j)+(if i=j then M i-W-b i-b i else 0):=by
  split
  ·next h=>subst j;rw[d];linarith
  ·next n=>rw[add_zero];exact a i j n
 apply le_trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>e i j)
 have c (i:I):
  ∑j,((W+b i+b j)+(if i=j then M i-W-b i-b i else 0)) =
   (Fintype.card I:ℝ)*(W+b i)+(∑j,b j)+(M i-W-b i-b i):=by
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
 simp_rw[c]
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const,
  Finset.card_univ,nsmul_eq_mul]
 exact le_of_eq (by ring)
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
variable [IsAlgClosed L]
include h
lemma dH7 (V:Finset L) (b:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V):
 (∑x∈MA V,∑i,(agb w G d g P Q x i:ℝ))=aPq G d Q:=by
 rw[Finset.sum_comm]
 have a (i:I):(∑x∈MA V,(agb w G d g P Q x i:ℝ))=(G:ℝ)+d*(Q i).natDegree:=by
  exact_mod_cast h.iIo V i (b i)
 simp_rw[a]
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rfl
end aoV
end
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
variable (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V) (k:Option L-> I->ℕ)
section
include h inc
lemma fQp:
 (∑x∈MA V,∑i,∑j,depth w G d g P Q k x i j)<=
  2*aPq G d Q+aHA V k+bn3 w Q:=by
  let D (i j:I):= ∑x∈MA V,depth w G d g P Q k x i j
  let M (i:I):= ∑x∈MA V,(cEm w G d g P Q k x i:ℝ)
  have a (i:I):D i i=M i:=by
   apply Finset.sum_congr rfl
   intro x _
   unfold depth kernel
   rw[mul_comm (dn Q x i),sub_self,if_pos rfl,min_self]
  have c (i j:I) (n:i≠j):D i j<=(w:ℝ)+(Q i).natDegree+(Q j).natDegree:=by
   apply le_trans (b:=∑x∈MA V,((up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0:ℝ))
   ·apply Finset.sum_le_sum
    intro x _
    unfold depth kernel
    rw[if_neg (h.iXD x n)]
    exact_mod_cast min_le_right _ _
   exact_mod_cast h.sum_pair V n
  have m:(∑i,M i)=2*aPq G d Q+aHA V k:=by
   unfold M cEm
   rw[Finset.sum_comm]
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,<-Finset.mul_sum,
    h.dH7 V inc,aHA]
  have d:=iVU D M (fun i=>(Q i).natDegree) (w:ℝ) a c
  rw[m] at d
  apply le_trans _ d
  rw[Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _=> Finset.sum_comm)
omit inc in
lemma iOJ:
 (∑x∈MA V,((resultant (RG w G g x) (RG w J B x) d e).rootMultiplicity 0:ℝ))
  <= (e:ℝ)*G+d*J-d*e*w:=by
 have y:d*e*w<=e*G+d*J:=h.lower
 have a:=Nat.cast_le (α:=ℝ) |>.mpr (h.mJu V)
 rw[Nat.cast_sub y,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at a
 simpa only[Nat.cast_sum] using a
end
section
include h inc
lemma combine (b:Option L->ℝ) (s:ℝ)
  (a:∀x∈MA V,
    2*s*(∑i,(4*(agb w G d g P Q x i:ℝ)+k x i))<=
    8*((resultant (RG w G g x) (RG w J B x) d e).rootMultiplicity 0:ℝ)+b x+
     s^2*(∑i,∑j,depth w G d g P Q k x i j)):
  2*s*(4*aPq G d Q+aHA V k)<=
    8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈MA V,b x)+
     s^2*(2*aPq G d Q+aHA V k+bn3 w Q):=by
  have p:=Finset.sum_le_sum a
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p
  rw[h.dH7 V inc] at p
  exact p.trans (add_le_add
   (add_le_add (mul_le_mul_of_nonneg_left (h.iOJ V) (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (h.fQp V inc k) (sq_nonneg _)))
end
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
lemma b1Y:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) E).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
lemma a0H {p:L[X]} (a:p≠0):ι p≠0:=by
 intro e;exact a (b1Y (e.trans (map_zero _).symm))
variable (m:Measure L)
def af2 (x:E) (t:ℝ):Prop:=x=0\/t<=m.val x
namespace af2
variable {m} {x y:Ext L} {t u:ℝ}
lemma mono (h:af2 m x t) (e:u<=t):af2 m x u:=
 Or.imp id (le_trans e) h
lemma val (h:af2 m x t) (a:x≠0):t<=m.val x:=h.resolve_left a
lemma mul (h:af2 m x t) (k:af2 m y u):af2 m (x*y) (t+u):=by
 by_cases a:x=0
 ·exact Or.inl (by simp[a])
 by_cases b:y=0
 ·exact Or.inl (by simp[b])
 exact Or.inr (by rw[m.prod a b];exact add_le_add (h.val a) (k.val b))
lemma dot (h:af2 m x 0) (k:af2 m y u):af2 m (x*y) u:=
 (h.mul k).mono (by linarith)
lemma add (h:af2 m x t) (k:af2 m y t):af2 m (x+y) t:=m.add h k
lemma sub (h:af2 m x t) (k:af2 m y t):af2 m (x-y) t:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq];exact h.add k
lemma Bk (m:Measure L) (p:L[X]):af2 m (ι p) 0:=by
 by_cases a:p=0
 ·left;simp[a]
 right;rw[m.Bk a];positivity
lemma one (m:Measure L):m.val 1=0:=by
 have h:=m.prod (u:=1) (v:=1) one_ne_zero one_ne_zero
 rw[mul_one] at h;linarith
lemma pow (h:af2 m x t) (n:ℕ):af2 m (x^n) (n*t):=by
 induction n with
 | zero=>right;simp[one m]
 | succ n ih=>
  rw[pow_succ]
  exact(ih.mul h).mono (by push_cast;linarith)
lemma sum {I:Type} {f:I-> E} (s:Finset I) (h:∀i∈s,af2 m (f i) t):
  af2 m (∑i∈s,f i) t:=by
 induction s using Finset.induction_on with
 | empty=>left;simp
 | @insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact(h a (by simp)).add (ih fun i b=>h i (by simp[b]))
lemma f2C (m:Measure L) {x:E} (a:x≠0) (n:ℕ):
  m.val (x^n)=n*m.val x:=by
 induction n with
 | zero=>simp[one m]
 | succ n ih=>
  rw[pow_succ,m.prod (pow_ne_zero _ a) a,ih]
  push_cast;ring
lemma prod_val {I:Type} (m:Measure L) {f:I-> E} (s:Finset I) (h:∀i∈s,f i≠0):
  m.val (∏i∈s,f i)=∑i∈s,m.val (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[one m]
 | @insert a s ha ih=>
  have b: ∀i∈s,f i≠0:=fun i c=>h i (by simp[c])
  rw[Finset.prod_insert ha,Finset.sum_insert ha,m.prod (h a (by simp))
   (Finset.prod_ne_zero_iff.mpr b),ih b]
lemma strict (m:Measure L) {x y:E} (c:x≠0) (h:af2 m y t) (a:m.val x< t):
  x+y≠0/\m.val (x+y)=m.val x:=by
 have b:x+y≠0:=by
  intro e
  have q:=add_eq_zero_iff_eq_neg.mp e
  rw[CharTwo.neg_eq] at q
  subst y;exact not_lt.mpr (h.resolve_left c) a
 refine⟨b,le_antisymm ?_ (((show af2 m x (m.val x) from Or.inr le_rfl).add
   (h.mono a.le)).val b)⟩
 by_contra! d
 have e:=af2.sub (show af2 m (x+y) (min (m.val (x+y)) t) from Or.inr (min_le_left _ _))
   (h.mono (min_le_right _ _))
 rw[add_sub_cancel_right] at e
 exact not_lt.mpr (e.val c) (lt_min d a)
end af2
structure aAk (m:Measure L) where
 x:E
 y:E
 okx:af2 m x 0
 oky:af2 m y 0
 unit:(x≠0/\m.val x=0)\/(y≠0/\m.val y=0)
namespace aAk
variable {m}
def det (a b:aAk m):E:=a.x*b.y-a.y*b.x
lemma ok (a b:aAk m):af2 m (a.det b) 0:=
 (a.okx.dot b.oky).sub (a.oky.dot b.okx)
lemma sym (a b:aAk m):a.det b=b.det a:=by
 simp only[det,sub_eq_add_neg,CharTwo.neg_eq];ring
lemma self (a:aAk m):a.det a=0:=by unfold det;ring
lemma ab7 (a b c:aAk m) {t:ℝ} (g:af2 m (a.det b) t)
  (j:af2 m (b.det c) t):af2 m (a.det c) t:=by
 have d {x:E} (e:x≠0) (f:m.val x=0) (h:af2 m (x*a.det c) t):
   af2 m (a.det c) t:=by
  rcases eq_or_ne (a.det c) 0 with q|q
  ·exact Or.inl q
  right
  simpa [m.prod e q,f] using h.resolve_left (mul_ne_zero e q)
 rcases b.unit with ⟨e,f⟩|⟨l,k⟩
 ·apply d e f
  rw[show b.x*a.det c=a.x*b.det c+c.x*a.det b by unfold det;ring]
  exact(a.okx.dot j).add (c.okx.dot g)
 ·apply d l k
  rw[show b.y*a.det c=a.y*b.det c+c.y*a.det b by unfold det;ring]
  exact(a.oky.dot j).add (c.oky.dot g)
end aAk
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
end UnitBlockDarbouxPushVal51
section UnitBlockDarbouxPushBill51
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
structure aaY (m:Measure L) where
 pt:aAk m
 cap:ℝ
 pos:0< cap
variable {m:Measure L}
namespace aaY
def depth (a b:aaY m):ℝ:=
 if a.pt.det b.pt=0 then min a.cap b.cap
  else min (min a.cap b.cap) (m.val (a.pt.det b.pt))
lemma spec (a b:aaY m) (t:ℝ):t<=a.depth b ↔
  t<=a.cap/\t<=b.cap/\af2 m (a.pt.det b.pt) t:=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,af2,le_min_iff]
 simp[depth,e,af2,le_min_iff,and_assoc]
lemma self (a:aaY m):a.depth a=a.cap:=by simp[depth,a.pt.self]
lemma sym (a b:aaY m):a.depth b=b.depth a:=by
 unfold depth
 rw[aAk.sym,min_comm a.cap]
lemma b1Q (a b:aaY m):af2 m (a.pt.det b.pt) (a.depth b):=
 ((a.spec b _).mp le_rfl).2.2
def aeH (m:Measure L):aXj (aaY m) where
 d:=depth
 self:=fun u=>by rw[u.self];exact u.pos
 nn:=fun a b=>(spec _ _ _).mpr ⟨a.pos.le,b.pos.le,a.pt.ok b.pt⟩
 sym:=sym
 tree:=by
  intro a b c
  have l:=(a.spec b _).mp le_rfl
  have r:=(b.spec c _).mp le_rfl
  apply(a.spec c _).mpr
  exact⟨(min_le_left _ _).trans l.1,(min_le_right _ _).trans r.2.1,
   a.pt.ab7 b.pt c.pt (l.2.2.mono (min_le_left _ _)) (r.2.2.mono (min_le_right _ _))⟩
lemma KI (a b:aaY m):0< a.depth b ↔
  a.pt.det b.pt=0\/0< m.val (a.pt.det b.pt):=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,a.pos,b.pos]
 simp[depth,e,a.pos,b.pos]
end aaY
end
section
lemma indexed {F:Type} {n:ℕ} (s:Multiset F) (e:s.card=n):
  ∃r:Fin n-> F,s=↑(List.ofFn r):=by
 have a:n=s.toList.length:=by rw[Multiset.length_toList,e]
 rw[a]
 exact⟨s.toList.get,by rw[List.ofFn_get,Multiset.coe_toList]⟩
lemma hBE {F M:Type} [CommMonoid M] {n:ℕ} {s:Multiset F}
  {r:Fin n-> F} (a:s=↑(List.ofFn r)) (f:F-> M):
  (s.map f).prod=∏i,f (r i):=by
 rw[a,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
variable (m:Measure L)
lemma normal (x:E): ∃ r:aAk m,r.y≠0/\r.x=r.y*x:=by
 by_cases b:af2 m x 0
 ·exact⟨⟨x,1,b,Or.inr (af2.one m).ge,Or.inr ⟨one_ne_zero,af2.one m⟩⟩,
   one_ne_zero,(one_mul x).symm⟩
 have a:x≠0:=fun e=>b (Or.inl e)
 have d:m.val x<0:=lt_of_not_ge (fun e=>b (Or.inr e))
 have c:0<=m.val x⁻¹:=by
  have e:=m.prod (inv_ne_zero a) a
  rw[inv_mul_cancel₀ a,af2.one] at e
  linarith
 exact⟨⟨1,x⁻¹,Or.inr (af2.one m).ge,Or.inr c,Or.inl ⟨one_ne_zero,af2.one m⟩⟩,
  inv_ne_zero a,(inv_mul_cancel₀ a).symm⟩
structure Fac (m:Measure L) (p:L[X][X]) (d:ℕ) where
 α:Fin d-> aAk m
 z:E
 nz:z≠0
 val: ∀u v:E,v≠0->form (p.map ι) d u v=z*∏i,(u*(α i).y-v*(α i).x)
variable {m} {p:L[X][X]} {d:ℕ}
structure iJW (h:Fac m p d):Prop where
 fin: ∀i,(h.α i).y≠0
 zero: ∀i,(p.map ι).eval ((h.α i).x/(h.α i).y)=0
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree<=e ->
  ι (resultant p q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
lemma fQt (m:Measure L) (z:p≠0) (A:p.natDegree=d):
  ∃h:Fac m p d,iJW h:=by
 let f:=p.map ι
 have c:f.natDegree=d:=(natDegree_map_eq_of_injective b1Y _).trans A
 have w:f.leadingCoeff≠0:=by
  unfold f
  rw[leadingCoeff_map_of_injective b1Y]
  exact a0H (leadingCoeff_ne_zero.mpr z)
 have g:=IsAlgClosed.splits f
 obtain⟨r,s⟩:=indexed f.roots (g.natDegree_eq_card_roots.symm.trans c)
 have b:f=C f.leadingCoeff * ∏i,(X-C (r i)):=
  g.eq_prod_roots.trans (congrArg (C f.leadingCoeff * ·) (hBE s _))
 choose a af ae using fun i=>normal m (r i)
 have o (i):(a i).x/(a i).y=r i:=by
  rw[ae];field_simp[af]
 let D:=∏i,(a i).y
 have t:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>af i
 have j (u v:E) (vn:v≠0):
   form f d u v=f.leadingCoeff/D*∏i,(u*(a i).y-v*(a i).x):=by
  rw[a5s f d u v vn c.le]
  have k:=congrArg (eval (u/v)) b
  simp only[eval_mul,eval_C,eval_prod,eval_sub,eval_X] at k
  rw[k]
  have e (i):u*(a i).y-v*(a i).x=((u/v-r i)*v)*(a i).y:=by
   rw[ae];field_simp
  simp only[e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _=_/D*(_*D)
  field_simp
 refine⟨⟨a,_,div_ne_zero w t,j⟩,af, ?_, ?_⟩
 ·intro i
  change f.eval ((a i).x/(a i).y)=0
  rw[o,b,eval_mul,eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
   (by simp))
 ·intro q e B
  change ι (resultant p q d e)=(f.leadingCoeff/D)^e*∏i,form (q.map ι) e (a i).x (a i).y
  have l:(q.map ι).natDegree<=e:=natDegree_map_le.trans B
  have n:=resultant_eq_prod_eval f (q.map ι) e l g
  rw[c,hBE s] at n
  rw[<-resultant_map_map,n]
  simp only[fun i=>a5s (q.map ι) e (a i).x (a i).y (af i) l,o,
   Finset.prod_mul_distrib,Finset.prod_pow]
  change _=(_/D)^e*(D^e*_)
  rw[div_pow];field_simp
def HZ (m:Measure L):aAk m:=
 ⟨1,0,Or.inr (af2.one m).ge,Or.inl rfl,Or.inl ⟨one_ne_zero,af2.one m⟩⟩
lemma b05 (m:Measure L) (c:p≠0) (e:p.natDegree<=d):
  Nonempty (Fac m p d):=by
 obtain⟨h,_⟩:=fQt m c (rfl:p.natDegree=_)
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le e
 refine⟨⟨Fin.append h.α (fun _:Fin k=>HZ m),h.z,h.nz,?_⟩⟩
 intro u v a
 rw[Fin.prod_univ_add]
 simp only[Fin.append_left,Fin.append_right,HZ,mul_zero,mul_one,zero_sub,
  CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 rw[<-mul_assoc,<-h.val _ _ a]
 have b:=natDegree_map_eq_of_injective b1Y p
 rw[a5s _ _ _ _ a (b.le.trans (Nat.le_add_right _ _)),
  a5s _ _ _ _ a b.le,pow_add]
 ring
end
section
def seed (m:Measure L) (x:L):aAk m:=
 ⟨ι (C x),1,af2.Bk m _,Or.inr (af2.one m).ge,Or.inr ⟨one_ne_zero,af2.one m⟩⟩
lemma iOV (m:Measure L) {x y:L} (a:x≠y):
  (seed m x).det (seed m y)≠0/\m.val ((seed m x).det (seed m y))=0:=by
 have d:(seed m x).det (seed m y)=ι (C (x-y)):=by
  simp[seed,aAk.det]
 rw[d]
 have n:C (x-y)≠(0:L[X]):=C_ne_zero.mpr (sub_ne_zero.mpr a)
 refine⟨a0H n,?_⟩
 have b: ¬(C (x-y):L[X]).IsRoot 0:=by
  simp only[IsRoot,eval_C];exact sub_ne_zero.mpr a
 rw[m.Bk n,rootMultiplicity_eq_zero b,Nat.cast_zero]
variable {m:Measure L} {d:ℕ} {p:L[X][X]}
lemma outside [Infinite L] {A:Type} [Fintype A] (α:A-> aAk m):
  ∃x:L,∀i,(seed m x).det (α i)≠0/\m.val ((seed m x).det (α i))=0:=by
 let r (a:aAk m):aaY m:=⟨a,1,one_pos⟩
 let b (i:A):Set L:={x:L | 0<(r (seed m x)).depth (r (α i))}
 have d (i:A):(b i).Finite:=by
  apply Set.Subsingleton.finite
  intro x c y f
  by_contra h
  obtain⟨ne,z⟩:=iOV m h
  have e:0<(r (seed m x)).depth (r (seed m y)):=
   (aaY.aeH m).residue (u:=r (seed m x)) (z:=r (α i)) (v:=r (seed m y)) c f
  exact(not_lt.mpr z.le) (((r _).KI _).mp e |>.resolve_left ne)
 obtain⟨x,c⟩:=(Set.finite_iUnion d).exists_notMem
 refine⟨x,?_⟩
 intro i
 have h: ¬ 0<(r (seed m x)).depth (r (α i)):=
  fun e=>c (Set.mem_iUnion.mpr ⟨i,e⟩)
 rw[aaY.KI] at h
 have ne:(seed m x).det (α i)≠0:=fun e=>h (Or.inl e)
 exact⟨ne,le_antisymm (le_of_not_gt (fun e=>h (Or.inr e))) (((seed m x).ok _).val ne)⟩
namespace Fac
variable (h:Fac m p d)
lemma eze (u:aAk m) (a:u.y≠0):
 form (p.map ι) d u.x u.y=h.z*∏i,u.det (h.α i):=h.val _ _ a
lemma epI (u:aAk m) (e:u.y≠0)
  (a:form (p.map ι) d u.x u.y≠0):
  (∀i,u.det (h.α i)≠0)/\m.val (form (p.map ι) d u.x u.y)=
   m.val h.z+∑i,m.val (u.det (h.α i)):=by
 rw[h.eze u e] at a ⊢
 have b:=right_ne_zero_of_mul a
 have c:=Finset.prod_ne_zero_iff.mp b
 exact⟨fun i=>c i (Finset.mem_univ _),
  (m.prod h.nz b).trans (congrArg (m.val h.z+·) (af2.prod_val _ _ c))⟩
lemma nn [Infinite L]:0<=m.val h.z:=by
 obtain⟨x,a⟩:=outside h.α
 have n:(seed m x).y≠0:=one_ne_zero
 have c:=h.eze (seed m x) n
 have f:(∏i,(seed m x).det (h.α i))≠0:=Finset.prod_ne_zero_iff.mpr
  (fun i _=>(a i).1)
 have b:form (p.map ι) d (seed m x).x (seed m x).y ≠0:=by
  rw[c];exact mul_ne_zero h.nz f
 have r:af2 m (form (p.map ι) d (seed m x).x (seed m x).y) 0:=by
  change af2 m (form (p.map ι) d (ι (C x)) 1) 0
  simpa only[aGb,map_one] using af2.Bk m (form p d (C x) 1)
 have e:=r.val b
 rw[(h.epI _ n b).2] at e
 simpa only[fun i=>(a i).2,Finset.sum_const_zero,add_zero] using e
lemma jae (u:aAk m) (b:u.y≠0):
  af2 m (form (p.map ι) d u.x u.y) (m.val h.z):=by
 by_cases e:form (p.map ι) d u.x u.y=0
 ·exact Or.inl e
 rw[af2]
 right
 obtain⟨a,w⟩:=h.epI u b e
 rw[w]
 exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>(u.ok _).val (a i))
lemma vanish [Infinite L] (c:p.natDegree<=d) (v:0< m.val h.z):
  p.map (evalRingHom 0)=0:=by
 apply eq_of_infinite_eval_eq
 apply Set.infinite_univ.mono
 intro x _
 change (p.map (evalRingHom 0)).eval x=eval x (0:L[X])
 have e:(p.map (evalRingHom 0)).eval x=(p.eval (C x)).eval 0:=by
  simpa using eval_map_apply (p:=p) (evalRingHom 0) (C x)
 rw[e,eval_zero]
 have z:=h.jae (seed m x) one_ne_zero
 change af2 m (form (p.map ι) d (ι (C x)) 1) _ at z
 rw[bro _ _ _ (natDegree_map_le.trans c),eval_map_apply] at z
 by_cases a:p.eval (C x)=0
 ·rw[a,eval_zero]
 have b:=v.trans_le (z.val (a0H a))
 rw[m.Bk a,Nat.cast_pos,rootMultiplicity_pos a] at b
 exact b
end Fac
end
section
lemma iYH (m:Measure L) {A:Type} [Fintype A] (r:A->ℝ) (b:∀i,0< r i):
  ∃ t:E,t≠0/\0< m.val t/\∀i,m.val t< r i:=by
 obtain⟨n,d⟩:=exists_nat_gt (∑i,(r i)⁻¹)
 have a:0<(n:ℝ):=lt_of_le_of_lt (Finset.sum_nonneg fun i _=>(inv_pos.mpr (b i)).le) d
 obtain⟨t,c⟩:=IsAlgClosed.exists_pow_nat_eq (ι (X:L[X]))
  (n:=n) (by exact_mod_cast a)
 have g:t≠0:=by
  intro e
  rw[e,zero_pow (Nat.ne_of_gt (by exact_mod_cast a))] at c
  exact a0H X_ne_zero c.symm
 have v:(n:ℝ)*m.val t=1:=by
  rw[<-af2.f2C m g,c,m.Bk X_ne_zero]
  have x:(X:L[X]).rootMultiplicity 0=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[x,Nat.cast_one]
 refine⟨t,g,pos_of_mul_pos_right (v.symm ▸ zero_lt_one) a.le,?_⟩
 intro i
 have h:(r i)⁻¹<(n:ℝ):=lt_of_le_of_lt (Finset.single_le_sum
  (f:=fun i=>(r i)⁻¹) (fun j _=>(inv_pos.mpr (b j)).le) (Finset.mem_univ _)) d
 apply lt_of_mul_lt_mul_left _ a.le
 rw[v]
 exact(inv_lt_iff_one_lt_mul₀ (b i)).mp h
variable {m:Measure L}
lemma jaQ (u v:aaY m) (t w:E) (h:t≠0) (k:0< m.val t)
  (a:m.val t< u.depth v\/u.depth v<=0)
  (j:w≠0) (l:m.val w=0):
  u.pt.det v.pt+t*w≠0/\m.val (u.pt.det v.pt+t*w)=(aaY.aeH m).KI u v*m.val t:=by
 have d:m.val (t*w)=m.val t:=by rw[m.prod h j,l,add_zero]
 change _/\_=(if 0< u.depth v then (1:ℝ) else 0)*_
 rcases a with a|b
 ·rw[if_pos (k.trans a),one_mul,add_comm]
  have e:=af2.strict m (mul_ne_zero h j) (u.b1Q v) (by rwa [d])
  exact⟨e.1,e.2.trans d⟩
 ·have g:u.pt.det v.pt≠0:=by
   intro c;exact(not_lt.mpr b) ((u.KI v).mpr (Or.inl c))
  have f:m.val (u.pt.det v.pt)=0:=le_antisymm
   (le_of_not_gt fun q=>(not_lt.mpr b) ((u.KI v).mpr (Or.inr q))) ((u.pt.ok _).val g)
  rw[if_neg (not_lt.mpr b),zero_mul]
  have e:=af2.strict m g (show af2 m (t*w) (m.val t) from Or.inr d.ge) (by rwa [f])
  exact⟨e.1,e.2.trans f⟩
lemma eOE [Infinite L] (u:aaY m) {A:Type} [Fintype A] (β:A-> aaY m) (e:ℕ):
  ∃ (x y:E) (t:ℝ),y≠0/\af2 m x 0/\af2 m y 0/\0< t/\e*t<1 /\
   ∀i,(x*(β i).pt.y-y*(β i).pt.x)≠0 /\
    m.val (x*(β i).pt.y-y*(β i).pt.x)=(aaY.aeH m).KI u (β i)*t:=by
 let γ:Option A-> aaY m:=fun i=>i.elim ⟨HZ m,1,one_pos⟩ β
 let r:Option A->ℝ:=fun i=> if 0< u.depth (γ i) then u.depth (γ i) else 1
 let s:ℝ:=((e:ℝ)+1)⁻¹
 have n:0< s:=by unfold s;positivity
 obtain⟨t,o,f,k⟩:=iYH m (fun i=>min s (r i)) (fun i=>by
  apply lt_min n
  dsimp[r];split<;>first | assumption | exact one_pos)
 obtain⟨c,j⟩:=outside (fun i=>(γ i).pt)
 let a:=seed m c
 let x:=u.pt.x+t*a.x
 let y:=u.pt.y+t*a.y
 have d (i:Option A):(x*(γ i).pt.y-y*(γ i).pt.x)≠0 /\
    m.val (x*(γ i).pt.y-y*(γ i).pt.x)=(aaY.aeH m).KI u (γ i)*m.val t:=by
  rw[show x*(γ i).pt.y-y*(γ i).pt.x=u.pt.det (γ i).pt+t*(a.det (γ i).pt)
   by unfold x y aAk.det;ring]
  apply jaQ _ _ _ _ o f _ (j i).1 (j i).2
  obtain h|h:=lt_or_ge 0 (u.depth (γ i))
  ·left;simpa only[r,if_pos h] using (lt_min_iff.mp (k i)).2
  ·exact Or.inr h
 have q:y≠0:=by
  intro l
  have g:=(d none).1
  change x*0-y*1 ≠0 at g
  simp[l] at g
 have b:af2 m t 0:=Or.inr f.le
 refine⟨x,y,m.val t,q,u.pt.okx.add (b.dot a.okx),u.pt.oky.add (b.dot a.oky),
  f,?_,fun i=>d (some i)⟩
 have h:=(lt_min_iff.mp (k none)).1
 unfold s at h
 rw[<-one_div] at h;have v:=(lt_div_iff₀ (by positivity:0<(e:ℝ)+1)).mp h
 linarith
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
lemma congr_one (c:p.map (evalRingHom 0)=q.map (evalRingHom 0)) {x y:E}
  (d:af2 m x 0) (f:af2 m y 0) (n:ℕ):
  af2 m (form (p.map ι) n x y-form (q.map ι) n x y) 1:=by
 unfold form
 rw[<-Finset.sum_sub_distrib]
 apply af2.sum
 intro i _
 have b:(p.coeff i-q.coeff i).eval 0=0:=by
  have e:=congrArg (fun r:L[X]=>r.coeff i) c
  simpa [sub_eq_zero] using e
 have v:af2 m (ι (p.coeff i-q.coeff i)) 1:=by
  by_cases a:p.coeff i-q.coeff i=0
  ·left;rw[a,map_zero]
  right
  rw[m.Bk a]
  exact_mod_cast (rootMultiplicity_pos a).mpr (show IsRoot _ _ from b)
 rw[coeff_map,coeff_map,<-sub_mul,<-sub_mul,<-map_sub]
 exact((v.mul (d.pow i)).mul (f.pow (n-i))).mono (by simp)
namespace Fac
variable (h:Fac m p e)
def points (h:Fac m p e) (R:ℝ) (a:0< R) (i:Fin e):aaY m:=⟨h.α i,R,a⟩
lemma measure (u:aaY m) (R:ℝ) (b:0< R) {x y:E} (yn:y≠0) {t:ℝ}
  (w:∀i,(x*(h.α i).y-y*(h.α i).x)≠0 /\
    m.val (x*(h.α i).y-y*(h.α i).x)=(aaY.aeH m).KI u (h.points R b i)*t):
  form (p.map ι) e x y≠0 /\
  m.val (form (p.map ι) e x y)=m.val h.z+(aaY.aeH m).count u (h.points R b)*t:=by
 rw[h.val _ _ yn]
 have a:(∏i,(x*(h.α i).y-y*(h.α i).x))≠0:=
  Finset.prod_ne_zero_iff.mpr (fun i _=>(w i).1)
 refine⟨mul_ne_zero h.nz a,?_⟩
 rw[m.prod h.nz a,af2.prod_val _ _ (Finset.prod_ne_zero_iff.mp a)]
 simp only[aXj.count,Finset.sum_mul,fun i=>(w i).2]
lemma ceL [Infinite L] (a:p.natDegree<=e) (b:p.map (evalRingHom 0)≠0):
  m.val h.z=0:=
 le_antisymm (le_of_not_gt (fun e=>b (h.vanish a e))) h.nn
lemma abl [Infinite L] (c:Fac m q e)
  (s:p.natDegree<=e) (w:q.natDegree<=e)
  (k:p.map (evalRingHom 0)≠0)
  (g:q.map (evalRingHom 0)=p.map (evalRingHom 0))
  (u:aaY m) (R:ℝ) (a:0< R):
  (aaY.aeH m).count u (c.points R a)=(aaY.aeH m).count u (h.points R a):=by
 let b:Fin e ⊕ Fin e->aaY m:=Sum.elim (h.points R a) (c.points R a)
 obtain⟨x,y,t,r,A,B,l,z,j⟩:=eOE u b e
 obtain⟨n,v⟩:=h.measure u R a r (x:=x) (t:=t) (fun i=>j (Sum.inl i))
 have o:=(c.measure u R a r (x:=x) (t:=t) (fun i=>j (Sum.inr i))).2
 rw[h.ceL s k,zero_add] at v
 rw[c.ceL w (g.symm ▸ k),zero_add] at o
 have d:m.val (form (p.map ι) e x y)<1:=by
  rw[v]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right _ l.le) z
  suffices (aaY.aeH m).count u (h.points R a) <= ∑_i:Fin e,(1:ℝ) by simpa using this
  apply Finset.sum_le_sum
  intro i _
  unfold aXj.KI
  split<;>norm_num
 have f:=(af2.strict m n (congr_one g A B e) d).2
 rw[add_comm,sub_add_cancel,o,v] at f
 exact mul_right_cancel₀ l.ne' f
end Fac
end
section
lemma esi {R:Type} [CommRing R] (p:R[X]) (e:ℕ):
  form p e 1 0=p.coeff e:=by
 unfold form
 rw[Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
 ·simp
 intro i a b
 have:=Finset.mem_range.mp a
 rw[zero_pow (by omega:e-i≠0),mul_zero]
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
lemma Fac.fSv (h:Fac m p e) (u v:E):
  form (p.map ι) e u v=h.z*∏i,(u*(h.α i).y-v*(h.α i).x):=by
 let f:E[X]:=form ((p.map ι).map C) e (C u) X
 let b:E[X]:=C h.z * ∏i,(C (u*(h.α i).y)-X*C (h.α i).x)
 have c (x:E):f.eval x=form (p.map ι) e u x:=by
  change (evalRingHom x) f=_
  simp only[f,form,map_sum,map_mul,map_pow,coeff_map,coe_evalRingHom,eval_C,eval_X]
 have a (x:E):b.eval x=h.z*∏i,(u*(h.α i).y-x*(h.α i).x):=by
  simp only[b,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
 have d:f=b:=by
  apply eq_of_infinite_eval_eq
  refine(Set.infinite_univ.diff (Set.finite_singleton (0:E))).mono ?_
  rintro x ⟨_,g⟩
  exact(c x).trans ((h.val _ _ g).trans (a x).symm)
 exact(c v).symm.trans ((congrArg (eval v) d).trans (a v))
variable {d:ℕ} {g:L[X][X]}
structure sV (h:Fac m g d):Prop where
 roots: ∀i,((h.α i).y≠0/\(g.map ι).eval ((h.α i).x/(h.α i).y)=0) \/
  (g.natDegree< d/\h.α i=HZ m)
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree<=e ->
  ι (resultant g q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
lemma a89 (m:Measure L) (c:g≠0) (b:g.natDegree<=d):
  ∃ h:Fac m g d,sV h:=by
 obtain⟨h,t⟩:=fQt m c (rfl:g.natDegree=_)
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le b
 let α:Fin (g.natDegree+k)-> aAk m:=Fin.append h.α (fun _:Fin k=>HZ m)
 have f (i:Fin g.natDegree):α (Fin.castAdd k i)=h.α i:=by simp[α]
 have z (i:Fin k):α (Fin.natAdd g.natDegree i)=HZ m:=by simp[α]
 have val (u v:E) (vn:v≠0):form (g.map ι) (g.natDegree+k) u v=
   h.z*∏i,(u*(α i).y-v*(α i).x):=by
  rw[Fin.prod_univ_add]
  simp only[f,z,HZ,mul_zero,mul_one,zero_sub,
   CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw[<-mul_assoc,<-h.val _ _ vn]
  have a:=natDegree_map_eq_of_injective b1Y g
  rw[a5s _ _ _ _ vn (a.le.trans (Nat.le_add_right _ _)),
   a5s _ _ _ _ vn a.le,pow_add]
  ring
 refine⟨⟨α,h.z,h.nz,val⟩,?_,?_⟩
 ·intro i
  change ((α i).y≠0/\(g.map ι).eval ((α i).x/(α i).y)=0) \/
   (g.natDegree< g.natDegree+k/\α i=HZ m)
  cases i using Fin.addCases with
  | left i=>rw[f];exact Or.inl ⟨t.fin _,t.zero _⟩
  | right i=>exact Or.inr ⟨by have:=i.isLt;omega,z i⟩
 ·intro q e j
  change ι (resultant g q (g.natDegree+k) e)=h.z^e*
   ∏i,form (q.map ι) e (α i).x (α i).y
  rw[resultant_add_left_deg _ _ _ _ _ le_rfl,CharTwo.neg_eq,
   one_pow,one_mul,map_mul,map_pow,t.res q e j,Fin.prod_univ_add]
  simp only[f,z,HZ,esi,coeff_map,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
namespace Fac
variable (h:Fac m p e)
lemma upper (u:aaY m) (R:ℝ) (c:0< R)
  (b:form (p.map ι) e u.pt.x u.pt.y≠0):
  m.val h.z+∑i,u.depth (h.points R c i)<=m.val (form (p.map ι) e u.pt.x u.pt.y):=by
 have d:form (p.map ι) e u.pt.x u.pt.y=h.z*∏i,u.pt.det (h.α i):=h.fSv _ _
 rw[d] at b ⊢
 have a:=right_ne_zero_of_mul b
 have f (i:Fin e):=Finset.prod_ne_zero_iff.mp a i (Finset.mem_univ _)
 rw[m.prod h.nz a,af2.prod_val _ _ (Finset.prod_ne_zero_iff.mp a)]
 exact add_le_add_right (Finset.sum_le_sum (fun i _=>(u.b1Q (h.points R c i)).val (f i))) _
lemma lower [Infinite L] (u:aaY m) (r:u.pt.y≠0) (R:ℝ) (a:0< R)
  {t:ℝ} (w:t<=u.cap) (v:t<=R)
  (d:af2 m (form (p.map ι) e u.pt.x u.pt.y) t):
  t<=m.val h.z+∑i,u.depth (h.points R a i):=by
 by_contra! o
 have q (i:Fin e):u.depth (h.points R a i)< t:=by
  apply lt_of_le_of_lt _ o
  apply le_add_of_nonneg_of_le h.nn
  exact Finset.single_le_sum (f:=fun i=>u.depth (h.points R a i))
   (fun j _=>(aaY.aeH m).nn u (h.points R a j)) (Finset.mem_univ _)
 have b (i:Fin e):u.pt.det (h.α i)≠0 /\
   m.val (u.pt.det (h.α i))=u.depth (h.points R a i):=by
  have cap:t<=min u.cap (h.points R a i).cap:=le_min w v
  have k:u.pt.det (h.points R a i).pt≠0:=by
   intro c
   have l:=q i
   rw[aaY.depth,if_pos c] at l
   exact not_lt.mpr cap l
  have l:=q i
  rw[aaY.depth,if_neg k] at l ⊢
  have s:=(min_lt_iff.mp l).resolve_left (not_lt.mpr cap)
  exact⟨k,(min_eq_right (s.le.trans cap)).symm⟩
 have n:form (p.map ι) e u.pt.x u.pt.y≠0:=by
  rw[h.eze _ r]
  exact mul_ne_zero h.nz (Finset.prod_ne_zero_iff.mpr (fun i _=>(b i).1))
 have g:=d.val n
 rw[(h.epI _ r n).2] at g
 simp only[fun i=>(b i).2] at g
 exact not_lt.mpr g o
end Fac
lemma OT {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:sV h)
  (c:p.natDegree<=e)
  (f:resultant g p d e ≠0):
  (∀j,form (p.map ι) e (h.α j).x (h.α j).y ≠0) /\
  ((resultant g p d e).rootMultiplicity 0:ℝ)=
   m.val h.z*(Fintype.card (Fin e):ℝ)+∑j,m.val (form (p.map ι) e (h.α j).x (h.α j).y):=by
 have n:=a0H f
 rw[r.res p e c] at n
 have a:=right_ne_zero_of_mul n
 have b:=Finset.prod_ne_zero_iff.mp a
 refine⟨fun i=>b i (Finset.mem_univ _),?_⟩
 rw[<-m.Bk f,r.res p e c,m.prod (pow_ne_zero _ h.nz) a,af2.prod_val _ _ b,
  af2.f2C m h.nz,Fintype.card_fin,mul_comm (e:ℝ)]
lemma jjr {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:sV h)
  (k:p.natDegree<=e) (l:q.natDegree<=e) (c:g∣q-p) (top:g.natDegree< d-> q.coeff e=p.coeff e) (i:Fin d):
  form (q.map ι) e (h.α i).x (h.α i).y =
  form (p.map ι) e (h.α i).x (h.α i).y:=by
 rcases r.roots i with ⟨a,zero⟩ | ⟨j,b⟩
 case inr=>
  rw[b]
  simp only[HZ,esi,coeff_map,top j]
 rw[a5s _ _ _ _ a (natDegree_map_le.trans l),
  a5s _ _ _ _ a (natDegree_map_le.trans k)]
 obtain⟨z,f⟩:=c
 rw[sub_eq_iff_eq_add.mp f,Polynomial.map_add,Polynomial.map_mul,
  eval_add,eval_mul,zero,zero_mul,zero_add]
end
section
lemma normalized (m:Measure L) {p:L[X]} (a:p.eval 0≠0):
  ι p≠0/\m.val (ι p)=0:=by
 have n:p≠0:=by intro e;simp[e] at a
 exact⟨a0H n,by rw[m.Bk n,rootMultiplicity_eq_zero a,Nat.cast_zero]⟩
lemma bzW (m:Measure L) {p:L[X]} {n:ℕ} (a:X^n∣p):
  af2 m (ι p) (n:ℝ):=by
 obtain⟨q,rfl⟩:=a
 have v:af2 m (ι (X:L[X])) 1:=by
  right
  rw[m.Bk X_ne_zero]
  have z:((X:L[X]).rootMultiplicity 0)=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[z,Nat.cast_one]
 rw[map_mul,map_pow]
 exact((v.pow n).mul (af2.Bk m q)).mono (by simp)
namespace aiO
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:aiO g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
def tag (v:aiO g B d e P Q a k M) (m:Measure L) (b:∀i,0< M i) (i:I):aaY m:=
 ⟨⟨ι (P i),ι (Q i),af2.Bk m _,af2.Bk m _,
  (v.pq i).imp (normalized m) (normalized m)⟩,(M i:ℝ),by exact_mod_cast b i⟩
lemma det (i j:I):
  (v.tag m pos i).pt.det (v.tag m pos j).pt=ι (P i*Q j-Q i*P j):=by
 simp[tag,aAk.det]
lemma depth (i j:I):
  (v.tag m pos i).depth (v.tag m pos j)=kernel P Q M i j:=by
 unfold aaY.depth kernel
 rw[v.det]
 change (if _ then min (M i:ℝ) (M j:ℝ) else min (min (M i:ℝ) (M j:ℝ)) _)=_
 by_cases n:P i*Q j-Q i*P j=0
 ·simp[n]
 rw[if_neg (a0H n),if_neg n,m.Bk n];simp[min_assoc]
lemma meet (i j:I) (h:0<(v.tag m pos i).depth (v.tag m pos j)):
  (P i*Q j-Q i*P j).eval 0=0:=by
 rw[aaY.KI,v.det] at h
 by_contra n
 exact(not_lt.mpr (normalized m n).2.le) (h.resolve_left (normalized m n).1)
lemma fn' (i:I):
  form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y ≠0:=by
 simpa only[aGb,tag] using a0H (v.fn i)
lemma value (i:I):
  m.val (form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y)=(a i:ℝ):=by
 change m.val (form (g.map ι) d (ι (P i)) (ι (Q i)))=_
 rw[<-aGb,m.Bk (v.fn i),v.eq i]
lemma exacts [Infinite L] (h:Fac m g d) {R:ℝ} (b:0< R)
  (f:∀i,(M i:ℝ)<=R) (i:I):
  (a i:ℝ)=m.val h.z+∑j,(v.tag m pos i).depth (h.points R b j):=by
 have c:(a i:ℝ)<=(M i:ℝ):=by exact_mod_cast (show a i<=M i by have e:=v.cap i;omega)
 have k:(v.tag m pos i).pt.y≠0:=a0H (v.qn i)
 apply le_antisymm (h.lower _ k _ b c (c.trans (f i)) (Or.inr (v.value m pos i).ge))
 exact(h.upper _ _ b (v.fn' m pos i)).trans (v.value m pos i).le
lemma ex6 [Infinite L] {R:ℝ} (q:0< R)
  (x:∀i,(M i:ℝ)<=R) (u:aaY m):
  ∃ b:L[X][X],b.natDegree<=e/\g∣b-B/\(g.natDegree< d-> b.coeff e=B.coeff e) /\
   ∀f:Fac m b e,(aaY.aeH m).dRS (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val f.z) (f.points R q):=by
 by_cases o:∃i,0< u.depth (v.tag m pos i)
 ·obtain⟨i,l⟩:=o
  obtain⟨b,bd,s,n,h⟩:=v.charge i
  refine⟨b,bd,s,n,?_⟩
  intro f j t
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have c:=aaY.sym u (v.tag m pos i)
   have r:=aaY.sym u (v.tag m pos j)
   exact(lt_min (l.trans_eq c) t).trans_le ((aaY.aeH m).tree _ u _)
  have cap:2*(a j:ℝ)+k j<=(M j:ℝ):=by exact_mod_cast v.cap j
  apply f.lower (v.tag m pos j) (a0H (v.qn j)) _ q cap (cap.trans (x j))
  have w:=bzW m (h j (v.meet m pos i j e))
  rw[aGb] at w
  push_cast at w
  exact w
 ·exact⟨B,v.bd,by simp,fun _=>rfl,fun _ i l=>(o ⟨i,l⟩).elim⟩
end aiO
end
namespace aiO
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:aiO g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
lemma bcF [Infinite L] (h:Fac m g d) {R:ℝ} (c:0< R)
  (t:∀i,(M i:ℝ)<=R) (x:0< m.val h.z):
  ∃β:Fin e-> aaY m,(aaY.aeH m).bBx (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 have vanish:=h.vanish v.gd x
 have l:=v.prim.resolve_left (not_not.mpr vanish)
 obtain⟨f⟩:=b05 m (show B≠0 by intro eq;simp[eq] at l) v.bd
 refine⟨f.points R c,?_⟩
 intro u
 obtain⟨q,n,r,w,j⟩:=v.ex6 m pos c t u
 have eq:q.map (evalRingHom 0)=B.map (evalRingHom 0):=by
  obtain⟨z,A⟩:=r
  rw[sub_eq_iff_eq_add.mp A,Polynomial.map_add,Polynomial.map_mul,vanish,zero_mul,zero_add]
 have o:=eq.trans_ne l
 obtain⟨b⟩:=b05 m (show q≠0 by intro s;simp[s] at o) n
 refine⟨b.points R c,?_,(f.abl b v.bd n l eq u R c).le⟩
 rw[<-b.ceL n o]
 exact j b
lemma bhI [Infinite L] (h:Fac m g d) (r:sV h) {R:ℝ} (b:0< R)
  (u:∀i,(M i:ℝ)<=R) (j:Fin d):
  (aaY.aeH m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R b j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)) (Fin e):=by
 obtain⟨q,o,s,l,c⟩:=v.ex6 m pos b u (h.points R b j)
 have change:=jjr h r v.bd o s l j
 have n:=(OT h r v.bd v.rn).1 j
 rw[<-change] at n ⊢
 obtain⟨f⟩:=b05 m (show q≠0 by intro t;simp[t,form] at n) o
 exact⟨m.val f.z,f.points R b,f.nn,c f,f.upper (h.points R b j) R b n⟩
lemma positive [Infinite L] [Fintype I] (v:aiO g B d e P Q a k M) (b:∀i,0< M i)
  {β:ℝ} (c:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) <=
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have l:0< R:=by unfold R;positivity
 have n (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have o:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 rw[o] at c ⊢
 exact(aaY.aeH m).MS (a:=fun i=>(a i:ℝ)) (F:=Fin e)
  (v.tag m b) (h.points R l) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m b h l n) (v.bhI m b h r l n)
  (v.bcF m b h l n) (OT h r v.bd v.rn).2.ge c s
end aiO
section
variable {I:Type} [Fintype I]
lemma trim (p:I-> Prop) [DecidablePred p] (f:I->ℝ) (a:∀i,¬p i-> f i=0):
  (∑i,f i)=∑i:Subtype p,f i:=by
 rw[<-Fintype.sum_subtype_add_sum_subtype p f]
 simp only[fun i:{i//¬p i}=>a i i.property,Finset.sum_const_zero,add_zero]
lemma Cover.restrict {D:I-> I->ℝ} {k:I->ℝ} {b:ℝ} (h:Cover D k b) (p:I-> Prop)
  [DecidablePred p]:
  Cover (fun i j:Subtype p=>D i j) (fun i=>k i) b:=by
 intro c
 let v:I->ℝ:=fun i=>if e:p i then c ⟨i,e⟩ else 0
 have g(i:Subtype p):v i=c i:=by simp[v,i.property]
 have z(i:I)(no:¬p i):v i=0:=by simp[v,no]
 have a (i:I):(∑j,D i j*v j) = ∑j:Subtype p,D i j*c j:=by
  rw[trim p _ (fun j l=>by simp[z j l])]
  simp only[g]
 have f:=h v
 rw[trim p (fun i=>v i*k i) (fun i d=>by simp[z i d]),
   trim p (fun i=>v i*(∑j,D i j*v j)) (fun i d=>by simp[z i d])] at f
 simpa only[a,g] using f
namespace aiO
variable {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a k M:I->ℕ}
lemma restrict (v:aiO g B d e P Q a k M) (p:I-> Prop):
  aiO g B d e (fun i:Subtype p=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i) (fun i=>M i):=by
 refine⟨v.gd,v.gn,v.bd,v.rn,v.prim,fun i=>v.qn i,fun i=>v.pq i,fun i=>v.fn i,
  fun i=>v.eq i,fun i=>v.cap i,?_⟩
 intro i
 obtain⟨z,c,h,b,f⟩:=v.charge i
 exact⟨z,c,h,b,fun j=>f j⟩
lemma OZ [Infinite L] (v:aiO g B d e P Q a k M)
  {β:ℝ} (b:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) <=
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 let p:=fun i=>0< M i
 letI:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
 have l (i:I) (hi:¬p i):4*(a i:ℝ)+k i=0:=by
  have c:=v.cap i
  rw[zero i hi] at c
  simp[show a i=0 by omega,show k i=0 by omega]
 have m (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have h (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
  trim p _ (fun j f=>by simp[kernel,zero j f])
 rw[trim p _ l,trim p _ m]
 simp only[h]
 exact(v.restrict p).positive (fun i=>i.property) (b.restrict p) s
end aiO
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end UnitBlockDarbouxPushBill51
section UnitBlockDarbouxPushResidues51
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace aoV
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:aoV w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
include h
lemma lVV (V:Finset L) (a:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V)
 (k:Option L-> I->ℕ) (b:Option L->ℝ) (s:ℝ)
 (c:∀x∈MA V,bWN w G J d e g B P Q k x)
 (o:∀x∈MA V,bHH w G d g P Q k x (b x)):
 2*s*(4*aPq G d Q+aHA V k)<=
  8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈MA V,b x)+
   s^2*(2*aPq G d Q+aHA V k+bn3 w Q):=by
 apply h.combine V a k b s
 intro x f
 exact(h.inputs x (c x f)).OZ (o x f) s
end aoV
section
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]}
section
def ald (w G:ℕ) (g:L[X][X]) (x:Option L):ℕ:=
 ((RG w G g x).coeff 0).rootMultiplicity 0
def aSx (w H J e:ℕ) (h B:L[X][X]) (x:Option L):ℕ:=
 (resultant (RG w H h x) (RG w J B x) 4 e).rootMultiplicity 0
def aoi (a p:I->ℕ) (u:ℕ):I->ℕ:=fun i=>3*a i+2*u+2*p i
def aDV (w G H:ℕ) (g h:L[X][X]) (P Q:I-> L[X]) (p:Option L-> I->ℕ) (x:Option L):=
 kernel (up w P Q x) (dn Q x) (aoi (agb w H 4 h P Q x) (p x) (ald w G g x))
structure Frame (w G H J e:ℕ) (g h B:L[X][X]) (P Q:I-> L[X]):Prop where
 sheet:aoV w G J 0 e g B P Q
 hd:h.natDegree=4
 hc:amw w H h
 rn:resultant h B 4 e ≠0
 fn:∀i,form h 4 (P i) (Q i)≠0
 ht:4*w<=H
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
lemma btC:aoV w H 0 4 0 h 1 P Q:=by
  have n:h≠0:=by intro z;have:=v.hd;rw[z,natDegree_zero] at this;omega
  refine⟨v.hd.le,Or.inl v.ht,n,by simp,v.hc,?_,Or.inr ⟨0,by simp,by simp⟩,
   by simp,fun _=>Or.inr (by simp),v.sheet.qn,v.sheet.pq,v.sheet.pd,v.fn,v.sheet.sep⟩
  intro i a
  by_cases r:i=0
  ·simp[r]
  exact(a (by simp[coeff_one,r])).elim
omit [CharP L 2] in
lemma nz:g.coeff 0≠0:=by
 have k:g.natDegree=0:=Nat.eq_zero_of_le_zero v.sheet.gd
 simpa only[k] using (show g.coeff g.natDegree≠0 from leadingCoeff_ne_zero.mpr v.sheet.gn)
omit [CharP L 2] in
lemma var_eq (x:Option L) (i:I):
 agb w G 0 g P Q x i=ald w G g x:=by
 simp[agb,ald,form]
lemma cVV [IsAlgClosed L] (V:Finset L) (a:(g.coeff 0).roots.toFinset⊆V):
 (∑x∈MA V,(ald w G g x:ℝ))=(G:ℝ):=by
 have b:(g.coeff 0).natDegree<=G:=by simpa using v.sheet.gc 0 v.nz
 simp_rw[ald,bdf,zero_mul,tsub_zero]
 exact_mod_cast eDc V v.nz b a
end Frame
end
section
open ukp
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
lemma fyN (x:Option L):resultant (RG w H h x) (RG w J B x) 4 e =
  uni (e*H+4*J-4*e*w) (resultant h B 4 e) x:=by
  cases x with
  | some x=>rw[RG,RG,resultant_map_map];rfl
  | none=>
   have u:=Nat.mul_le_mul_right e v.ht
   rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
   have b:H*e+J*4=e*H+4*J-4*e*w+w*(4*e):=by
    rw[show w*(4*e)=4*e*w by ring,Nat.sub_add_cancel (by omega)]
    ring
   have d:=(urX _ _ _ _ _ h B (aoV.bRV v.hc)
     (aoV.bRV v.sheet.bc) v.hd.le v.sheet.bd)
   exact efO _ _ _ _ _ _ _ _ v.hc v.sheet.bc d b
omit [CharP L 2] in
lemma b0j (x:Option L):
 resultant (RG w H h x) (RG w J B x) 4 e ≠0:=by
 rw[v.fyN];exact ay3 v.rn _ _
lemma dz7 [IsAlgClosed L] (V:Finset L):
  (∑x∈MA V,(aSx w H J e h B x:ℝ))<=(e:ℝ)*H+4*J-4*e*w:=by
  have u:=Nat.mul_le_mul_right e v.ht
  rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
  have m:4*e*w<=e*H+4*J:=by omega
  have d:=(urX _ _ _ _ _ h B (aoV.bRV v.hc)
     (aoV.bRV v.sheet.bc) v.hd.le v.sheet.bd)
  have b:=Nat.cast_le (α:=ℝ) |>.mpr (dzl V v.rn d)
  rw[Nat.cast_sub m,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at b
  simpa only[Nat.cast_ofNat,Nat.cast_sum,aSx,v.fyN] using b
end Frame
end
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
end Frame
section
def ad6 (a p:I->ℕ) (u j:ℕ):I->ℕ:=fun i=>aoi a p u i+j
def aWY (w G H:ℕ) (g h:L[X][X]) (P Q:I-> L[X]) (p:Option L-> I->ℕ)
 (a:Option L->ℕ) (x:Option L):=
 kernel (up w P Q x) (dn Q x) (ad6 (agb w H 4 h P Q x) (p x) (ald w G g x) (a x))
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
lemma ein (V:Finset L) (d:(g.coeff 0).roots.toFinset⊆V)
 (c:∀i,(form h 4 (P i) (Q i)).roots.toFinset⊆V) (p:Option L-> I->ℕ) (b:Option L->ℕ):
 (∑x∈MA V,∑i,∑j,aWY w G H g h P Q p b x i j)<=
 3*aPq H 4 Q+2*(Fintype.card I:ℝ)*G+2*aHA V p+(Fintype.card I:ℝ)*(∑x∈MA V,(b x:ℝ))+bn3 w Q:=by
 let k:=fun x i=>agb w H 4 h P Q x i+2*ald w G g x+2*p x i+b x
 have e:depth w H 4 h P Q k=aWY w G H g h P Q p b:=by
  funext x
  unfold depth aWY
  apply congrArg (kernel _ _)
  funext i
  unfold ad6 aoi cEm k
  omega
 have a:=v.btC.fQp V c k
 rw[e] at a
 apply a.trans
 have mk:aHA V k=aPq H 4 Q+(Fintype.card I:ℝ)*(2*G)+2*aHA V p+(Fintype.card I:ℝ)*(∑x∈MA V,(b x:ℝ)):=by
  simp only[aHA,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
   Finset.sum_const,Finset.card_univ,nsmul_eq_mul,<-Finset.mul_sum,v.btC.dH7 V c,v.cVV V d]
 rw[mk]
 exact le_of_eq (by ring)
end Frame
end
end
section
omit [CharP L 2] in
lemma aSB {h:L[X][X]} (g:h≠0):
 ∃ (c:ℕ) (H:L[X][X]),h=C (X^c)*H/\H.map (evalRingHom 0)≠0:=by
 suffices ∀n,∀p:L[X][X],p≠0-> p.leadingCoeff.natDegree=n->
   ∃ (c:ℕ) (H:L[X][X]),p=C (X^c)*H/\H.map (evalRingHom 0)≠0 from
  this _ h g rfl
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  intro p j d
  by_cases z:p.map (evalRingHom 0)=0
  case neg=>exact⟨0,p,by simp,z⟩
  have f:C (X:L[X])∣p:=by
   apply(C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   have b:=congrArg (·.coeff i) z
   rw[coeff_map,coe_evalRingHom,coeff_zero] at b
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
  obtain⟨u,rfl⟩:=f
  have a:=right_ne_zero_of_mul j
  rw[leadingCoeff_mul,leadingCoeff_C,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mpr a),
   natDegree_X] at d
  obtain⟨c,H,e,v⟩:=ih u.leadingCoeff.natDegree (by omega) u a rfl
  exact⟨c+1,H,by rw[pow_succ',map_mul,mul_assoc,e],v⟩
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I]
def row (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ) (i:I):ℝ:=
 ∑j,if r i j then c j else 0
def kO (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ) (s:Finset I):ℝ:=
 ∑i∈s,c i*row r c i
lemma cVj (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ)
  (m:∀{i j},r i j-> r j i) (a:∀{i j k},r i j-> r j k-> r i k)
  (s:Finset I) (b:∀i∈s,∀j,r i j-> j∈s) (x:I) (l:x∈s):
  kO r c s=(row r c x)^2+kO r c (s.filter (fun i=>¬r x i)):=by
 unfold kO
 rw[<-Finset.sum_filter_add_sum_filter_not s (r x)]
 congr 1
 have d:(s.filter (r x))=Finset.univ.filter (r x):=by
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  exact⟨fun h=>h.2,fun e=>⟨b x l i e,e⟩⟩
 have f:(∑i∈s.filter (r x),c i)=row r c x:=by rw[d,Finset.sum_filter];rfl
 rw[sq,<-f,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i g
 rw[f]
 have h:=(Finset.mem_filter.mp g).2
 have e:r i=r x:=funext fun j=>propext ⟨a h,a (m h)⟩
 congr 1
 apply Finset.sum_congr rfl
 intro j _
 simp[show r i j↔r x j by rw[e]]
lemma cqk (r:I-> I-> Prop) [DecidableRel r] (h:∀{i j k},r i j-> r j k-> r i k)
  (g:∀{i j},r i j-> r j i) (x:I)
  (s:Finset I) (c:∀i∈s,∀j,r i j-> j∈s):
  ∀i∈s.filter (fun i=>¬r x i),∀j,r i j-> j∈s.filter (fun i=>¬r x i):=by
 intro i d j b
 obtain⟨a,f⟩:=Finset.mem_filter.mp d
 exact Finset.mem_filter.mpr ⟨c i a _ b,fun e=>f (h e (g b))⟩
lemma bdZ (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ)
  (b:∀{i j},r i j-> r j i) (d:∀{i j k},r i j-> r j k-> r i k)
  (s:Finset I) (g:∀i∈s,∀j,r i j-> j∈s):0<=kO r c s:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
 by_cases split:∃i∈s,r i i
 ·obtain⟨i,a,l⟩:=split
  rw[cVj r c b d s g i a]
  refine add_nonneg (sq_nonneg _) (ih _ ?_ (cqk r d b i s g))
  exact⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f a)).2 l⟩
 ·apply le_of_eq
  symm
  apply Finset.sum_eq_zero
  intro i a
  have e (j:I):¬r i j:=fun h=>split ⟨i,a,d h (b h)⟩
  simp[row,e]
variable (P Q:I-> L[X]) (M:I->ℕ)
def TG (n:ℕ) (i j:I):Prop:=
 n< M i/\n< M j/\X^(n+1)∣P i*Q j-Q i*P j
lemma swap (n:ℕ) {i j:I} (h:TG P Q M n i j):TG P Q M n j i:=by
 refine⟨h.2.1,h.1,?_⟩
 rw[show P j*Q i-Q j*P i=-(P i*Q j-Q i*P j) by ring]
 exact dvd_neg.mpr h.2.2
lemma merge (n:ℕ) (c:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0) {i j k:I}
  (l:TG P Q M n i j) (r:TG P Q M n j k):TG P Q M n i k:=by
 refine⟨l.1,r.2.1,?_⟩
 have b (a:L[X]) (an:a.eval 0≠0):IsCoprime (X^(n+1)) a:=by
  apply IsCoprime.pow_left
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact an
 rcases c j with h|h
 ·apply(b _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (P k))
   (dvd_mul_of_dvd_left r.2.2 (P i)) using 1
  ring
 ·apply(b _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (Q k))
   (dvd_mul_of_dvd_left r.2.2 (Q i)) using 1
  ring
lemma decompose (i j:I) (b:ℕ) (h:M i<=b):
  kernel P Q M i j = ∑n∈Finset.range b,if TG P Q M n i j then (1:ℝ) else 0:=by
 let p:=P i*Q j-Q i*P j
 let d:=if p=0 then min (M i) (M j) else min (min (M i) (M j)) (p.rootMultiplicity 0)
 have g:d<=b:=by unfold d;split<;>omega
 have f:(Finset.range b).filter (fun n=>TG P Q M n i j)=Finset.range d:=by
  ext n
  rw[Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  unfold TG
  change n< b/\(n< M i/\n< M j/\X^(n+1)∣p)↔_
  by_cases c:p=0
  ·simp[c,d];omega
  have e:=le_rootMultiplicity_iff (n:=n+1) (a:=0) c
  rw[C_0,sub_zero] at e
  rw[<-e]
  unfold d
  rw[if_neg c]
  omega
 rw[<-Finset.sum_filter,f,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
 change ((if p=0 then (min (M i) (M j):ℕ) else (min (min (M i) (M j))
  (p.rootMultiplicity 0):ℕ)):ℝ)=_
 unfold d;split<;>rfl
set_option maxHeartbeats 270000 in
lemma initial (g:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (c:I->ℝ):kO (TG P Q M 0) c Finset.univ <=
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=1+∑i,M i
 have d (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have e (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (TG P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if TG P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (d i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>e i,Finset.sum_comm]
 refine Finset.single_le_sum (a:=0) (s:=Finset.range b) (f:=fun n=>kO (TG P Q M n) c Finset.univ) ?_ ?_
 ·intro n _
  exact bdZ (TG P Q M n) c (swap P Q M n) (merge P Q M n g)
   _ (fun _ _ _ _=>Finset.mem_univ _)
 ·exact Finset.mem_range.mpr (by unfold b;omega)
end
section
variable {I:Type} [Fintype I] {P Q:I-> L[X]} {M k:I->ℕ}
lemma hHT (q:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (mk:∀i,k i<=M i) (x:L) (a:ℕ)
  (o:∀i,k i=if (P i).eval 0=x*(Q i).eval 0 then a else 0):
  Cover (kernel P Q M) (fun i=>(k i:ℝ)) ((a:ℝ)^2):=by
 intro c
 apply le_trans _ (add_le_add_right (initial P Q M q c) _)
 have l:=@swap _ _ _ I _ P Q M 0
 have m:=@merge _ _ _ I _ P Q M 0 q
 let r:=TG P Q M 0
 have b:∀i∈(Finset.univ:Finset I),∀j,r i j-> j∈(Finset.univ:Finset I):=
  fun _ _ _ _=>Finset.mem_univ _
 by_cases s:∃i,0< k i
 case neg=>
  have z(i:I):k i=0:=Nat.eq_zero_of_not_pos (fun e=>s ⟨i,e⟩)
  simp only[z,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact add_nonneg (sq_nonneg _) (bdZ r c l m _ b)
 obtain⟨i,f⟩:=s
 have v:=f.trans_le (mk i)
 rw[o i] at f
 split at f
 case isFalse=>omega
 rename_i e
 have w:(Q i).eval 0≠0:=by
  rcases q i with n|n
  ·exact right_ne_zero_of_mul (e ▸ n)
  exact n
 have d (j:I):(P j).eval 0=x*(Q j).eval 0↔r i j:=by
  have t:X^(0+1)∣P i*Q j-Q i*P j↔(P j).eval 0=x*(Q j).eval 0:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,e,
    sub_eq_zero,mul_comm x ((Q i).eval 0),mul_assoc]
   exact⟨fun h=>(mul_left_cancel₀ w h).symm,fun h=>by rw[h]⟩
  exact⟨fun h=>⟨v,f.trans_le (by simpa [o j,h] using mk j),t.mpr h⟩,
   fun h=>t.mp h.2.2⟩
 have u:(∑j,c j*(k j:ℝ))=row r c i*a:=by
  rw[row,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[o j]
  by_cases h:r i j
  ·simp[h,(d j).mpr h]
  simp[h,mt (d j).mp h]
 rw[u,cVj r c l m _ b i (Finset.mem_univ _)]
 have g:=bdZ r c l m _ (cqk r m l i _ b)
 nlinarith [sq_nonneg ((a:ℝ)+row r c i)]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {p a v:I->ℝ}
lemma Cover.a2C (b:Cover D p 1) (η:ℝ) (c:η≠0) (t:I->ℝ):
  0<=η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j):=by
 have h:=mul_nonneg (sq_nonneg η) (b (fun i=>t i/η))
 have a (i:I):(∑j,D i j*(t j/η))=(∑j,D i j*t j)/η:=by
  simp only[<- mul_div_assoc,<-Finset.sum_div]
 rw[show (η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j))=
  η^2*(1+2*(∑i,t i/η*p i)+∑i,t i/η*(∑j,D i j*(t j/η))) by
  simp only[a,mul_add,Finset.mul_sum,mul_one]
  congr 2
  ·apply Finset.sum_congr rfl
   intro i _
   field_simp
  ·funext i;rw[<- Finset.mul_sum];field_simp]
 exact h
lemma cdT (v:I->ℝ) (l:∀i j,D i j=D j i)
  (n:∀i,anL D v i=a i)
  (c r m η z:ℝ)
  (cap:∑i,v i*p i<=m)
  (d:∑i,(3*a i+c*p i)*v i<=r)
  (s:c<=6*η)
  (h:∀t:I->ℝ,0<=η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2+(c-6*η)*m<=r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have g (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-n i,anL,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have o:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-n]
  apply Finset.sum_congr rfl
  intro j _
  rw[l i j,mul_comm]
 have e:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have b:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have q (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[g];unfold t;ring
  simp only[q,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,o]
  ring
 have k:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,<-Finset.mul_sum]
 have f:=h t
 rw[k,b] at f
 rw[e] at d
 linarith only[f,d,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr s)]
end
section
variable {I:Type} {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ}
def KO (g:L[X][X]) (d:ℕ) (P Q:I-> L[X]) (p:I->ℕ) (w:ℕ):Prop:=
 (∀i,p i=0)\/∃T:L[X],form g d T 1≠0/\(form g d T 1).rootMultiplicity 0<=w /\
  ∀i,p i=if (P i).eval 0=T.eval 0*(Q i).eval 0 then 1 else 0
namespace KO
variable {w:ℕ}
lemma restrict (t:KO g d P Q p w) (r:I-> Prop):
  KO g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w:=by
 rcases t with h|⟨T,c,b,a⟩
 ·exact Or.inl fun i=>h i
 exact Or.inr ⟨T,c,b,fun i=>a i⟩
lemma upper [Fintype I] [Infinite L] (t:KO g d P Q p w)
  (v:aiO g B d e P Q a k M) (m:Measure L) (b:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (l:0< R)
  {u:ℝ} (H:0<=u) {r:I->ℝ} (C:∀i,0<=r i)
  (D:∀s,(aaY.aeH m).run (v.tag m b) r s <=
    m.val h.z+u+∑j,s.depth (h.points R l j)):
  ∑i,r i*p i<=w+u:=by
 rcases t with q|⟨T,n,G,o⟩
 ·simp[q];positivity
 let s:aaY m:=⟨⟨ι T,ι 1,af2.Bk m _,af2.Bk m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have A:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[<- aGb];exact a0H n
 have q:m.val h.z+∑j,s.depth (h.points R l j)<=(w:ℝ):=by
  apply(h.upper _ _ l A).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))<=_
  rw[<-aGb,m.Bk n];exact_mod_cast G
 apply le_trans _ ((D s).trans (by linarith only[q]))
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,o]
 apply mul_le_mul_of_nonneg_right _ (C i)
 split
 case isFalse=>simpa using (aaY.aeH m).nn s (v.tag m b i)
 rename_i e
 have f:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast b i
 rw[Nat.cast_one]
 apply(aaY.spec _ _ _).mpr
 refine⟨le_rfl,f,?_⟩
 change af2 m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[<-map_mul,<-map_mul,<-map_sub]
 have c:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using bzW m c
lemma covered [Fintype I] (t:KO g d P Q p w)
  (a:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (k:∀i,p i<=M i) (η:ℝ) (u:I->ℝ):
  0<=η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have b:0<=∑i,u i*(∑j,kernel P Q M i j*u j):=
  (bdZ (TG P Q M 0) u (swap P Q M 0) (merge P Q M 0 a)
   _ (fun _ _ _ _=>Finset.mem_univ _)).trans (initial P Q M a u)
 by_cases c:η=0
 ·simpa [c]
 rcases t with h|⟨T,_,_,f⟩
 ·simpa [h] using add_nonneg (sq_nonneg η) b
 have e:Cover (kernel P Q M) (fun i=>(p i:ℝ)) 1:=by
  simpa using hHT a k (T.eval 0) 1 f
 exact e.a2C η c u
end KO
end
section
variable {I:Type}
def aEi (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k:I->ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree<=e/\g∣B'-B/\B'.map (evalRingHom 0)=B.map (evalRingHom 0)/\(g.natDegree< d->B'.coeff e=B.coeff e) /\
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0 ->
   X^(2*a j+k j)∣form B' e (P j) (Q j)
namespace aiO
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:aiO g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
lemma irB (c:aEi g B d e P Q a k) [Infinite L] {R:ℝ} (r:0< R)
  (A:∀i,(M i:ℝ)<=R) (u:aaY m):
  ∃ b:L[X][X],b.natDegree<=e/\g∣b-B/\b.map (evalRingHom 0)=B.map (evalRingHom 0)/\(g.natDegree< d-> b.coeff e=B.coeff e) /\
   ∀h:Fac m b e,(aaY.aeH m).dRS (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h.z) (h.points R r):=by
 by_cases q:∃i,0< u.depth (v.tag m pos i)
 ·obtain⟨i,n⟩:=q
  obtain⟨b,bd,t,C,o,l⟩:=c i
  refine⟨b,bd,t,C,o,?_⟩
  intro h j x
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have f:=aaY.sym u (v.tag m pos i)
   have s:=aaY.sym u (v.tag m pos j)
   exact(lt_min (n.trans_eq f) x).trans_le ((aaY.aeH m).tree _ u _)
  have cap:2*(a j:ℝ)+k j<=(M j:ℝ):=by exact_mod_cast v.cap j
  apply h.lower (v.tag m pos j) (a0H (v.qn j)) _ r cap (cap.trans (A j))
  have w:=bzW m (l j (v.meet m pos i j e))
  rw[aGb] at w
  push_cast at w
  exact w
 ·exact⟨B,v.bd,by simp,rfl,fun _=>rfl,fun _ i n=>(q ⟨i,n⟩).elim⟩
lemma bOi [Infinite L] (b:aEi g B d e P Q a k) {R:ℝ} (j:0< R)
  (t:∀i,(M i:ℝ)<=R) (n:B.map (evalRingHom 0)≠0):
  ∃β:Fin e-> aaY m,(aaY.aeH m).bBx (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 obtain⟨f⟩:=b05 m (show B≠0 by intro c;simp[c] at n) v.bd
 refine⟨f.points R j,?_⟩
 intro u
 obtain⟨q,o,x,c,w,l⟩:=v.irB m pos b j t u
 have r:=c.trans_ne n
 obtain⟨h⟩:=b05 m (show q≠0 by intro s;simp[s] at r) o
 refine⟨h.points R j,?_,(f.abl h v.bd o n c u R j).le⟩
 rw[<-h.ceL o r]
 exact l h
end aiO
variable {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ}
lemma aEi.restrict (v:aEi g B d e P Q a k) (t:I-> Prop):
  aEi g B d e (fun i:Subtype t=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i):=by
 intro i
 obtain⟨z,f,l,c,b,h⟩:=v i
 exact⟨z,f,l,c,b,fun j=>h j⟩
end
namespace aiO
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w V c:ℕ}
lemma fO6 [Infinite L] (v:aiO g B d e P Q a k M) (b:∀i,0< M i)
  (T:∀i,p i<=M i) (n:KO g d P Q p w)
  (H:∀i,k i=a i+V+c*p i)
  (q:0< V-> B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ) (K:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have o:0< R:=by unfold R;positivity
 have u (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have t:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have G (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R o j):=by
  rw[v.exacts m b h o u i]
  change _=_ + ∑j,(v.tag m b i).depth (h.points R o j)
  ring
 have C:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,N,S,O,J⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R o) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn C) G (v.bhI m b h r o u)
  (by
   intro U
   by_cases A:0< V
   ·exact v.bOi m b (q A).2 o u (q A).1
   have W:V=0:=Nat.eq_zero_of_not_pos A
   exact v.bcF m b h o u (by simpa [W] using U))
 have s:=n.covered v.pq T η
 rw[t] at s ⊢
 refine cdT (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) S _ _ _ _ _ (n.upper v m b h o C N O) ?_ K s
 apply le_trans _ (J.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[H]
  push_cast
  exact le_of_eq (by ring)
 ·have t:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at t ⊢
  linarith only[t]
lemma hSM [Infinite L] (v:aiO g B d e P Q a k M)
  (n:∀i,p i<=M i) (f:KO g d P Q p w)
  (m:∀i,k i=a i+V+c*p i)
  (b:0< V-> B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ) (q:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have t (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have l:=v.cap i
  rw[m,zero i hi] at l
  simp[show a i=0 by omega,show V=0 by omega]
 have x (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have l:=n i;rw[zero i hi] at l
  simp[show p i=0 by omega]
 have u (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have s (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j o=>by simp[kernel,zero j o])
 rw[trim r _ t,trim r _ x,trim r _ u]
 simp only[s]
 exact(v.restrict r).fO6 (fun i=>i.property) (fun i=>n i) (f.restrict r)
  (fun i=>m i) (fun h=>⟨(b h).1,(b h).2.restrict r⟩) η z q
end aiO
section
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w V c u:ℕ}
def azl (a p:I->ℕ) (V c:ℕ):I->ℕ:=fun i=>a i+V+c*p i
structure aCt (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a p:I->ℕ) (w V c u:ℕ):Prop where
 aln:KO h 4 P Q p w
 hdeg:h.natDegree=4
 bdeg:B.natDegree<=e
 rn:resultant h B 4 e ≠0
 prim:h.map (evalRingHom 0)≠0\/(u=0/\B.map (evalRingHom 0)≠0)
 extra:0< V-> u=0/\B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
 raw: ∀i,X^(3*a i+V)∣form B e (P i) (Q i)
 fix:0< c -> ∃ A:L[X][X],(0< V-> C X∣A)/\(C (X^u)*B+h*A).natDegree<=e /\
  ∀i,0< p i-> X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
namespace aCt
variable (r:aCt h B e P Q a p w V c u)
include r
lemma deg:(C (X^u)*B).natDegree<=e:=
 (natDegree_C_mul_le _ _).trans r.bdeg
lemma k2Q (i:I):X^(3*a i+V)∣form (C (X^u)*B) e (P i) (Q i):=by
 have b:form (C (X^u)*B) e (P i) (Q i)=X^u*form B e (P i) (Q i):=by
  simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
 rw[b];exact dvd_mul_of_dvd_right (r.raw i) _
lemma abl {i j:I} (a:(P i*Q j-Q i*P j).eval 0=0):p i=p j:=by
 rcases r.aln with b|⟨T,_,_,c⟩
 ·rw[b,b]
 rw[c,c]
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at a
 split<;>split
 ·rfl
 ·rename_i u v
  have q:(Q i).eval 0≠0:=by
   rcases r.pq i with h|h
   ·exact right_ne_zero_of_mul (u ▸ h)
   exact h
  rw[u,mul_comm (T.eval 0),mul_assoc] at a
  exact(v (mul_left_cancel₀ q a.symm)).elim
 ·rename_i u v
  have q:(Q j).eval 0≠0:=by
   rcases r.pq j with h|h
   ·exact right_ne_zero_of_mul (v ▸ h)
   exact h
  rw[v,<-mul_assoc,mul_comm ((Q i).eval 0)] at a
  exact(u (mul_right_cancel₀ q a)).elim
 ·rfl
lemma cTS (i:I):
  ∃ B':L[X][X],B'.natDegree<=e/\h∣B'-C (X^u)*B /\
   (0< V-> B'.map (evalRingHom 0)=(C (X^u)*B).map (evalRingHom 0)) /\
   ∀j:I,(P i*Q j-Q i*P j).eval 0=0->
    X^(2*a j+azl a p V c j)∣form B' e (P j) (Q j):=by
 by_cases d:c=0\/p i=0
 ·refine⟨_,r.deg,by simp,fun _=>rfl,?_⟩
  intro j b
  rw[azl,<-r.abl b,show c*p i=0 from mul_eq_zero.mpr d,
   show 2*a j+(a j+V+0)=3*a j+V by omega]
  exact r.k2Q j
 push Not at d
 obtain⟨A,l,deg,g⟩:=r.fix (Nat.pos_of_ne_zero d.1)
 refine⟨_,deg,by simp,?_,?_⟩
 ·intro n
  obtain⟨z,rfl⟩:=l n
  simp
 intro j b
 have o:p j=1:=by
  rcases r.aln with m|⟨T,_,_,k⟩
  ·exact(d.2 (m i)).elim
  rw[<-r.abl b,k]
  split
  ·rfl
  rename_i f
  exact(d.2 (by rw[k,if_neg f])).elim
 rw[azl,o,mul_one,show 2*a j+(a j+V+c)=3*a j+V+c by omega]
 exact g j (by omega)
end aCt
end
namespace aCt
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w V c u:ℕ}
variable (r:aCt h B e P Q a p w V c u)
include r
lemma inputs (cap:∀i,3*a i+V+c*p i<=M i):
  aiO h (C (X^u)*B) 4 e P Q a (azl a p V c) M:=by
 refine⟨r.hdeg.le,?_,r.deg,?_,?_,r.qn,r.pq,r.fn,r.eq,?_,?_⟩
 ·intro j;have g:=r.hdeg;simp[j] at g
 ·rw[resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) r.rn
 ·rcases r.prim with h|⟨z,h⟩
  ·exact Or.inl h
  ·exact Or.inr (by simpa [z])
 ·intro i
  unfold azl;have l:=cap i;omega
 ·intro i
  obtain⟨A,d,f,_,b⟩:=r.cTS i
  exact⟨A,d,f,fun k=>False.elim ((not_lt.mpr r.hdeg.ge) k),b⟩
lemma aY0 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i<=M i) (t:∀i,p i<=M i)
  (η z:ℝ) (q:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have o (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 /\
   aEi h (C (X^u)*B) 4 e P Q a (azl a p V c):=by
  obtain⟨m,g⟩:=r.extra hv
  refine⟨by simpa [m] using g,?_⟩
  intro i
  obtain⟨A,f,l,x,d⟩:=r.cTS i
  exact⟨A,f,l,x hv,fun s=>False.elim ((not_lt.mpr r.hdeg.ge) s),d⟩
 have b:=v.hSM t r.aln (c:=c) (V:=V) (fun i=>rfl) o η z q
 have k:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,<-pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[k] at b
 push_cast at b
 exact b
end aCt
section
variable {I A:Type} [Fintype I] {P Q:I-> L[X]} {M p:I->ℕ}
variable {s:Finset A} {r:I-> A}
lemma gbI (a:∀i,r i∈s) (v:I->ℝ):
  (∑i,v i)=∑l∈s,∑i,if r i=l then v i else 0:=by
 rw[Finset.sum_comm]
 exact Finset.sum_congr rfl fun i _=>by simp[a i]
lemma iXE (m:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (f:∀i,0< M i) (g:∀i,r i∈s)
  (a:∀i j,r i=r j↔(P i*Q j-Q i*P j).eval 0=0)
  (b:A->ℝ) (v:I->ℝ):
  0<=(∑l∈s,b l^2)+2*(∑i,v i*b (r i))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let c:A->ℝ:=fun l=>∑i,if r i=l then v i else 0
 have d (i:I):row (TG P Q M 0) v i=c (r i):=by
  apply Finset.sum_congr rfl
  intro j _
  simp only[TG,f,true_and,Nat.zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
   <-a,show r j=r i↔r i=r j from eq_comm]
 have k:kO (TG P Q M 0) v Finset.univ=∑l∈s,c l^2:=by
  simp only[kO,d]
  rw[gbI g]
  apply Finset.sum_congr rfl
  intro l _
  rw[sq]
  change _=(∑i,if r i=l then v i else 0)*c l
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e:r i=l<;>simp[e]
 have h:(∑i,v i*b (r i))=∑l∈s,c l*b l:=by
  rw[gbI g]
  apply Finset.sum_congr rfl
  intro l _
  unfold c
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e:r i=l<;>simp[e]
 apply le_trans _ (add_le_add_right (initial P Q M m v) _)
 rw[k,h,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 exact Finset.sum_nonneg fun l _=>by nlinarith [sq_nonneg (b l+c l)]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {a p v:I->ℝ}
lemma hue (v:I->ℝ) (o:∀i j,D i j=D j i)
  (q:∀i,anL D v i=a i)
  (c r m η ζ z n:ℝ)
  (cap:∑i,v i*p i<=m)
  (d:∑i,(3*a i+c)*v i<=r)
  (w:c<=6*η+6*ζ)
  (l:(c-6*ζ)*(∑i,v i*p i)<=(c-6*ζ)*(∑i,v i))
  (h:∀t:I->ℝ,0<=(η+ζ)^2+n*ζ^2+2*(∑i,t i*(η*p i+ζ))+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+n*ζ^2)+(c-6*η-6*ζ)*m<=r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have g (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-q i,anL,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have s:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-q]
  apply Finset.sum_congr rfl
  intro j _
  rw[o i j,mul_comm]
 have e:(∑i,(3*a i+c)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have b:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have u (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[g];unfold t;ring
  simp only[u,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,s]
  ring
 have k:(∑i,t i*(η*p i+ζ))=
   η*(∑i,v i*p i)+ζ*(∑i,v i)-η*z*(∑i,p i)-ζ*z*(Fintype.card I:ℝ):=by
  simp only[<-show (∑_i:I,(1:ℝ))=Fintype.card I by simp,Finset.mul_sum,
   <-Finset.sum_add_distrib,<-Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold t;ring
 have f:=h t
 rw[k,b] at f
 rw[e] at d
 linarith only[f,d,l,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr w)]
end
section
variable {I A:Type} [Fintype I] {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c:ℕ}
structure bzr (P Q:I-> L[X]) (p:I->ℕ) (n:ℕ) where
 y:I-> L
 cols:Finset L
 root:L
 c0:root∈cols
 nc:cols.card<=n+1
 mem: ∀i,y i∈cols
 match': ∀i,p i=if y i=root then 1 else 0
 abl: ∀i j,y i=y j↔(P i*Q j-Q i*P j).eval 0=0
lemma bzr.gram {n:ℕ} (u:bzr P Q p n)
  (k:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (e:∀i,0< M i) (η ζ:ℝ) (v:I->ℝ):
  0<=(η+ζ)^2+(n:ℝ)*ζ^2+2*(∑i,v i*(η*p i+ζ))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let b:=fun x=>if x=u.root then η+ζ else ζ
 have c (i:I):b (u.y i)=η*p i+ζ:=by
  simp only[u.match',b]
  split<;>simp
 have a:=iXE k e u.mem u.abl b v
 simp only[c] at a
 have nc:(u.cols.erase u.root).card<=n:=by
  rw[Finset.card_erase_of_mem u.c0]
  have:=u.nc
  omega
 have d:((u.cols.erase u.root).card:ℝ)<=n:=by exact_mod_cast nc
 apply a.trans
 apply add_le_add_left
 apply add_le_add_left
 rw[<-Finset.add_sum_erase _ _ u.c0]
 have f:b u.root=η+ζ:=by simp[b]
 rw[f]
 apply add_le_add_right
 have g:(∑x∈u.cols.erase u.root,b x^2)=∑_x∈u.cols.erase u.root,ζ^2:=by
  exact Finset.sum_congr rfl fun x h=>by simp[b,(Finset.mem_erase.mp h).1]
 rw[g,Finset.sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right d (sq_nonneg _)
end
namespace aiO
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c n:ℕ}
lemma jmG [Infinite L] (v:aiO g B d e P Q a k M) (b:∀i,0< M i)
  (A:KO g d P Q p w) (u:bzr P Q p n)
  (U:∀i,k i=a i+c)
  (η ζ z:ℝ) (W:(c:ℝ)<=6*η+6*ζ)
  (s:(6*ζ<=(c:ℝ))\/∀i,p i=0-> a i=0):
  6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+(n:ℝ)*ζ^2)+((c:ℝ)-6*η-6*ζ)*w<=
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have H:0< R:=by unfold R;positivity
 have N (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have T:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 obtain⟨l,J,S,lu,V⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R H) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m b h H N) (v.bhI m b h r H N)
  (v.bcF m b h H N)
 have ul:∑i,l i*p i<=(w:ℝ):=by
  have q:=A.upper v m b h H (u:=0) le_rfl J (by simp only[add_zero];exact lu)
  simpa using q
 have C:=u.gram v.pq b η ζ
 rw[T] at C ⊢
 refine hue (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) S _ _ _ _ _ _ _ ul ?_ W ?_ C
 ·apply le_trans _ (V.trans (OT h r v.bd v.rn).2.ge)
  apply Finset.sum_le_sum
  intro i _
  rw[U]
  push_cast
  exact le_of_eq (by ring)
 rcases s with K|t
 ·apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr K)
  apply Finset.sum_le_sum
  intro i _
  rw[u.match']
  split<;>simp[J i]
 apply le_of_eq
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 by_cases G:u.y i=u.root
 ·simp[u.match',G]
 have z:a i=0:=t i (by simp[u.match',G])
 have O:l i=0:=by
  rcases(J i).eq_or_lt with q|q
  ·exact q.symm
  have o:0<(aaY.aeH m).run (v.tag m b) l (v.tag m b i):=
   lt_of_lt_of_le (mul_pos ((aaY.aeH m).self _) q) (Finset.single_le_sum
    (f:=fun j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j)*l j)
    (fun j _=>mul_nonneg ((aaY.aeH m).nn _ _) (J j)) (Finset.mem_univ _))
  simp[S,z] at o
 simp[O]
end aiO
section
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c u b:ℕ}
structure Wall (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ):Prop where
 hd:h.natDegree=4
 bd:B.natDegree<=e
 rn:resultant h B 4 e ≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
def avW (a:I->ℕ) (d:ℕ):I->ℕ:=fun i=>a i-d
lemma fqN (Q:L[X][X]) (n:ℕ) (u v t:L[X]):
  form (C t*Q) n u v=t*form Q n u v:=by
 simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
lemma fuj {u:L[X]} (b:u≠0) (n:ℕ):
  (X^n*u).rootMultiplicity 0=u.rootMultiplicity 0+n:=by
 simpa [mul_comm u] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=n) b
namespace Wall
variable (v:Wall h B e P Q a)
include v
lemma hn:h≠0:=by intro a;have:=v.hd;rw[a,natDegree_zero] at this;omega
lemma reduce (b:h=C (X^d)*H):
  Wall H B e P Q (avW a d)/\(∀i,a i=avW a d i+d) /\
  (resultant h B 4 e).rootMultiplicity 0=(resultant H B 4 e).rootMultiplicity 0+d*e:=by
 have fn(i:I):form H 4 (P i) (Q i)≠0:=by
  have:=v.fn i
  rw[b,fqN] at this
  exact right_ne_zero_of_mul this
 have eq(i:I):a i=(form H 4 (P i) (Q i)).rootMultiplicity 0+d:=by
  rw[v.eq,b,fqN,fuj (fn i)]
 have hn:=v.hn
 rw[b] at hn
 have hd:=v.hd
 rw[b,natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (right_ne_zero_of_mul hn),
  natDegree_C,zero_add] at hd
 have rn:=v.rn
 rw[b,resultant_C_mul_left,<-pow_mul] at rn
 have c:=right_ne_zero_of_mul rn
 refine⟨⟨hd,v.bd,c,v.qn,v.pq,fn,fun i=>by rw[avW,eq];omega⟩,
  fun i=>by rw[avW,eq];omega,?_⟩
 rw[b,resultant_C_mul_left,<-pow_mul,fuj c]
end Wall
end
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
lemma gas (f:L[X]) (x:L) (v:f.eval x=0) (d:f.derivative.eval x=0):
  (X-C x)^2∣f:=by
 obtain⟨P,e⟩:=dvd_iff_isRoot.mpr (show IsRoot f x from v)
 rw[e,derivative_mul] at d
 simp at d
 rw[e,pow_two]
 exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr d)
lemma ijv (f:L[X]) (x:L) (o:f≠0) (n:f.natDegree<=5)
  (q:(X-C x)^3∣f):
  (∃y,∀z,f.eval z=0-> z=x\/z=y) \/
  ((∃s:Finset L,x∈s/\s.card<=3/\∀z,f.eval z=0-> z∈s) /\
    ∀z,f.eval z=0-> z≠x-> f.derivative.eval z≠0):=by
 obtain⟨g,e⟩:=q
 have j:g≠0:=right_ne_zero_of_mul (e ▸ o)
 have v:g.natDegree<=2:=by
  rw[e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) j,
   natDegree_pow,natDegree_X_sub_C] at n
  omega
 by_cases a:∀z,f.eval z=0-> z≠x-> f.derivative.eval z≠0
 ·right
  refine⟨⟨insert x g.roots.toFinset,Finset.mem_insert_self _ _,?_,?_⟩,a⟩
  ·have h:=g.roots.toFinset_card_le
   have u:=g.card_roots'
   have c:=Finset.card_insert_le x g.roots.toFinset
   omega
  intro z b
  simp[e,sub_eq_zero] at b
  exact Finset.mem_insert.mpr (b.imp_right fun h=>Multiset.mem_toFinset.mpr ((mem_roots j).mpr h))
 push Not at a
 obtain⟨y,r,H,G⟩:=a
 have d:(X-C y)^2∣g:=by
  have m:IsCoprime (X-C y) (X-C x):=(irreducible_X_sub_C y).coprime_iff_not_dvd.mpr
   (fun h=>H (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
  have w:=gas _ _ r G
  rw[e] at w
  exact m.pow.dvd_of_dvd_mul_left w
 obtain⟨t,k⟩:=d
 have l:t≠0:=right_ne_zero_of_mul (k ▸ j)
 have D:t.natDegree=0:=by
  rw[k,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) l,
   natDegree_pow,natDegree_X_sub_C] at v
  omega
 left
 refine⟨y,?_⟩
 have u:=eq_C_of_natDegree_eq_zero D
 have B:t.coeff 0≠0:=by intro A;exact l (by rw[u,A,map_zero])
 intro z b
 rw[e,k,u] at b
 simpa [B,sub_eq_zero] using b
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end UnitBlockDarbouxPushResidues51
section UnitBlockDarbouxPushTaylor51
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I] (P Q:I-> L[X]) (M:I->ℕ)
set_option maxHeartbeats 630000 in
lemma lXN (g:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (c:I->ℝ):kO (TG P Q M 0) c Finset.univ+kO (TG P Q M 1) c Finset.univ <=
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=2+∑i,M i
 have a (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have d (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (TG P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if TG P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (a i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>d i,Finset.sum_comm]
 let f:=fun n=>kO (TG P Q M n) c Finset.univ
 have h:(∑n∈({0,1}:Finset ℕ),f n) <= ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n e
   simp only[Finset.mem_insert,Finset.mem_singleton] at e
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact bdZ (TG P Q M n) c (swap P Q M n) (merge P Q M n g)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_pair (by decide:0≠(1:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I-> L[X]} {M p:I->ℕ}
def uwB (P Q:I-> L[X]) (p:I->ℕ):Prop:=
 ∀i j,p i=1->p j=1->X^2∣P i*Q j-Q i*P j
def aHz (P Q:I-> L[X]) (p:I->ℕ) (k:ℕ):Prop:=
 ∃S:Finset L,S.card<=k/\∃l:I->L,(∀i,p i=1->l i∈S) /\
  ∀i j,p i=1->p j=1->l i=l j->X^2∣P i*Q j-Q i*P j
lemma uwB.fan (sh:uwB P Q p):aHz P Q p 1:=
 ⟨{0},by simp,fun _=>0,fun _ _=>by simp,fun i j u v _=>sh i j u v⟩
lemma aHz.restrict {k:ℕ} (sh:aHz P Q p k) (r:I->Prop):
 aHz (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) k:=by
 obtain⟨S,h,l,u,w⟩:=sh
 exact⟨S,h,fun i=>l i,fun i=>u i,fun i j=>w i j⟩
private lemma uAut (r:I->I->Prop) [DecidableRel r] (u:I->ℝ)
  (t:∀{i j},r i j-> r j i) (w:∀{i j k},r i j-> r j k-> r i k)
  (p:I->ℕ) (G:∀i,p i=0\/p i=1)
  (B:∀i j,p i=1-> r i j->p j=1) (l:I->L)
  (x:∀i j,p i=1->p j=1->l i=l j-> r i j)
  (a:ℝ) (s:Finset I) (g:∀i∈s,∀j,r i j->j∈s)
  (S:Finset L) (c:∀i∈s,p i=1->l i∈S):
  0<=(S.card:ℝ)*a^2+2*a*(∑i∈s,u i*p i)+kO r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,u i*p i)=0:=Finset.sum_eq_zero fun i b=>by
   rw[(G i).resolve_right (fun z=>h ⟨i,b,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (by positivity) (bdZ r u t w s g)
 obtain⟨i,b,d⟩:=h
 have D:=x i i d d rfl
 have q:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f b)).2 D⟩
 have m:=ih _ q (cqk r w t i s g) (S.erase (l i)) (by
  intro j o A
  obtain⟨o,n⟩:=Finset.mem_filter.mp o
  exact Finset.mem_erase.mpr ⟨fun y=>n (x i j d A y.symm),c j o A⟩)
 have C:(∑j∈s.filter (r i),u j*p j)=row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact⟨And.right,fun v=>⟨g i b j v,v⟩⟩
  rw[e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp[B i j d v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (c i b d)).symm
 rw[cVj r u t w s g i b,<-Finset.sum_filter_add_sum_filter_not s (r i),C,card]
 linarith only[m,sq_nonneg (a+row r u i)]
lemma ux5 {g:L[X][X]} {d w k:ℕ} (t:KO g d P Q p w)
  (r:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (q:∀i,2*p i<=M i) (sh:aHz P Q p k) (K:k=1\/k=5\/k=3\/k=2) (η:ℝ) (u:I->ℝ):
  0<=η^2*((k:ℝ)/(k+1))+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have A:∃x:L,∀i,p i=1->(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact⟨0,fun i hi=>by simp[h] at hi⟩
  exact⟨T.eval 0,fun i hi=>by by_contra C;simp[e,C] at hi⟩
 obtain⟨x,G⟩:=A
 have H(i:I):p i=0\/p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have D(n:ℕ)(i j:I)(m:p i=1)(s:TG P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at m
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra C;simp[e,C] at m
  have N:(Q i).eval 0≠0:=by
   rcases r i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ N b).symm]
 have f(a:ℝ):0<=1*a^2+2*a*(∑i,u i*p i)+kO (TG P Q M 0) u Finset.univ:=by
  have z:=uAut (TG P Q M 0) u (swap P Q M 0) (merge P Q M 0 r) p H (D 0)
    (fun _=>(0:L)) (by
     intro i j m B _
     have:=q i
     have:=q j
     refine⟨by omega,by omega,?_⟩
     rw[zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,G i m,G j B]
     ring) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only[Finset.card_singleton,Nat.cast_one] using z
 obtain⟨S,O,l,s,J⟩:=sh
 have c(a:ℝ):0<=(k:ℝ)*a^2+2*a*(∑i,u i*p i)+kO (TG P Q M 1) u Finset.univ:=by
  have z:=uAut (TG P Q M 1) u (swap P Q M 1) (merge P Q M 1 r) p H (D 1)
    l (by
     intro i j m B A
     have:=q i
     have:=q j
     exact⟨by omega,by omega,J i j m B A⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) S
     (fun i _=>s i)
  linarith only[z,mul_le_mul_of_nonneg_right (show (S.card:ℝ)<=k by exact_mod_cast O) (sq_nonneg a)]
 have v:=lXN P Q M r u
 rcases K with h|h|h|h<;>subst k<;>norm_num at c ⊢
 ·linarith only[v,f (η/2),c (η/2)]
 ·linarith only[v,f (5*η/6),c (η/6)]
 ·linarith only[v,f (3*η/4),c (η/4)]
 ·linarith only[v,f (2*η/3),c (η/3)]
end
section
variable {I:Type} {g B:L[X][X]} {d e w:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ} {W:ℝ}
def u3j (g:L[X][X]) (d:ℕ) (P Q:I-> L[X]) (p:I->ℕ) (w:ℕ) (W:ℝ):Prop:=
 (w:ℝ)<=W\/(0<=W/\∀i,p i=1->∃T:L[X],form g d T 1≠0/\((form g d T 1).rootMultiplicity 0:ℝ)<=2*W /\
  ∀j,p j=1->X^2∣T*Q j-P j)
lemma u3j.restrict (u:u3j g d P Q p w W) (r:I->Prop):
 u3j g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w W:=by
 rcases u with h|⟨b,q⟩
 ·exact .inl h
 refine .inr ⟨b,fun i a=>?_⟩
 obtain⟨T,h,k,e⟩:=q i a
 exact⟨T,h,k,fun j=>e j⟩
lemma KO.meI [Fintype I] [Infinite L] (t:KO g d P Q p w)
  (O:∀i,2*p i<=M i) (b:u3j g d P Q p w W)
  (v:aiO g B d e P Q a k M) (m:Measure L) (c:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (f:0< R)
  {u:ℝ} (n:0<=u) {r:I->ℝ} (C:∀i,0<=r i)
  (D:∀s,(aaY.aeH m).run (v.tag m c) r s <=
    m.val h.z+u+∑j,s.depth (h.points R f j)):
  ∑i,r i*p i<=W+u:=by
 rcases b with V|⟨nn,U⟩
 ·exact(t.upper v m c h f n C D).trans (by gcongr)
 by_cases zero:∀i,p i=0
 ·simp[zero,add_nonneg nn n]
 push Not at zero
 obtain⟨j,K⟩:=zero
 have A(i:I):p i=0\/p i=1:=by
  rcases t with a|⟨_,_,_,e⟩
  ·exact .inl (a i)
  rw[e];split <;>simp
 obtain⟨T,G,S,H⟩:=U j ((A j).resolve_left K)
 let s:aaY m:=⟨⟨ι T,ι 1,af2.Bk m _,af2.Bk m _,
   Or.inr (normalized m (by simp))⟩,2,by norm_num⟩
 have N:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[<- aGb];exact a0H G
 have q:m.val h.z+∑j,s.depth (h.points R f j)<=2*W:=by
  apply(h.upper _ _ f N).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))<=_
  rw[<-aGb,m.Bk G];exact S
 have y:2*(∑i,r i*p i)<=(aaY.aeH m).run (v.tag m c) r s:=by
  rw[Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm (r i),<-mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (C i)
  rcases A i with J|o
  ·simpa [J] using (aaY.aeH m).nn s (v.tag m c i)
  have l:(2:ℝ)<=(M i:ℝ):=by exact_mod_cast (show 2<=M i by have:=O i;omega)
  rw[o,Nat.cast_one,mul_one]
  apply(aaY.spec _ _ _).mpr
  refine⟨le_rfl,l,?_⟩
  change af2 m (ι T*ι (Q i)-ι 1*ι (P i)) 2
  rw[<-map_mul,<-map_mul,<-map_sub,one_mul]
  simpa using bzW m (H i o)
 linarith only[y,D s,q,n]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {p a v:I->ℝ}
lemma u1G (v:I->ℝ) (l:∀i j,D i j=D j i)
  (n:∀i,anL D v i=a i)
  (c r m η z ρ:ℝ)
  (cap:∑i,v i*p i<=m)
  (d:∑i,(3*a i+c*p i)*v i<=r)
  (s:c<=6*η)
  (h:∀t:I->ℝ,0<=η^2*ρ+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2*ρ+(c-6*η)*m<=r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have g (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-n i,anL,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have o:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-n]
  apply Finset.sum_congr rfl
  intro j _
  rw[l i j,mul_comm]
 have e:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have b:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have q (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[g];unfold t;ring
  simp only[q,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,o]
  ring
 have k:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,<-Finset.mul_sum]
 have f:=h t
 rw[k,b] at f
 rw[e] at d
 linarith only[f,d,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr s)]
end
namespace aiO
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w V c:ℕ}
lemma mLa [Infinite L] (v:aiO g B d e P Q a k M) (n:∀i,0< M i)
  (G:∀i,2*p i<=M i) {m:ℕ} {W:ℝ} (sh:aHz P Q p m) (nk:m=1\/m=5\/m=3\/m=2) (b:u3j g d P Q p w W) (o:KO g d P Q p w)
  (K:∀i,k i=a i+V+c*p i)
  (s:0< V-> B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ) (O:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have q:0< R:=by unfold R;positivity
 have A (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have u:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j):=by
  ext i j;exact(v.depth m n i j).symm
 have J (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m n i) (h.points R q j):=by
  rw[v.exacts m n h q A i]
  change _=_ + ∑j,(v.tag m n i).depth (h.points R q j)
  ring
 have H:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,S,U,T,N⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m n) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R q) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn H) J (v.bhI m n h r q A)
  (by
   intro up
   by_cases C:0< V
   ·exact v.bOi m n (s C).2 q A (s C).1
   have vv:V=0:=Nat.eq_zero_of_not_pos C
   exact v.bcF m n h q A (by simpa [vv] using up))
 have t:=ux5 o v.pq G sh nk η
 rw[u] at t ⊢
 refine u1G (D:=fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) U _ _ _ _ _ _ (o.meI G b v m n h q H S T) ?_ O t
 apply le_trans _ (N.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[K]
  push_cast
  exact le_of_eq (by ring)
 ·have u:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at u ⊢
  linarith only[u]
lemma mK2 [Infinite L] (v:aiO g B d e P Q a k M)
  (q:∀i,2*p i<=M i) {m:ℕ} {W:ℝ} (sh:aHz P Q p m) (u:m=1\/m=5\/m=3\/m=2) (b:u3j g d P Q p w W) (l:KO g d P Q p w)
  (o:∀i,k i=a i+V+c*p i)
  (f:0< V-> B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ) (t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have A (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have n:=v.cap i
  rw[o,zero i hi] at n
  simp[show a i=0 by omega,show V=0 by omega]
 have D (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have n:=q i;rw[zero i hi] at n
  simp[show p i=0 by omega]
 have C (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have x (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j s=>by simp[kernel,zero j s])
 rw[trim r _ A,trim r _ D,trim r _ C]
 simp only[x]
 exact(v.restrict r).mLa (fun i=>i.property) (fun i=>q i) (sh.restrict r) u (b.restrict r) (l.restrict r)
  (fun i=>o i) (fun h=>⟨(f h).1,(f h).2.restrict r⟩) η z t
end aiO
namespace aCt
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ} {w V c u:ℕ}
variable (r:aCt h B e P Q a p w V c u)
include r
lemma hSO [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i<=M i) (G:∀i,2*p i<=M i) {m:ℕ} {W:ℝ} (sh:aHz P Q p m) (D:m=1\/m=5\/m=3\/m=2) (b:u3j h 4 P Q p w W)
  (η z:ℝ) (t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have s (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 /\
   aEi h (C (X^u)*B) 4 e P Q a (azl a p V c):=by
  obtain⟨q,k⟩:=r.extra hv
  refine⟨by simpa [q] using k,?_⟩
  intro i
  obtain⟨A,g,o,H,f⟩:=r.cTS i
  exact⟨A,g,o,H hv,fun x=>False.elim ((not_lt.mpr r.hdeg.ge) x),f⟩
 have d:=v.mK2 G sh D b r.aln (c:=c) (V:=V) (fun i=>rfl) s η z t
 have l:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,<-pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[l] at d
 push_cast at d
 exact d
end aCt
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
structure bIo (P Q:I-> L[X]) (p:I->ℕ) (H:L[X][X]) (x:L) (d:ℕ) where
 y:I-> L
 f:L[X]
 n:f≠0
 b:f.natDegree<=5
 c:(X-C x)^3∣f
 v:d=1-> f.derivative=H.map (evalRingHom 0)
 t:d≠1-> f.derivative=0
 pt: ∀i,(P i).eval 0=y i*(Q i).eval 0/\(Q i).eval 0≠0/\f.eval (y i)=0
 hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
namespace bIo
variable {H B:L[X][X]} {x:L} {d e:ℕ} (u:bIo P Q p H x d)
lemma agree (i:I):p i=if u.y i=x then 1 else 0:=by
 rw[u.hit,(u.pt i).1,mul_left_inj' (u.pt i).2.1]
lemma abl (i j:I):u.y i=u.y j↔(P i*Q j-Q i*P j).eval 0=0:=by
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,(u.pt i).1,(u.pt j).1,mul_assoc,
  mul_left_comm ((Q i).eval 0),mul_left_inj' (mul_ne_zero (u.pt i).2.1 (u.pt j).2.1)]
lemma unique (d:u.f.derivative=0) (i:I):u.y i=x:=by
 obtain⟨g,a⟩:=u.c
 have e:g.eval x=0:=by
  let l:=X-C x
  have t:l^2≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have h:l^2*(g+l*g.derivative)=0:=by
   rw[a,show (X-C x)^3=l^2*l by unfold l;ring,
    mul_assoc,derivative_mul,VE.RA,derivative_mul] at d
   simpa [l] using d
  have r:=(mul_eq_zero.mp h).resolve_left t
  simpa [l] using congrArg (fun q:L[X]=>q.eval x) r
 by_contra j
 have m:(X-C x)^4∣u.f:=by
  rw[a,show (4:ℕ)=3+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr e)
 have o:=gas _ _ (u.pt i).2.2 (by rw[d,eval_zero])
 have k:IsCoprime (X-C x) (X-C (u.y i)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
   (fun h=>Ne.symm j (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
 have s:=natDegree_le_of_dvd (k.pow.mul_dvd m o) u.n
 rw[natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
   natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at s
 have:=u.b;omega
lemma iG0 (c:d=1) (v:Wall H B e P Q a) (i:I) (b:u.f.derivative.eval (u.y i)≠0):
  a i=0:=by
 rw[v.eq]
 apply rootMultiplicity_eq_zero
 have q:(Q i).eval 0≠0:=(u.pt i).2.1
 change (form H 4 (P i) (Q i)).eval 0≠0
 rw[u.v c] at b
 rw[<-coe_evalRingHom,aGb,coe_evalRingHom,a5s _ _ _ _ q (natDegree_map_le.trans v.hd.le),
  (u.pt i).1,mul_div_cancel_right₀ _ q]
 exact mul_ne_zero (pow_ne_zero _ q) b
include u
lemma eyc (v:Wall H B e P Q a):
  (d=1/\(Nonempty (bzr P Q p 1)\/(Nonempty (bzr P Q p 2)/\∀i,p i=0-> a i=0))) \/
  (d≠1/\Nonempty (bzr P Q p 0)/\∀i,p i=1):=by
 by_cases j:d=1
 case neg=>
  have g:=u.unique (u.t j)
  exact Or.inr ⟨j,⟨⟨u.y,{x},x,by simp,by simp,by simp[g],u.agree,u.abl⟩⟩,
   by simp[u.agree,g]⟩
 left
 refine⟨j,?_⟩
 rcases ijv u.f x u.n u.b u.c with ⟨y,h⟩|⟨⟨s,m,n,o⟩,k⟩
 ·have card:({x,y}:Finset L).card<=1+1:=by
   have:=Finset.card_insert_le x ({y}:Finset L)
   simpa using this
  left
  refine⟨⟨u.y,{x,y},x,by simp,card,?_,u.agree,u.abl⟩⟩
  exact fun i=>by simpa using h _ (u.pt i).2.2
 right
 refine⟨⟨⟨u.y,s,x,m,n,fun i=>o _ (u.pt i).2.2,u.agree,u.abl⟩⟩,?_⟩
 intro i l
 rw[u.agree] at l
 exact u.iG0 j v i (k _ (u.pt i).2.2 (by simpa using l))
end bIo
end
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
variable {h H:L[X][X]} {A B D:L[X]} {w d:ℕ} {x:L}
lemma dIe (a:h=C A*X^4+C B*X^2+C D) (u v:L[X]):
  h.eval (u+v)=h.eval u+(A*v^4+B*v^2):=by
 simp only[a,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 have b:(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul]
 rw[b,add_pow_char _ _ 2];ring
lemma fzh (d:h=C A*X^4+C B*X^2+C D)
  (c:X^2∣B->¬X^4∣h.eval (C x)):
  ∃T:L[X],T.eval 0=x/\¬X^4∣h.eval T:=by
 by_cases a:X^4∣h.eval (C x)
 case neg=>exact⟨C x,eval_C,a⟩
 refine⟨C x+X,by simp,fun b=>c ?_ a⟩
 rw[dIe d] at b
 have q:(X:L[X])^4∣B*X^2:=by
  exact(dvd_add_right (dvd_mul_of_dvd_right (dvd_refl _) A)).mp ((dvd_add_right a).mp b)
 rw[show (4:ℕ)=2+2 by decide,pow_add] at q
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
lemma dr6 (b:h=C A*X^4+C B*X^2+C D) (a:h=C (X^d)*H):
  H=C (H.coeff 4)*X^4+C (H.coeff 2)*X^2+C (H.coeff 0):=by
 apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (X_ne_zero (R:=L))))
 have e(j:ℕ):(X:L[X])^d*H.coeff j=(C A*X^4+C B*X^2+C D).coeff j:=by
  rw[<-coeff_C_mul,<-a,b]
 rw[<-a,b,mul_add,mul_add,<-mul_assoc,<-mul_assoc (C (X^d)) (C (H.coeff 2)),
  <-map_mul,<-map_mul,<-map_mul,e,e,e]
 simp[coeff_C_mul,coeff_X_pow,coeff_C]
lemma ce5 [Infinite L] (e:h=C A*X^4+C B*X^2+C D)
  (t:h.map (evalRingHom 0)≠0) (x:L):
  ∃T:L[X],T.eval 0=x/\¬X^5∣h.eval T:=by
 by_contra! o
 have a:=o (C x) (by simp)
 have b (s:L):X^5∣A*(C s*X)^4+B*(C s*X)^2:=by
  have q:=o (C x+C s*X) (by simp)
  rw[dIe e] at q
  exact(dvd_add_right a).mp q
 have c:X^5∣A*X^4+B*X^2:=by simpa using b 1
 obtain⟨s,g⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp at g
 have n:s^4-s^2≠0:=by
  rw[show s^4-s^2=s^2*(s-1)^2 by linear_combination CharTwo.two_eq_zero (R:=L)*(s^3-s^2)]
  exact mul_ne_zero (pow_ne_zero _ g.1) (pow_ne_zero _ (sub_ne_zero.mpr g.2))
 have k:X^5∣(A*C (s^4-s^2))*X^4:=by
  have d:=dvd_sub (b s) (dvd_mul_of_dvd_right c ((C s)^2))
  rwa [show A*(C s*X)^4+B*(C s*X)^2-C s^2*(A*X^4+B*X^2)=
   (A*C (s^4-s^2))*X^4 by rw[map_sub,map_pow,map_pow];ring] at d
 rw[show (5:ℕ)=1+4 by decide,pow_add,pow_one] at k
 have l:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp k
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_C] at l
 have j:=(mul_eq_zero.mp l).resolve_right n
 have r:X^3∣A*X^2+B:=by
  rw[show (5:ℕ)=3+2 by decide,pow_add,show A*X^4+B*X^2=(A*X^2+B)*X^2 by ring] at c
  exact(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp c
 have f:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(3:ℕ)≠0)).trans
  (by simpa using r:(X-C 0)^3∣A*X^2+B))
 simp[IsRoot] at f
 have m:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(5:ℕ)≠0)).trans
  (by simpa using a:(X-C 0)^5∣h.eval (C x)))
 simp[IsRoot,e,j,f] at m
 apply t
 simp[e,j,f,m]
lemma a4T (d:h.natDegree=4)
  (j:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (b:∃T:L[X],T.eval 0=x/\¬X^(w+1)∣h.eval T):KO h 4 P Q p w:=by
 obtain⟨T,c,e⟩:=b
 have f:h.eval T≠0:=by intro g;exact e (g ▸ dvd_zero _)
 have k:(h.eval T).rootMultiplicity 0<=w:=by
  by_contra! h
  apply e
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) f).mp h
 exact Or.inr ⟨T,by rwa [bro _ _ _ d.le],by rwa [bro _ _ _ d.le],
  fun i=>by rw[c,j]⟩
end
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c u b:ℕ}
def bAL (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ):Prop:=
 ∀x:L,∃A:L[X][X],(B+h*A).natDegree<=e /\
  ∀i,(P i).eval 0=x*(Q i).eval 0-> X^(3*a i+1)∣form (B+h*A) e (P i) (Q i)
lemma cvB (v:Wall h B e P Q a)
  (k:h=C (X^d)*H) (r:H.map (evalRingHom 0)≠0)
  (g:bAL h B e P Q a)
  (l:∀i,(Q i).eval 0≠0) (t:0< d) (s:c<=3*d+1):
  aiO H B 4 e P Q (avW a d) (fun i=>avW a d i+c) (ad6 a p 0 1):=by
 obtain⟨b,eq,_⟩:=v.reduce k
 refine⟨b.hd.le,b.hn,b.bd,b.rn,Or.inl r,b.qn,b.pq,b.fn,b.eq,?_,?_⟩
 ·intro i
  unfold ad6 aoi
  have:=eq i
  omega
 intro i
 let y:=(P i).eval 0/(Q i).eval 0
 obtain⟨A,n,o⟩:=g y
 refine⟨_,n,by rw[add_sub_cancel_left,k];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
  fun q=>False.elim ((not_lt.mpr b.hd.ge) q),?_⟩
 intro j f
 have m:(P j).eval 0=y*(Q j).eval 0:=by
  unfold y
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at f
  rw[div_mul_eq_mul_div,f,mul_div_cancel_left₀ _ (l i)]
 apply dvd_trans _ (o j m)
 apply pow_dvd_pow
 have:=eq j
 dsimp only
 omega
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
 {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ}
def nh3 (d:ℕ) (a:Prop):ℝ:=
 if d=0 then 55/4 else if d=1 then 28 else if a then 55/4*(3*(d:ℝ)-2)
 else if d=2 then 165/4 else 55/4*(3*(d:ℝ)-4)
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable {K:Type} [Field K] {g B:K[X][X]} {d e:ℕ}
lemma fRm (f:g.natDegree<=d) (bd:B.natDegree<=e)
 (z:resultant g B d e=0):
 ∃p q:K[X][X],p.degree< d/\q.degree< e/\g*q+B*p=0/\(p=0-> q≠0):=by
 have r:=(Matrix.exists_mulVec_eq_zero_iff (M:=sylvester g B d e)).mpr z
 obtain⟨v,m,j⟩:=r
 let b:=((degreeLT.basis K[X] d).prod (degreeLT.basis K[X] e)).reindex finSumFinEquiv
 let c:=degreeLT.basis K[X] (d+e)
 obtain⟨u,rfl⟩:=b.equivFun.surjective v
 have l:=LinearMap.toMatrix_mulVec_repr b c (sylvesterMap g B f bd) u
 change (LinearMap.toMatrix b c _).mulVec (b.equivFun u)=c.equivFun _ at l
 dsimp[b,c] at l
 dsimp[b] at j
 rw[toMatrix_sylvesterMap',j] at l
 have n:sylvesterMap g B f bd u=0:=c.equivFun.injective (by rw[map_zero];exact l.symm)
 refine⟨u.1.1,u.2.1,mem_degreeLT.mp u.1.2,mem_degreeLT.mp u.2.2,?_,?_⟩
 ·exact congrArg Subtype.val n
 intro a k
 have h:u=0:=Prod.ext (Subtype.ext a) (Subtype.ext k)
 exact m (by rw[h,map_zero])
lemma iYq (o:g≠0) (l:g.natDegree<=d) (bd:B.natDegree<=e)
  (top:g.natDegree=d\/B.natDegree=e/\B≠0) (c:IsRelPrime B g):
  resultant g B d e≠0:=by
  intro z
  obtain⟨p,q,s,v,h,r⟩:=fRm l bd z
  have f:p=0:=by
   rcases top with a|⟨a,b⟩
   ·by_contra j
    have t:g∣p:=c.symm.dvd_of_dvd_mul_left ⟨-q,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t j
    have n:=(natDegree_lt_iff_degree_lt j).mpr s
    omega
   have u:q=0:=by
    by_contra k
    have t:B∣q:=c.dvd_of_dvd_mul_left ⟨-p,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t k
    have n:=(natDegree_lt_iff_degree_lt k).mpr v
    omega
   rw[u,mul_zero,zero_add] at h
   exact(mul_eq_zero.mp h).resolve_left b
  rw[f,mul_zero,add_zero] at h
  exact r f ((mul_eq_zero.mp h).resolve_left o)
end
section
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]}
omit [CharP L 2] in
lemma fTG (c:IsRelPrime B g) (x:L):
 (g.map μ).map (evalRingHom x)≠0\/(B.map μ).map (evalRingHom x)≠0:=by
 by_contra! h
 have b (q:K[X][X]) (z:(q.map μ).map (evalRingHom x)=0):C (minpoly K x)∣q:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply minpoly.dvd
  have a:=congrArg (·.coeff i) z
  rw[coeff_map,coeff_map,coe_evalRingHom,coeff_zero] at a
  change ((q.coeff i).map ι).eval x=0 at a
  rw[eval_map] at a
  rw[aeval_def];exact a
 have u:=isUnit_C.mp (c (b B h.2) (b g h.1))
 letI:Algebra.IsIntegral K L:=Algebra.IsAlgebraic.isIntegral
 exact(minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=K) x)).ne' (natDegree_eq_zero_of_isUnit u)
omit [CharP L 2] [Algebra.IsAlgebraic K L] in
lemma fTU (f:g≠0) (c:IsRelPrime B g)
 {d e:ℕ} (b:(g.map μ).natDegree<=d) (bd:(B.map μ).natDegree<=e)
 (top:(g.map μ).natDegree=d\/(B.map μ).natDegree=e/\B.map μ≠0):
 resultant (g.map μ) (B.map μ) d e≠0:=by
 have a:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 rw[resultant_map_map]
 apply(_root_.map_ne_zero_iff μ a).mpr
 rw[natDegree_map_eq_of_injective a] at b bd
 apply iYq f b bd _ c
 rw[natDegree_map_eq_of_injective a,natDegree_map_eq_of_injective a] at top
 exact top.imp_right fun h=>⟨h.1,fun e=>h.2 (by rw[e,Polynomial.map_zero])⟩
end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I-> L[X]}
omit [CharP L 2] in
lemma cqv.assemble (a:cqv w t (g.map μ) (B.map μ)) (h:g≠0) (l:IsRelPrime B (g^2))
 (c:∀i,Q i≠0) (u:∀i,IsCoprime (P i) (Q i))
 (s:∀i,(P i).natDegree<=w+(Q i).natDegree)
 (k:∀i,V(ψ (P i)/ψ (Q i)) (g.map μ)≠0)
 (f:Function.Injective (fun i=>ψ (P i)/ψ (Q i))):
 aoV w a.G a.J a.d a.e (g.map μ) (B.map μ) P Q:=by
 have r:IsRelPrime B g:=l.of_dvd_right (dvd_pow_self _ (by decide))
 have n:g.map μ≠0:=fun z=>h (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
 have b:a.d*w<=a.G\/a.e*w<=a.J:=by
  rcases a.top with o|⟨m,_⟩
  ·left;rw[<-o];exact(cQn _ w).trans (aoV.bRV a.gc)
  right;rw[<-m];exact(cQn _ w).trans (aoV.bRV a.bc)
 exact⟨a.gd,b,n,a.bd,a.gc,a.bc,a.b4V,fTU h r a.gd a.bd a.top,
  fTG r,c,fun i=>cal (u i),s,fun i=>dC9 (c i) a.gd (k i),
  fun i j q=>f2x (c i) (c j) (fun e=>q (f e))⟩
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
lemma aUW (p:BiPoly L) (n:ℕ) (b:p.natDegree<=n) (a:Q≠0) (c:φ Q*y=φ P):
  φ (form p n P Q)=φ Q^n*V(y) p:=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr a
 rw[aGb,a5s _ _ _ _ q ((natDegree_map_le).trans b),<-c,mul_div_cancel_left₀ _ q,eval_map]
 rfl
include N in
lemma lpG (j:h.natDegree<=4) (g:f.natDegree<=5)
  (e:Q≠0) (c:φ Q*y=φ P) (a:V(y) h*d.d1 y=V(y) f):
  ∃A:L[X],φ Q^14*(V(y) h^3*d.d2 y)=φ A:=by
 let H:=form h 4 P Q
 let F:=form f 5 P Q
 refine⟨H^2*(H*(Q*hasseDeriv 2 P+hasseDeriv 2 Q*P)+hasseDeriv 1 Q*F),?_⟩
 have b:=congrArg d.d2 c
 rw[d.m2,N.map2,N.map1,N.map2] at b
 dsimp only[H,F]
 rw[map_mul,map_pow,map_add,map_mul,map_add,map_mul,map_mul,map_mul,aUW h 4 j e c,
  aUW f 5 g e c,<-c,<-a,<-b]
 linear_combination -(φ Q^12*V(y) h^2*(V(y) h*φ (hasseDeriv 2 Q)*φ Q*y+φ (hasseDeriv 1 Q)*φ Q*V(y) h*d.d1 y))*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 510000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
lemma iUX (t:h.natDegree<=4) (r:f.natDegree<=5) (s:g.natDegree<=m)
  (bd:B.natDegree<=e) (k:2*m+14<=e)
  (n:Q≠0) (o:φ Q*y=φ P) (c:V(y) h*d.d1 y=V(y) f)
  (b:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (q:X^a∣form g m P Q):
  X^(2*a)∣form B e P Q:=by
 obtain⟨A,u⟩:=lpG N t r n o c
 have l:(form g m P Q)^2∣form B e P Q:=by
  obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le k
  refine⟨A*Q^j,IsFractionRing.injective _ E ?_⟩
  rw[aUW B _ bd n o,map_mul,map_pow,map_mul,map_pow,aUW g _ s n o,b,<-u]
  rw[pow_add,pow_add,pow_mul]
  ring
 rw[mul_comm 2,pow_mul]
 exact dvd_trans (pow_dvd_pow_of_dvd q 2) l
lemma aTm {P:L[X]} {i:ℕ} (a:X^i∣P):high i (φ P):=by
 obtain⟨p,rfl⟩:=a
 exact⟨p,1,by simp,by simp⟩
lemma a1F {P:L[X]} {i:ℕ} (u:high i (φ P)):X^i∣P:=by
 obtain⟨a,b,d,e⟩:=u
 rw[<-map_mul] at e
 have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact d)
 exact c.pow_left.dvd_of_dvd_mul_left ⟨a,IsFractionRing.injective _ _ e⟩
lemma aGk {y:FractionRing L[X]} (f:Q.eval 0≠0) {i:ℕ} (d:high i (φ Q*y)):
  high i y:=by
 obtain⟨a,b,c,e⟩:=d
 exact⟨a,b*Q,by rw[eval_mul];exact mul_ne_zero c f,by rw[map_mul,mul_assoc,e]⟩
include N in
lemma usU (g:high 0 y):high 0 (d.d1 y)/\high 0 (d.d2 y):=by
 have c:=g
 obtain⟨p,q,h,e⟩:=g
 rw[pow_zero,one_mul] at e
 have a:=congrArg d.d1 e
 have b:=congrArg d.d2 e
 rw[d.m1,N.map1,N.map1] at a
 rw[d.m2,N.map2,N.map1,N.map2] at b
 have f:high 0 (d.d1 y):=by
  apply aGk h
  have r:φ q*d.d1 y=φ (hasseDeriv 1 p)+φ (hasseDeriv 1 q)*y:=by
   rw[<-a]
   linear_combination -(φ (hasseDeriv 1 q)*y)*CharTwo.two_eq_zero (R:=E)
  rw[r]
  have j:=high.mul (high.basic (hasseDeriv 1 q)) c
  exact high.add (high.basic (hasseDeriv 1 p)) j
 refine⟨f,aGk h ?_⟩
 have r:φ q*d.d2 y=φ (hasseDeriv 2 p)+(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y):=by
  rw[<-b]
  linear_combination -(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y)*CharTwo.two_eq_zero (R:=E)
 rw[r]
 have k:=high.mul (high.basic (hasseDeriv 2 q)) c
 have l:=high.mul (high.basic (hasseDeriv 1 q)) f
 exact high.add (high.basic (hasseDeriv 2 p)) (high.add k l)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
lemma dxM (c:L) (u:high 1 (y+φ (C c))):
 high 3 (φ X*d.d1 y+(y+φ (C c))+φ X^2*d.d2 y):=by
 obtain⟨p,q,a,g⟩:=u
 have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
  (by intro h;rw[h,eval_zero] at a;exact a rfl)
 let r:=φ p/φ q
 have j:φ q*r=φ p:=mul_div_cancel₀ _ n
 have b:high 0 r:=⟨p,q,a,by rwa [pow_zero,one_mul]⟩
 have z:=(usU N b).2
 have h:y+φ (C c)=φ X*r:=by
  apply mul_left_cancel₀ n
  rw[g,map_mul,pow_one,mul_left_comm,j]
 have d1:=congrArg d.d1 h
 have d2:=congrArg d.d2 h
 rw[map_add,d.m1,N.map1,N.map1] at d1
 rw[map_add,d.m2,N.map2,N.map2,N.map1] at d2
 simp only[hasseDeriv_one,derivative_X,derivative_C,map_zero,map_one,one_mul,add_zero] at d1 d2
 have f:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
 have e:hasseDeriv 2 (C c)=0:=by ext i;rw[hasseDeriv_coeff,coeff_C];simp
 simp only[f,e,map_zero,add_zero,zero_mul] at d2
 rw[h,d1,d2]
 have w:=high.mul (high.auu 3) z
 rw[map_pow] at w
 convert w using 1
 linear_combination (φ X*r+φ X^2*d.d1 r)*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
end UnitBlockDarbouxPushTaylor51
section UnitBlockDarbouxPushFinish51
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
lemma peel {r:FractionRing L[X]} {i:ℕ} (u:high (i+1) (φ X*r)):high i r:=by
 obtain⟨p,q,a,u⟩:=u
 have n:φ X≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr X_ne_zero
 refine⟨p,q,a,mul_left_cancel₀ n ?_⟩
 rw[mul_left_comm,u,pow_succ',mul_assoc,map_mul]
def aNv (h:BiPoly L):=h.map ((C (R:=L)).comp (evalRingHom 0))
lemma mG7 (a:h.natDegree<=4):(aNv h).natDegree<=4:=natDegree_map_le.trans a
lemma fzU (a:h.natDegree<=4):
 ∃A:BiPoly L,A.natDegree<=4/\h=C X*A+aNv h:=by
 have u:C (X:L[X])∣h-aNv h:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[coeff_sub,aNv,coeff_map,X_dvd_iff,RingHom.comp_apply,coe_evalRingHom,
   coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,sub_self]
 obtain⟨A,u⟩:=u
 refine⟨A,?_,sub_eq_iff_eq_add.mp u⟩
 by_cases e:A=0
 ·simp[e]
 have b:=(natDegree_sub_le h (aNv h)).trans (max_le a (mG7 a))
 rw[u,natDegree_mul (C_ne_zero.mpr X_ne_zero) e,natDegree_C,zero_add] at b
 exact b
def dgg (A f h:BiPoly L) (c:L):=
 A^2*(C X*f+(X+C (C c))*h)
lemma ftX (c:L) (a:A.natDegree<=4) (b:f.natDegree<=5) (d:h.natDegree<=4):
 (dgg A f h c).natDegree<=13:=by
 have p:(A^2).natDegree<=8:=by rw[natDegree_pow];omega
 have r:((X:BiPoly L)+C (C c)).natDegree<=1:=natDegree_add_le _ _ |>.trans (by simp)
 have u:(C (X:L[X])*f).natDegree<=5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
 have v:(((X:BiPoly L)+C (C c))*h).natDegree<=5:=natDegree_mul_le.trans (by omega)
 exact natDegree_mul_le.trans (Nat.add_le_add p ((natDegree_add_le _ _).trans (max_le u v)))
include N in
lemma i9h (s:ℕ) (c:L) (l:h=C X*A+aNv h)
  (yy:high 0 y) (g:high 1 (y+φ (C c)))
  (b:high (s+1) (V(y) h)) (e:high (s+2) (V(y) (aNv h)))
  (a:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (dgg A f h c)):=by
  have j:=(usU N yy).2
  have t:=dxM N c g
  have k:V(y) h=φ X*V(y) A+V(y) (aNv h):=by
   simpa only[map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) l
  have n:high s (V(y) A):=by
   apply peel
   have m:φ X*V(y) A=V(y) h+V(y) (aNv h):=by
    rw[k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[m];exact b.add (e.down (by omega))
  have q:=high.mul (high.pow e 2) j
  have o:=high.mul (high.pow n 2) t
  have z:=high.mul b (high.add (high.down q (show s*2+3<=(s+2)*2+0 by omega)) o)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[dgg,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[<-a,k]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y (aNv h)*
   (φ X*eval₂ φ y A+eval₂ φ y (aNv h))*d.d2 y)*CharTwo.two_eq_zero (R:=E)
end
section
lemma eom (v:g.natDegree<=m) (bd:B.natDegree<=e) (n:2*m+14<=e)
 (r:A.natDegree<=13) (l:Q≠0) (o:φ Q*y=φ P)
 (b:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (q:X^a∣form g m P Q)
 {k:ℕ} (c:high k (V(y) h^3*d.d2 y+V(y) A)):
 X^(2*a+k)∣form (B+g^2*A) e P Q:=by
 have w:(g^2*A).natDegree<=2*m+13:=natDegree_mul_le.trans
  (Nat.add_le_add (by rw[natDegree_pow];omega) r)
 have s:(B+g^2*A).natDegree<=e:=(natDegree_add_le _ _).trans (max_le bd (by omega))
 apply a1F
 rw[aUW _ e s l o,map_add,map_mul,map_pow,b,<-mul_add]
 obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*m<=e by omega)
 have t:high a (φ Q^m*V(y) g):=by
  rw[<-aUW g m v l o];exact aTm q
 have u:=high.mul (high.pow t 2) c
 have f:=high.mul (high.pow (high.basic Q) j) u
 rw[zero_mul,zero_add,mul_comm a 2] at f
 convert f using 1
 rw[pow_add,pow_mul]
 ring
lemma bOG {c:L} (e:P.eval 0≠0\/Q.eval 0≠0)
 (a:P.eval 0=c*Q.eval 0) (b:φ Q*y=φ P):
 high 0 y/\high 1 (y+φ (C c)):=by
 have d:Q.eval 0≠0:=by
  intro z
  rw[z,mul_zero] at a
  exact e.elim (fun h=>h a) (fun h=>h z)
 refine⟨aGk d (by rw[b];exact high.basic P),aGk d ?_⟩
 rw[mul_add,b,<-map_mul,<-map_add]
 apply aTm
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,a,mul_comm c,
  CharTwo.add_self_eq_zero]
lemma dDE {c:L} {p q:L[X]} (d:p.eval 0≠0\/q.eval 0≠0)
 (a:p.eval 0=c*q.eval 0) (b:(p*Q-q*P).eval 0=0):
 P.eval 0=c*Q.eval 0:=by
 have e:q.eval 0≠0:=by
  intro z
  rw[z,mul_zero] at a
  exact d.elim (fun h=>h a) (fun h=>h z)
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,a,mul_comm c,mul_assoc] at b
 exact(mul_left_cancel₀ e b).symm
lemma eq5 (d:g.natDegree<=m) (bd:B.natDegree<=e) (a:2*m+14<=e)
  (b:A.natDegree<=13):
  (B+g^2*A).natDegree<=e/\g∣(B+g^2*A)-B/\(g.natDegree< m->(B+g^2*A).coeff e=B.coeff e):=by
  have c:(g^2*A).natDegree<=2*m+13:=natDegree_mul_le.trans
   (Nat.add_le_add (by rw[natDegree_pow];omega) b)
  refine⟨(natDegree_add_le _ _).trans (max_le bd (by omega)),?_,?_⟩
  ·rw[add_sub_cancel_left,pow_two,mul_assoc];exact dvd_mul_right _ _
  ·intro _
   rw[coeff_add,coeff_eq_zero_of_natDegree_lt (show (g^2*A).natDegree< e by omega),add_zero]
end
section
open NQ Ew
section
lemma bGf (x:L):compRingHom (C x+X)=Xd x:=by
 ext z<;>simp[Xd,taylor_apply,add_comm]
lemma iWs (x c:L) {s:ℕ} (u:high 1 (y+φ (C c)))
 (a:Oi (tU x c h) s):
 high s (V(y) (h.map (Xd x))):=by
 rw[tU,bGf] at a
 rw[<-CharTwo.sub_eq_add] at u
 apply high.byK (P:=C c) (k:=1) _ u
 have b:=upL _ _ a
 change C (X:L[X])^s∣((h.map (Xd x)).comp (C (C c)+X)).comp (C X*X) at b
 rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
 rw[order,aQ0,pow_one]
 exact b
lemma iBJ (x c:L) (p:BiPoly L):
 (aNv (p.map (Xd x))).comp (C (C c)+X)=aNv (tU x c p):=by
 rw[tU,bGf,aNv,aNv,map_comp,Polynomial.map_add,map_C,map_X,RingHom.comp_apply,
  coe_evalRingHom,eval_C]
lemma ise (x c:L) {s:ℕ} (u:high 1 (y+φ (C c))) (f:s%2=0)
  (e:Oi (tU x c h) (s+1))
  (d:∀j:ℕ,j%2=1->(tU x c h).coeff j=0):
  high (s+2) (V(y) (aNv (h.map (Xd x)))):=by
  have a:Oi (aNv (tU x c h)) (s+2):=by
   intro i j g
   rw[aNv,coeff_map,RingHom.comp_apply,coe_evalRingHom,coeff_C]
   split_ifs with l
   ·by_cases m:j< s+1
    ·rw[<-coeff_zero_eq_eval_zero];exact e 0 j (by omega)
    rw[d j (by omega),eval_zero]
   ·rfl
  rw[<-iBJ x c h] at a
  have b:=upL _ _ a
  change C (X:L[X])^(s+2)∣((aNv (h.map (Xd x))).comp (C (C c)+X)).comp (C X*X) at b
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
  rw[<-CharTwo.sub_eq_add] at u
  apply high.byK (P:=C c) (k:=1) _ u
  rw[order,aQ0,pow_one];exact b
end
section
variable {I:Type}
def iJV (x α:L) (c:ℕ) (h:BiPoly L):Prop:=
 c=0\/∃s:ℕ,s%2=0/\c=3*s+4/\Oi (tU x α h) (s+1) /\
  ∀j:ℕ,j%2=1->(tU x α h).coeff j=0
include N in
lemma iy8 (x α:L) (c:ℕ) (P Q:I-> L[X]) (k:I->ℕ)
  (hd:h.natDegree<=4) (fd:f.natDegree<=5) (gd:g.natDegree<=m)
  (bd:B.natDegree<=e) (l:2*m+14<=e)
  (hn:∀i,Q i≠0) (t:∀i,(P i).eval x≠0\/(Q i).eval x≠0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (S:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (o:∀i,V(y i) B=V(y i) g^2*V(y i) h^3*d.d2 (y i))
  (v:iJV x α c h)
  (ke:∀i,k i=if (P i).eval x=α*(Q i).eval x then c else 0):
  let p:=fun i=>taylor x (P i)
  let q:=fun i=>taylor x (Q i)
  dwU (g.map (Xd x)) (B.map (Xd x)) m e p q
    (fun i=>(form (g.map (Xd x)) m (p i) (q i)).rootMultiplicity 0) k:=by
  intro p q
  let z:=fun i=>SV.move x (y i)
  let a:=fun i=>(form (g.map (Xd x)) m (p i) (q i)).rootMultiplicity 0
  have K:(g.map (Xd x)).natDegree<=m:=natDegree_map_le.trans gd
  have C:(B.map (Xd x)).natDegree<=e:=natDegree_map_le.trans bd
  have G:(h.map (Xd x)).natDegree<=4:=natDegree_map_le.trans hd
  have J:(f.map (Xd x)).natDegree<=5:=natDegree_map_le.trans fd
  have qn (i:I):q i≠0:=(map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr (hn i)
  have O (i:I):(p i).eval 0≠0\/(q i).eval 0≠0:=by
   simpa only[p,q,taylor_eval,zero_add,add_zero] using t i
  have kk (i:I):k i=if (p i).eval 0=α*(q i).eval 0 then c else 0:=by
   simpa only[p,q,taylor_eval,zero_add,add_zero] using ke i
  have U (i:I):φ (q i)*z i=φ (p i):=by
   dsimp only[p,q,z]
   rw[<-aWU,<-aWU,<-map_mul,ye]
  have zs (i:I):V(z i) (h.map (Xd x))*d.d1 (z i)=V(z i) (f.map (Xd x)):=by
   have u:=congrArg (SV.move x) (S i).symm
   rw[map_mul,SV.aSW,SV.aSW,(u4s N x (y i)).1] at u
   exact u
  have zr (i:I):V(z i) (B.map (Xd x))=V(z i) (g.map (Xd x))^2*
   (V(z i) (h.map (Xd x))^3*d.d2 (z i)):=by
   have u:=congrArg (SV.move x) (o i)
   rw[map_mul,map_mul,map_pow,map_pow,SV.aSW,SV.aSW,SV.aSW,(u4s N x (y i)).2,mul_assoc] at u
   exact u
  have ag (j:I):X^(a j)∣form (g.map (Xd x)) m (p j) (q j):=by
   simpa only[sub_zero,map_zero] using pow_rootMultiplicity_dvd (form (g.map (Xd x)) m (p j) (q j)) 0
  intro i
  by_cases b:(p i).eval 0=α*(q i).eval 0/\c≠0
  ·obtain⟨s,R,ce,r,M⟩:=v.resolve_left b.2
   obtain⟨A,W,ah⟩:=fzU G
   obtain⟨w,dv,T⟩:=eq5 K C l (ftX α W J G)
   refine⟨_,w,dv,T,?_⟩
   intro j D
   have n:=dDE (O i) b.1 D
   obtain⟨yy,u⟩:=bOG (O j) n (U j)
   rw[kk j,if_pos n,ce]
   exact eom K C l (ftX α W J G) (qn j) (U j) (zr j) (ag j)
    (i9h N s α ah yy u (iWs x α u r) (ise x α u R r M) (zs j))
  ·refine⟨_,C,by simp,fun _=>rfl,?_⟩
   intro j D
   have ku:k j=0:=by
    rw[kk j];split_ifs with n
    ·by_contra hn
     have H:(p j*q i-q j*p i).eval 0=0:=by
      rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at D ⊢
      rw[mul_comm,<-D,mul_comm]
     exact b ⟨dDE (O j) n H,hn⟩
    ·rfl
   rw[ku,Nat.add_zero]
   exact iUX N G J K C l (qn j) (U j) (zs j) (zr j) (ag j)
end
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Gj
local notation "FracL" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] FracL
local notation "V("y")" => eval₂RingHom ψ y
def anH (P Q:I-> L[X]) (α:L-> L) (c:L->ℕ):Option L-> I->ℕ
 | none,_=>0
 | some x,i=>if (P i).eval x=α x*(Q i).eval x then c x else 0
namespace aoV
variable {w G J d e H:ℕ} {g B h f:L[X][X]} {P Q:I-> L[X]}
variable (z:aoV w G J d e g B P Q) {σ:Om (FractionRing L[X])} (N:Ra (F:=L) σ)
include z
end aoV
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Gj
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Om (FractionRing L[X])}
structure c4w (w t:ℕ) (g B:L[X][X]) where
 G:ℕ
 J:ℕ
 e:ℕ
 low:13<=e
 high:e<=15
 gd:g.natDegree=0
 bd:B.natDegree<=e
 ge:2*G+3*(4*w+t)+w<=J+2
 le:J+1<=2*G+3*(4*w+t)+w
 gc:amw w G g
 bc:amw w J B
 b4V:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
 lower:13< e-> e*w<=J
 actual14:e=14->B.natDegree=14
open ukp
omit [CharP L 2] in
lemma f4k {g B:L[X][X]} {w t:ℕ}
 (d:g≠0) (b:g.natDegree=0) (bd:B.natDegree<=15)
 (h:1048575<=w) (f:t<=380802):Nonempty (c4w w t g B):=by
 obtain⟨c⟩:=f3C d (by omega) (by omega:B.natDegree<=31) h f
 let e:=max 13 B.natDegree
 refine⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,b,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.b4V,?_,by unfold e;omega⟩⟩
 intro a
 rw[show e=B.natDegree from max_eq_right (by unfold e at a;omega)]
 exact(cQn B w).trans (aoV.bRV c.bc)
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I-> L[X]}
omit [CharP L 2] in
lemma c4w.assemble (a:c4w w t (g.map μ) (B.map μ)) (d:g≠0) (h:IsRelPrime B (g^2))
  (b:∀i,Q i≠0) (m:∀i,IsCoprime (P i) (Q i))
  (l:∀i,(P i).natDegree<=w+(Q i).natDegree)
  (f:∀i,V(φ (P i)/φ (Q i)) (g.map μ)≠0)
  (c:Function.Injective (fun i=>φ (P i)/φ (Q i))):
  aoV w a.G a.J 0 a.e (g.map μ) (B.map μ) P Q:=by
  have r:IsRelPrime B g:=h.of_dvd_right (dvd_pow_self _ (by decide))
  have n:g.map μ≠0:=fun z=>d (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
  exact⟨a.gd.le,Or.inl (by omega),n,a.bd,a.gc,a.bc,a.b4V,fTU d r a.gd.le a.bd (Or.inl a.gd),
   fTG r,b,fun i=>cal (m i),l,fun i=>dC9 (b i) a.gd.le (f i),
   fun i j k=>f2x (b i) (b j) (fun e=>k (c e))⟩
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open anM
variable {h f A B g p:L[X][X]}
section
omit [CharP L 2] in
lemma mkr {d e:ℕ} (j:h.natDegree=d) (x:0< d) (bd:B.natDegree<=e)
 (c:∀p:L[X][X],p∣h-> p∣B-> p.natDegree=0):
 resultant h B d e≠0:=by
 intro z
 have s:h≠0:=fun g=>by rw[g,natDegree_zero] at j;omega
 have v:B≠0:=by
  intro b
  have m:=c h dvd_rfl (by rw[b];exact dvd_zero _)
  omega
 obtain⟨p,q,w,_,a,u⟩:=fRm j.le bd z
 have o:p≠0:=by
  intro n
  rw[n,mul_zero,add_zero] at a
  exact u n ((mul_eq_zero.mp a).resolve_left s)
 let r:=GCDMonoid.gcd h B
 have A:r.natDegree=0:=c r (gcd_dvd_left _ _) (gcd_dvd_right _ _)
 have t:r≠0:=by rintro g;exact s (zero_dvd_iff.mp (g ▸ (show r∣h from gcd_dvd_left _ _)))
 have f:GCDMonoid.lcm h B∣B*p:=lcm_dvd ⟨-q,by linear_combination a⟩ (dvd_mul_right _ _)
 have k:h*B∣r*(B*p):=(GCDMonoid.gcd_mul_lcm h B).symm.dvd.trans (mul_dvd_mul_left _ f)
 rw[mul_left_comm r B,mul_comm h B] at k
 have l:=natDegree_le_of_dvd ((mul_dvd_mul_iff_left v).mp k) (mul_ne_zero t o)
 rw[natDegree_mul t o,A,zero_add,j] at l
 exact(not_lt.mpr l) ((natDegree_lt_iff_degree_lt o).mpr w)
end
section
omit [CharP L 2] in
lemma iMc (f:h.derivative=0)
 (a:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+KN h*n)
 (c:p∣h):p.derivative=0:=by
 obtain⟨t,g,m,n,j⟩:=a
 have e:p∣C t*p.derivative:=by
  obtain⟨q,rfl⟩:=c
  rw[j,ar0]
  rw[derivative_mul] at f
  refine⟨q*m*p.derivative-KN p*n*q.derivative+KN q*n*p.derivative,?_⟩
  linear_combination KN p*n*f
 by_contra d
 have k:p.natDegree≠0:=by
  intro z;apply d;rw[eq_C_of_natDegree_eq_zero z,derivative_C]
 have b:=natDegree_le_of_dvd e (mul_ne_zero (C_ne_zero.mpr g) d)
 rw[natDegree_mul (C_ne_zero.mpr g) d,natDegree_C,zero_add] at b
 exact(not_le_of_gt (natDegree_derivative_lt k)) b
omit [CharP L 2] in
lemma lq2 (l:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
 (o:h.derivative=0)
 (b:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+KN h*n)
 (j:p∣h) (bd:p∣B):
 p∣g^2*(f^2*hasseDeriv 2 h):=by
 have d:p∣B.derivative:=by
  obtain⟨q,rfl⟩:=bd
  rw[derivative_mul,iMc o b j,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have u:p∣g^2*J51 h f h:=by
  obtain⟨a,e⟩:=l
  obtain⟨c,k⟩:=d
  obtain⟨r,rfl⟩:=j
  refine⟨r*g^2*a-c-r*(D51 (p*r) f g)^2,?_⟩
  linear_combination e-k
 have v:p∣g^2*(h^2*ayn h+h*f*KN h.derivative):=by
  obtain⟨r,rfl⟩:=j
  exact⟨g^2*(p*r^2*ayn (p*r)+r*f*KN (p*r).derivative),by ring⟩
 rw[J51,mul_add] at u
 exact(dvd_add_right v).mp u
end
section
lemma iWy {e:ℕ} (j:anM h f B g) (s:IsRelPrime B (g^2))
  (c:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+KN h*n)
  (d:∃b:L[X],b≠0/\hasseDeriv 2 h=C b)
  (l:h.natDegree=4) (v:f.natDegree<=5) (x:resultant f h 5 4≠0)
  (bd:B.natDegree<=e):
  resultant h B 4 e≠0:=by
  obtain⟨b,r,w⟩:=d
  obtain⟨m,n,_,_,u⟩:=exists_mul_add_mul_eq_C_resultant f h v l.le (Or.inr (by decide))
  apply mkr l (by decide) bd
  intro p q o
  have a:p∣f^2*C b:=by
   rw[<-w]
   exact(s.of_dvd_left o).dvd_of_dvd_mul_left (lq2 j.bPr j.hy c q o)
  have k:p∣C (resultant f h 5 4)^2*C b:=by
   rw[<-u,add_sq,CharTwo.two_eq_zero (R:=L[X][X]),zero_mul,zero_mul,add_zero,add_mul,mul_pow]
   exact dvd_add (by rw[mul_right_comm];exact dvd_mul_of_dvd_left a _)
     (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left q _) (by decide)) _)
  rw[<-map_pow,<-map_mul] at k
  exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd k (C_ne_zero.mpr
   (mul_ne_zero (pow_ne_zero 2 x) r))).trans_eq (natDegree_C _))
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
 {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
def b0f (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ) (x:L) (V c u:ℕ):Prop:=
 ∃ A:L[X][X],(0< V-> C X∣A)/\(C (X^u)*B+h*A).natDegree<=e /\
  ∀i,(P i).eval 0=x*(Q i).eval 0->X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
structure aNz (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a p:I->ℕ) (x:L) (g:ℕ) extends Wall h B e P Q a where
 room:13<=e
 hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
 prim:0< g-> B.map (evalRingHom 0)≠0
 raw: ∀i,X^(3*a i+2*g)∣form B e (P i) (Q i)
namespace aNz
variable (v:aNz h B e P Q a p x g)
include v
lemma repair (n:g=0-> h.map (evalRingHom 0)≠0)
  (o:KO h 4 P Q p w) (j:0< g-> u=0)
  (f:0< c-> b0f h B e P Q a x (2*g) c u):
  aCt h B e P Q a p w (2*g) c u:=by
 refine⟨o,v.hd,v.bd,v.rn,?_,fun r=>⟨j (by omega),v.prim (by omega)⟩,
  v.qn,v.pq,v.fn,v.eq,v.raw,?_⟩
 ·by_cases s:g=0
  ·exact Or.inl (n s)
  ·exact Or.inr ⟨j (by omega),v.prim (by omega)⟩
 intro k
 obtain⟨A,b,d,q⟩:=f k
 exact⟨A,b,d,fun i l=>q i (by by_contra m;rw[v.hit,if_neg m] at l;omega)⟩
end aNz
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace aG5
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I-> L[X]}
section
omit [CharP L 2] in
lemma pull {b:L[X]} {a:ℕ}
  (r:X^(3*a+2*v)∣X^(2*t)*b):
  X^(3*a+2*(v-t))∣X^(2*(t-v))*b:=by
  have n:X^(2*min v t)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  apply(mul_dvd_mul_iff_left n).mp
  rw[<-pow_add,<-mul_assoc,<-pow_add,show 2*min v t+(3*a+2*(v-t))=3*a+2*v by omega,
   show 2*min v t+2*(t-v)=2*t by omega]
  exact r
omit [CharP L 2] in
lemma bNC (B:L[X][X]) (e:ℕ) (u v t:L[X]):
 form (C t*B) e u v=t*form B e u v:=by
 simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
omit [CharP L 2] in
lemma charge (h:L[X][X]) (e:ℕ) (u v:L[X]) (c:ℕ)
 (b:form (C (X^c)*h) e u v≠0):
 form h e u v≠0/\rootMultiplicity 0 (form (C (X^c)*h) e u v)=
  rootMultiplicity 0 (form h e u v)+c:=by
 rw[bNC] at b ⊢
 have n:=right_ne_zero_of_mul b
 refine⟨n,?_⟩
 rw[mul_comm]
 simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c) n
omit [CharP L 2] in
lemma costs (d:resultant (C (X^c)*h) B 4 e ≠0) (k:ℕ):
 resultant h (C (X^k)*B) 4 e≠0 /\
 rootMultiplicity 0 (resultant h (C (X^k)*B) 4 e)+c*e=
  rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+k*4:=by
 rw[resultant_C_mul_left,<-pow_mul] at d ⊢
 have n:=right_ne_zero_of_mul d
 rw[resultant_C_mul_right,<-pow_mul]
 refine⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) n,?_⟩
 have b (m:ℕ):rootMultiplicity 0 (X^m*resultant h B 4 e)=
  rootMultiplicity 0 (resultant h B 4 e)+m:=by
  rw[mul_comm]
  simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=m) n
 rw[b,b];omega
end
section
lemma build (g:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=e)
  (o:resultant (C (X^c)*h) B 4 e ≠0) (j:h.map (evalRingHom 0)≠0)
  (q:0< v-> B.map (evalRingHom 0)≠0) (m:∀i,Q i≠0)
  (l:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (d:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  aCt h (C (X^(2*(t-v)))*B) e P Q
   (fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))) (fun _=>0) 0 (2*(v-t)) 0 0:=by
  have n:X^c≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  refine⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans bd,(costs o _).1,Or.inl j,?_,
  m,l,fun i=>(charge _ _ _ _ _ (d i)).1,fun i=>rfl,?_,fun a=>by omega⟩
  ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at j;contradiction
   rw[natDegree_mul (C_ne_zero.mpr n) f,natDegree_C,zero_add] at g
   exact g
  ·intro k
   rw[show t-v=0 by omega,mul_zero,pow_zero,C_1,one_mul]
   exact⟨rfl,q (by omega)⟩
  intro i
  rw[bNC]
  have b:=pull (raw i)
  rw[(charge h _ _ _ _ (d i)).2] at b
  exact(pow_dvd_pow _ (by omega)).trans b
end
section
end
section
end
end aG5
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]} (f:Frame w G H J e g h B P Q)
include f
omit [CharP L 2] in
lemma bPQ (x:Option L) (a:0< ald w G g x):
  (RG w J B x).map (evalRingHom 0)≠0:=by
  refine(f.sheet.epv x).resolve_left (not_not.mpr ?_)
  apply Polynomial.ext
  intro i
  rw[coeff_map,coe_evalRingHom,coeff_zero]
  by_cases z:i=0
  ·subst i
   by_contra n
   exact(ne_of_gt a) (rootMultiplicity_eq_zero n)
  have b:=f.sheet.gd
  have d:=(aUL f.sheet.gn w G x).2
  rw[coeff_eq_zero_of_natDegree_lt (p:=RG w G g x) (by omega),eval_zero]
end Frame
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
section
structure nvE (t n m r i J ℓ d:ℕ):Prop where
 capMass:ℓ<=n
 small:10*n+6*m+10*J<=138000
 short:r<=1700
 axe:24*t+80*n+92*m+128*r+104*i+80*J<=9152288
 first:2400*t+36200*ℓ+4923*m+51042*r+30281*i+36200*J<783627425+10000*n+9960*d
 firstLarge:4923*t+34200*n+14480*m+63842*r+40681*i+44200*J<1698856225
 second:9600*t+156400*ℓ+19200*m+243202*r+138321*i+156400*J<3256169025+40000*n+43320*d
 secondLarge:4923*t+38000*n+16000*m+76800*r+46400*i+48000*J<1778910800
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
end UnitBlockDarbouxPushFinish51
section UnitDarbouxOrder53
set_option maxHeartbeats 470000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV NQ Ew
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
lemma hOh {g:BiPoly L} {x:L} {y:E}
  (c:high 1 (y+φ (C x))) (a:Oi (g.comp (C (C x)+X)) 3):
  high 3 (V(y) g):=by
 rw[<-CharTwo.sub_eq_add] at c
 apply high.byK (P:=C x) (k:=1) _ c
 have b:=upL _ _ a
 change C (X:L[X])^3∣(g.comp (C (C x)+X)).comp (C X*X) at b
 rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
 rw[order,aQ0,pow_one]
 exact b
lemma jWT {g:BiPoly L} {y:E} (b:high 1 y) (a:Oi g 3):
  high 3 (V(y) g):=by
 apply hOh (x:=0)
 ·simpa using b
 simpa using a
lemma ao1 (x:L) {h:BiPoly L} {a b c:L[X]}
  (d:h=C a*X^4+C b*X^2+C c) (f:X∣b) (g:X^3∣h.eval (C x)):
  Oi (h.comp (C (C x)+X)) 3:=by
 have k:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw[d,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[k]
 have e:=X_dvd_iff.mp f
 intro i j l
 have m:j<=2:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp g i l
 ·have:i=0:=by omega
  rw[this];exact e
lemma fxa {g:BiPoly L} {x:L} {y:E} (b:high 1 (y+φ (C x)))
  (a:X^2∣(g.comp (C (C x)+X)).coeff 1)
  (e:high 3 (V(y) g)):
  let F:=g.comp (C (C x)+X)
  high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y+φ (C x))^2):=by
 intro F
 let R:=F+(C (F.coeff 0)+C (F.coeff 2)*X^2)
 have o:Oi R 3:=by
  intro i j h
  unfold R
  have d:j<=2:=by omega
  interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;>
   norm_num[CharTwo.add_self_eq_zero]
  exact X_pow_dvd_iff.mp a i (by omega)
 have f:V(y+φ (C x)) F=V(y) g:=by
  unfold F
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
  rw[add_comm y,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=e.add (jWT b o)
 unfold R at c
 rw[map_add,f,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at c
 simpa only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X] using c
lemma m0z {p:L[X]} (u:X^3∣p^2):X^2∣p:=by
 by_cases b:p=0
 ·simp[b]
 have h:3<=(p*p).rootMultiplicity 0:=by
  rw[le_rootMultiplicity_iff (mul_ne_zero b b),C_0,sub_zero,<-pow_two]
  exact u
 rw[rootMultiplicity_mul (mul_ne_zero b b)] at h
 simpa using (le_rootMultiplicity_iff (a:=0) b).mp (show 2<=p.rootMultiplicity 0 by omega)
lemma eB9 (F:BiPoly L) (u:E) (l:high 1 u)
  (k:high 3 (φ (F.coeff 0)+φ (F.coeff 2)*u^2))
  (g:X^2∣F.coeff 1) (c:¬Oi F 3):
  (F.coeff 2).eval 0≠0:=by
 intro z
 have b:X^1∣F.coeff 2:=by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,z]
 have e:=l.pow 2
 rw[one_mul] at e
 have h:high 1 (φ (F.coeff 2)):=aTm (i:=1) (P:=F.coeff 2) b
 have d:=h.mul e
 rw[show (1:ℕ)+2=3 from rfl] at d
 have a:=k.add d
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at a
 have f:=a1F (P:=F.coeff 0) (i:=3) a
 apply c
 intro m v n
 have j:v<=2:=by omega
 interval_cases v
 ·exact X_pow_dvd_iff.mp f _ (by omega)
 ·exact X_pow_dvd_iff.mp g _ (by omega)
 ·exact X_pow_dvd_iff.mp b _ (by omega)
lemma jUR {u v q:E} {P Q A B a b:L[X]}
  (h:φ Q*u=φ P) (j:φ B*v=φ A)
  (d:high 3 (φ a+φ b*(u+q)^2)) (e:high 3 (φ a+φ b*(v+q)^2))
  (f:b.eval 0≠0):X^2∣P*B-Q*A:=by
 have g:high 3 ((u+v)^2):=by
  apply aGk f
  have w:=d.add e
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-mul_add,
   <-add_pow_char _ _ 2,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at w
  exact w
 apply m0z
 apply a1F
 rw[CharTwo.sub_eq_add,map_pow,map_add,map_mul,map_mul,<-h,<-j,
  show φ Q*u*φ B+φ Q*(φ B*v)=φ (Q*B)*(u+v) by rw[map_mul];ring,mul_pow]
 have c:=((high.basic (Q*B)).pow 2).mul g
 rw[zero_mul,zero_add] at c
 exact c
include N in
lemma lPZ {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E} {h f:BiPoly L} {x:L} {a b c:L[X]}
  (s:h=C a*X^4+C b*X^2+C c)
  (k:¬Oi (f.comp (C (C x)+X)) 3\/¬Oi (h.comp (C (C x)+X)) 3)
  (B:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (J:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (t:∀i,φ (Q i)*y i=φ (P i))
  (r:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (n:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (z:X∣b) (A:X^3∣h.eval (C x)):
  uwB P Q p:=by
 have o:=ao1 x s z A
 let F:=f.comp (C (C x)+X)
 have v:X^2∣F.coeff 1:=by
  unfold F
  rw[B,X_pow_dvd_iff]
  intro i l
  rw[coeff_derivative,o (i+1) 0 (by omega),zero_mul]
 have m (i:I) (l:p i=1):high 1 (y i+φ (C x)) /\
   high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y i+φ (C x))^2):=by
  rw[n] at l
  split at l
  case isFalse=>omega
  rename_i e
  obtain⟨M,u⟩:=bOG (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (J i) e (t i)
  refine⟨u,fxa (g:=f) (y:=y i) (x:=x) u v ?_⟩
  rw[r]
  apply high.mul (i:=3) (j:=0)
  ·exact hOh (g:=h) (y:=y i) (x:=x) u o
  exact(usU N M).1
 intro i j l D
 obtain⟨K,w⟩:=m i l
 obtain⟨_,G⟩:=m j D
 have H:=eB9 F _ K w v (k.resolve_right (fun e=> e o))
 exact jUR (q:=φ (C x)) (a:=F.coeff 0) (b:=F.coeff 2) (t i) (t j) w G H
set_option maxHeartbeats 410000
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private lemma lOz
  (k:h=C a*X^4+C b*X^2+C c) (q:X^2∣b) (r:X^4∣h.eval (C x))
  (A:h.map (evalRingHom 0)≠0) (s:f.natDegree<=5) (u:h.natDegree<=4):
  ∃G:BiPoly L,G.natDegree<=5/\¬X^5∣G.coeff 5 /\
    ∀v y:E,y=φ (C x)+φ X*v->V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have w:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[k,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have t:H.coeff 4=a:=by rw[w];simp[coeff_C_mul,coeff_X_pow,coeff_C]
 have o:a.eval 0≠0:=by
  intro z
  have m:b.eval 0=0:=by
   rw[<-coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp q _ (by decide)
  have n:(h.eval (C x)).eval 0=0:=by
   rw[<-coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp r _ (by decide)
  simp[k,z,m] at n
  exact A (by simp[k,z,m,n])
 have l(g:BiPoly L):(afW (g.comp R)).natDegree<=g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree<=_
  have j:R.natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact(Nat.mul_le_mul_left _ j).trans_eq (mul_one _)
 refine⟨afW F+X*afW H,(natDegree_add_le _ _).trans (max_le ((l f).trans s)
   (natDegree_mul_le.trans ?_)),?_,?_⟩
 ·rw[natDegree_X];have B:(afW H).natDegree<=4:=(l h).trans u
  omega
 ·rw[coeff_add,show (5:ℕ)=4+1 from rfl,coeff_X_mul,aUF,aUF,t]
  intro z
  have v:(X:L[X])^4*X∣X^4*a:=by
   rw[<-pow_succ]
   exact(dvd_add_right (dvd_mul_right _ _)).mp z
  have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp v
  exact o (by rw[<-coeff_zero_eq_eval_zero];exact X_dvd_iff.mp d)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,<-e,coe_eval₂RingHom]
private lemma lOy {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (l:T.map (evalRingHom 0)≠0) (c:T.natDegree<=5)
  (h:G=C (X^j)*T) (k:j<5) (b:Q.eval 0≠0)
  (m:φ Q*v=φ R) (g:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have e:X^5∣X^j*form T 5 R Q:=by
  apply a1F
  have f:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,aUW T 5 c (by intro z;apply b;rw[z,eval_zero]) m,h,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[f]
  have a:=((high.basic Q).pow 5).mul g
  simpa only[zero_mul,mul_zero,zero_add] using a
 have w:X^j*X∣X^j*form T 5 R Q:=by
  rw[<-pow_succ];exact(pow_dvd_pow _ k).trans e
 have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,aGb,coe_evalRingHom,
    a5s _ _ _ _ b (natDegree_map_le.trans c)] at d
 exact Multiset.mem_toFinset.mpr ((mem_roots l).mpr ((mul_eq_zero.mp d).resolve_left (pow_ne_zero _ b)))
private lemma i4r (x:L) {h:BiPoly L} {a b c:L[X]}
  (d:h=C a*X^4+C b*X^2+C c) (e:X^2∣b) (f:X^4∣h.eval (C x)):
  Oi (h.comp (C (C x)+X)) 4:=by
 have g:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw[d,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[g]
 intro i j k
 have l:j<=3:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp f i k
 ·exact X_pow_dvd_iff.mp e _ (by omega)
include N in
private lemma lOt {v y:E}
  (j:h=C a*X^4+C b*X^2+C c) (s:X^2∣b) (t:X^4∣h.eval (C x))
  (q:y=φ (C x)+φ X*v) (n:high 0 v) (g:V(y) f=V(y) h*d.d1 y):
  high 5 (V(y) f+v*V(y) h):=by
 have l:high 1 (φ X):=by simpa only[pow_one] using (high.auu (K:=L) 1)
 have w:high 4 (V(y) h):=by
  have m:=high.mul l n
  rw[Nat.add_zero,<-show y-φ (C x)=φ X*v by rw[q,add_sub_cancel_left]] at m
  apply high.byK (P:=C x) (k:=1) _ m
  have r:=upL _ _ (i4r x j s t)
  change C (X:L[X])^4∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at r
  rw[order,aQ0,pow_one]
  exact r
 have u:d.d1 y=φ X*d.d1 v+v:=by
  rw[q,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[g,u,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have e:high 0 (d.d1 v):=(usU N n).1
 have o:=high.mul w (high.mul l e)
 norm_num only[Nat.add_zero,show (4:ℕ)+1=5 from rfl] at o
 exact o
include N in
lemma hSH {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E}
  (s:h=C a*X^4+C b*X^2+C c) (H:X^2∣b) (J:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree<=5) (hd:h.natDegree<=4)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (B:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (A:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  aHz P Q p 5:=by
 obtain⟨G,K,M,ge⟩:=lOz s H J pr fd hd
 have gn:G≠0:=fun z=>M (by rw[z,coeff_zero];exact dvd_zero _)
 obtain⟨j,T,g,tn⟩:=aSB gn
 have O:T.natDegree<=5:=by rw[g,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at K;exact K
 have jl:j<5:=by
  by_contra! t
  apply M
  rw[g,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ t) _
 have w (i:I):∃R:L[X],p i=1->(Q i).eval 0≠0/\P i=C x*Q i+X*R:=by
  by_cases k:p i=1
  case neg=>exact⟨0,fun u=>False.elim (k u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[A,ne] at k
  have q:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have U:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain⟨R,W⟩:=U
  exact⟨R,fun _=>⟨q,by rw[<-W];ring⟩⟩
 choose R de using w
 refine⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans O)),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i k
  obtain⟨q,e⟩:=de i k
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply q;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have D:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=aGk q (by rw[D];exact high.basic _)
  have S:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,<-D]
   ring
  apply lOy tn O g jl q D
  rw[ge v _ S]
  exact lOt N s H J S hv (B i)
 intro i l k lp r
 obtain⟨n,e⟩:=de i k
 obtain⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact(div_eq_div_iff n m).mp r
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end UnitDarbouxOrder53
section UnitBlockDarbouxVertPrice51
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
lemma iU0 {b t:L[X]} {v:FractionRing L[X]} {r:ℕ}
 (d:X∣b) (e:¬ X^2∣b) (h0:high 1 v)
 (u:high r (φ b*v^2+φ t*v^4)):high (r+1) (v^4):=by
 obtain⟨p,rfl⟩:=d
 have f:p.eval 0≠0:=by
  intro z
  apply e
  rw[pow_two]
  apply mul_dvd_mul_left
  rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
 have w:high (r-1) (v^2):=by
  have c(k:ℕ)(hk:k+1<=r):high k (v^2):=by
   induction k with
   | zero=> exact(h0.pow 2).down (by decide)
   | succ k ih=>
    by_cases a:k+1<=2
    ·exact(h0.pow 2).down a
    have g:high (k+1+1) (φ t*v^4):=by
     rw[show v^4=(v^2)^2 by ring]
     exact((high.basic t).mul ((ih (by omega)).pow 2)).down (by omega)
    apply aGk f
    apply peel
    rw[<-mul_assoc,<-map_mul]
    have z:=(u.down hk).add g
    rwa [add_assoc (φ _*v^2),CharTwo.add_self_eq_zero,add_zero] at z
  by_cases h:r=0
  ·exact(h0.pow 2).down (by omega)
  exact c _ (by omega)
 by_cases h:r<=3
 ·exact(h0.pow 4).down (by omega)
 rw[show v^4=(v^2)^2 by ring]
 exact(w.pow 2).down (by omega)
lemma fP9 (k:ℕ) (u:high 0 y):
  ∃T:L[X],high k (y+φ T):=by
  obtain⟨p,q,n,z⟩:=id u
  rw[pow_zero,one_mul] at z
  have h:IsCoprime X q:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact n)
  obtain⟨a,b,c⟩:=h.pow_left (m:=k)
  refine⟨b*p,?_⟩
  have e:y+φ (b*p)=φ (X^k)*φ a*y:=by
   rw[map_mul,<-z,<-mul_assoc,<-map_mul]
   nth_rw 1 [<-one_mul y]
   rw[<-add_mul,<-map_one (algebraMap L[X] E),<-map_add]
   have g:1+b*q=X^k*a:=by
    rw[<-c,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
   rw[g,map_mul]
  rw[e]
  exact(((high.auu k).mul (high.basic a)).mul u).down (by omega)
lemma eKk (v w:FractionRing L[X]):(v+w)^2=v^2+w^2:=by
 linear_combination (v*w)*CharTwo.two_eq_zero (R:=E)
lemma jlr (v w:FractionRing L[X]):(v+w)^4=v^4+w^4:=by
 rw[show (v+w)^4=((v+w)^2)^2 by ring,eKk,eKk];ring
lemma cRD {a b c:L[X]} (d:h=C a*X^4+C b*X^2+C c) (y z:FractionRing L[X]):
 φ b*(y+z)^2+φ a*(y+z)^4=V(y) h+V(z) h:=by
 rw[eKk,jlr,d]
 simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
 linear_combination (-φ c)*CharTwo.two_eq_zero (R:=E)
lemma ekb {a b c:L[X]} (d:h=C a*X^4+C b*X^2+C c) {y z:FractionRing L[X]}
  (k:ℕ) (u:high k (y+z)) (s:high k (V(y) h)):high k (V(z) h):=by
  have r:=(((high.basic b).mul (u.pow 2)).down (show k<=0+k*2 by omega)).add
   (((high.basic a).mul (u.pow 4)).down (by omega))
  rw[cRD d] at r
  have w:=s.add r
  rwa [<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at w
lemma dtj {a b c:L[X]} (d:h=C a*X^4+C b*X^2+C c) (T:L[X]):
 V(φ T) h=φ (h.eval T):=by
 rw[d]
 simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,eval_add,eval_mul,eval_C,
  eval_X,eval_pow]
lemma iPZ {a b c:L[X]} {α:L} (e:h=C a*X^4+C b*X^2+C c)
 (g:X^2∣b) (j:¬X^4∣h.eval (C α)) (d:high 1 (y+φ (C α)))
 {r:ℕ} (u:high r (V(y) h)):r<=3:=by
 by_contra f
 have s:=(aTm g).mul (d.pow 2)
 have t:=(high.basic a).mul (d.pow 4)
 have z:=s.add t
 rw[cRD e] at z
 have w:=(u.down (show 2+1*2<=r by omega)).add z
 rw[<-add_assoc (V(y) h),CharTwo.add_self_eq_zero (V(y) h),zero_add,dtj e] at w
 exact j (a1F w)
lemma f4i {I:Type} [Fintype I] {α:L} {a b c:L[X]} (m:h=C a*X^4+C b*X^2+C c)
  (A:X∣b) (D:X^2∣b->¬X^4∣h.eval (C α))
  (f:I-> Prop) (e:I-> FractionRing L[X]) (k:I->ℕ)
  (q:∀i,f i-> high 0 (e i)/\high 1 (e i+φ (C α)))
  (l:∀i,f i-> high (k i) (V(e i) h)):
  ∃T:L[X],T.eval 0=α/\∀i,f i-> high (k i+1) ((e i+φ T)^4):=by
  let s:=Finset.univ.filter f
  by_cases z:s.Nonempty
  ·obtain⟨i,B,o⟩:=Finset.exists_max_image s k z
   have v:f i:=(Finset.mem_filter.mp B).2
   obtain⟨T,x⟩:=fP9 (k i+1) (q i v).1
   have d:high 1 (φ (T+C α)):=by
    have n:=(x.down (Nat.le_add_left 1 (k i))).add (q i v).2
    rw[map_add]
    rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at n
    exact n
   have u:=a1F d
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_C] at u
   refine⟨T,?_,?_⟩
   ·rw[<-CharTwo.sub_eq_add] at u
    exact sub_eq_zero.mp u
   intro j g
   have w:high 1 (e j+φ T):=by
    rw[map_add,add_comm] at d
    have s:=(q j g).2.add d
    rwa [<-add_assoc,add_assoc (e j),CharTwo.add_self_eq_zero,add_zero] at s
   by_cases r:X^2∣b
   ·have G:=iPZ m r (D r) (q j g).2 (l j g)
    exact(w.pow 4).down (by omega)
   apply iU0 (t:=a) A r w
   rw[cRD m]
   exact(l j g).add (ekb m _ (x.down
    (Nat.le.step (o j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))))
     ((l i v).down (o j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))))
  refine⟨C α,eval_C,fun j g=>?_⟩
  exact(z ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩⟩).elim
end
section
def liftQ (A f h:BiPoly L) (c:L):=
 A*(C X*f+(X+C (C c))*h)
lemma hyS (c:L) (a:A.natDegree<=4) (b:f.natDegree<=5) (d:h.natDegree<=4):
 (liftQ A f h c).natDegree<=9:=by
 have r:((X:BiPoly L)+C (C c)).natDegree<=1:=natDegree_add_le _ _ |>.trans (by simp)
 have u:(C (X:L[X])*f).natDegree<=5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
 have v:(((X:BiPoly L)+C (C c))*h).natDegree<=5:=natDegree_mul_le.trans (by omega)
 exact natDegree_mul_le.trans (Nat.add_le_add a ((natDegree_add_le _ _).trans (max_le u v)))
include N in
lemma iWJ (s:ℕ) (c:L) (m:h=C X*A+g)
 (yy:high 0 y) (j:high 1 (y+φ (C c)))
 (b:high s (V(y) h)) (e:high (s+1) (V(y) g))
 (a:V(y) h*d.d1 y=V(y) f):
 high (3*s+2) (φ X*(V(y) h^3*d.d2 y)+V(y) h*V(y) (liftQ A f h c)):=by
 have k:=(usU N yy).2
 have t:=dxM N c j
 have l:V(y) h=φ X*V(y) A+V(y) g:=by
  simpa only[map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) m
 have o:high s (φ X*V(y) A):=by
  have n:φ X*V(y) A=V(y) h+V(y) g:=by
   rw[l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[n];exact b.add (e.down (by omega))
 have r:=high.mul ((high.auu (K:=L) 2).mul e) k
 have q:=high.mul o t
 have z:=high.mul (high.pow b 2) (high.add q (high.down r (by omega)))
 rw[show s*2+(s+3)=3*s+2+1 by omega,map_pow] at z
 apply peel
 convert z using 1
 rw[liftQ,map_mul,map_add,map_mul,map_mul,map_add]
 simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
 rw[<-a,l]
 ring
lemma fQB (g:h.natDegree<=4) (d:f.natDegree<=5) (b:A.natDegree<=4)
  (c:L)(r:L[X]) (bd:B.natDegree<=e) (a:13<=e):
  (C (X:L[X])*B+h*(C r*liftQ A f h c)).natDegree<=e:=by
  have v:=(natDegree_C_mul_le r (liftQ A f h c)).trans (hyS c b d g)
  exact(natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans bd)
   (natDegree_mul_le.trans (by omega)))
include N in
lemma fOQ {r:L[X]} {s k:ℕ} (c:L) (m:h=C X*A+g)
 (yy:high 0 y) (e:high 1 (y+φ (C c)))
 (j:high s (V(y) h)) (l:high (s+1) (V(y) g))
 (b:V(y) h*d.d1 y=V(y) f)
 (a:V(y) B=φ r*(V(y) h^3*d.d2 y)) (n:X^k∣r):
 high (3*s+k+2) (V(y) (C X*B+h*(C r*liftQ A f h c))):=by
 have z:=(aTm n).mul (iWJ N s c m yy e j l b)
 rw[show k+(3*s+2)=3*s+k+2 by omega] at z
 convert z using 1
 rw[map_add,map_mul,map_mul,map_mul,a]
 simp only[coe_eval₂RingHom,eval₂_C]
 ring
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
lemma bh9 {k:ℕ} (c:Q.eval 0≠0) (b:Q≠0) (d:φ Q*y=φ P)
 (a:h.natDegree<=4) (x:X^k∣form h 4 P Q):high k (V(y) h):=by
 have r:=aTm x
 rw[aUW h 4 a b d,<-map_pow] at r
 exact aGk (by rw[eval_pow];exact pow_ne_zero 4 c) r
lemma bzY {k:ℕ} (b:Q≠0) (c:φ Q*y=φ P)
 (bd:B.natDegree<=e) (a:high k (V(y) B)):X^k∣form B e P Q:=by
 apply a1F
 rw[aUW B e bd b c]
 simpa only[zero_mul,zero_add] using ((high.basic Q).pow e).mul a
variable {I:Type} {r:L[X]} {Vv:ℕ}
lemma ii9 (a:h.natDegree<=4) (h0:h=C X*A):A.natDegree<=4:=by
 by_cases u:A=0
 ·simp[u]
 rw[h0,natDegree_mul (C_ne_zero.mpr X_ne_zero) u,natDegree_C,zero_add] at a
 exact a
include N in
lemma ctp (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (n:h.natDegree<=4) (K:f.natDegree<=5) (bd:B.natDegree<=e) (l:13<=e)
  (x:∀i,Q i≠0) (a:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (q:∀i,φ (Q i)*y i=φ (P i))
  (o:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (c:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (R:C X∣h) (G:X^Vv∣r) (T:∀i,X^(k i)∣form h 4 (P i) (Q i)):
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(B+h*A).natDegree<=e /\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
  obtain⟨H,v⟩:=R
  have M:=ii9 n v
  let D:=C r*(H*(f+(X+C (C α))*H))
  have m:C X*D=C r*liftQ H f h α:=by
   dsimp only[D,liftQ];rw[v];ring
  have t:C X*(B+h*D)=C X*B+h*(C r*liftQ H f h α):=by rw[<-m];ring
  have j:(B+h*D).natDegree<=e:=by
   by_cases z:B+h*D=0
   ·simp[z]
   have J:=fQB n K M α r bd l
   rwa [<-t,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at J
  refine⟨D,?_,j,?_⟩
  ·intro S
   have w:(X:L[X])∣r:=dvd_trans (dvd_pow_self _ S.ne') G
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) w) _
  intro i b
  have U:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at b
   exact(a i).elim (fun h=>h b) (fun h=>h z)
  obtain⟨W,O⟩:=bOG (a i) b (q i)
  apply bzY (x i) (q i) j
  apply peel
  have u:=fOQ N (s:=k i) α (h:=h) (A:=H) (g:=0) (by rwa [add_zero]) W O
   (bh9 U (x i) (q i) n (T i)) (by rw[map_zero];exact high.vanish _)
   (o i).symm (c i) G
  rw[<-t,map_mul] at u
  simpa only[coe_eval₂RingHom,eval₂_C] using u
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
def b0p (a T:L[X]):BiPoly L:=C a*(X+C T)^4
lemma hyU {a b c T:L[X]} {α:L} (e:h=C a*X^4+C b*X^2+C c)
 (q:h.natDegree<=4) (k:X∣b) (h0:X∣h.eval (C α)) (r:T.eval 0=α):
 ∃A:BiPoly L,A.natDegree<=4/\h=C X*A+b0p a T:=by
 have j:b.eval 0=0:=by rwa [X_dvd_iff,coeff_zero_eq_eval_zero] at k
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,e] at h0
 simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow,j,zero_mul,add_zero] at h0
 have t:c.eval 0=a.eval 0*α^4:=by
  rw[add_comm,<-CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
 have o:(h-b0p a T).map (evalRingHom 0)=0:=by
  rw[Polynomial.map_sub,e,b0p]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   coe_evalRingHom,j,r,t,map_zero,zero_mul,add_zero]
  have d:((X:L[X])+C α)^4=X^4+C α^4:=by
   have f(z w:L[X]):(z+w)^2=z^2+w^2:=by
    linear_combination (z*w)*CharTwo.two_eq_zero (R:=L[X])
   rw[show (X+C α)^4=((X+C α)^2)^2 by ring,f,f];ring
  rw[d,map_mul,map_pow,mul_add,sub_self]
 have l:C X∣h-b0p a T:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,o,coeff_zero]
 obtain⟨A,g⟩:=l
 refine⟨A,?_,sub_eq_iff_eq_add.mp g⟩
 by_cases n:A=0
 ·simp[n]
 have m:(b0p a T).natDegree<=4:=by
  unfold b0p
  apply(natDegree_C_mul_le _ _).trans
  have u:((X:BiPoly L)+C T).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_pow];omega
 have s:=(natDegree_sub_le _ _).trans (max_le q m)
 rwa [g,natDegree_mul (C_ne_zero.mpr X_ne_zero) n,natDegree_C,zero_add] at s
lemma iH2 {D:BiPoly L} (f:h.natDegree<=4) (bd:B.natDegree<=e)
 (c:(C X*B+h*D).natDegree<=e) (d:(C (X:L[X]))^2∣D):
 ∃D':BiPoly L,C X∣D'/\C X*B+h*D=C X*(B+h*D')/\(B+h*D').natDegree<=e:=by
 obtain⟨a,rfl⟩:=d
 have b:C X*B+h*((C X)^2*a)=C X*(B+h*(C X*a)):=by ring
 refine⟨_,dvd_mul_right _ _,b,?_⟩
 by_cases z:B+h*(C X*a)=0
 ·simp[z]
 rwa [b,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at c
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
variable {I:Type} [Fintype I] {r a b c:L[X]} {Vv:ℕ}
include N in
lemma iBb (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (z:h.natDegree<=4) (fd:f.natDegree<=5) (bd:B.natDegree<=e) (w:13<=e)
  (J:∀i,Q i≠0) (m:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (G:∀i,φ (Q i)*y i=φ (P i))
  (M:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (o:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (x:h=C a*X^4+C b*X^2+C c) (O:X∣b) (h0:X∣h.eval (C α))
  (m3:X^2∣b->¬X^4∣h.eval (C α))
  (W:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)) (v:Vv=0\/2<=Vv):
  let u:=if Vv=0 then 1 else 0
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(C (X^u)*B+h*A).natDegree<=e /\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+(u+1))∣form (C (X^u)*B+h*A) e (P i) (Q i):=by
  let j:=fun i=>(P i).eval 0=α*(Q i).eval 0
  have K (i:I)(g:j i):high 0 (y i)/\high 1 (y i+φ (C α)):=bOG (m i) g (G i)
  have R (i:I)(g:j i):high (k i) (V(y i) h):=by
   have qn:(Q i).eval 0≠0:=by
    intro zero
    unfold j at g
    rw[zero,mul_zero] at g
    exact(m i).elim (fun h=>h g) (fun h=>h zero)
   exact bh9 qn (J i) (G i) z (kh i)
  obtain⟨T,te,s⟩:=f4i x O m3 j y k K R
  obtain⟨H,ad,eq⟩:=hyU x z O h0 te
  let D:=C r*liftQ H f h α
  have n:(C X*B+h*D).natDegree<=e:=fQB z fd ad α r bd w
  have t (i:I) (g:j i):high (3*k i+Vv+2) (V(y i) (C X*B+h*D)):=by
   apply fOQ N α eq (K i g).1 (K i g).2 (R i g) _ (M i).symm (o i) W
   have q:=(high.basic a).mul (s i g)
   rw[zero_add] at q
   simpa only[b0p,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
  dsimp only
  by_cases ze:Vv=0
  ·rw[if_pos ze,pow_one]
   refine⟨D,by omega,n,fun i g=>bzY (J i) (G i) n (t i g)⟩
  rw[if_neg ze,pow_zero,map_one,one_mul]
  have dd:(C (X:L[X]))^2∣D:=by
   have p:(X:L[X])^2∣r:=dvd_trans (pow_dvd_pow _ (show 2<=Vv by omega)) W
   rw[<-map_pow]
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) p) _
  obtain⟨U,du,q,l⟩:=iH2 z bd n dd
  refine⟨U,fun _=>du,l,?_⟩
  intro i g
  apply bzY (J i) (G i) l
  apply peel
  have S:=t i g
  rw[q,map_mul] at S
  simpa only[coe_eval₂RingHom,eval₂_C] using S
end
section
variable {I:Type} {r:L[X]} {Vv:ℕ}
include N in
lemma fUn (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (j:h.natDegree<=4) (s:f.natDegree<=5) (bd:B.natDegree<=e) (o:13<=e)
  (n:∀i,Q i≠0) (a:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (m:∀i,φ (Q i)*y i=φ (P i))
  (l:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (c:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (R:4<=Vv) (M:X^Vv∣r) (x:∀i,X^(k i)∣form h 4 (P i) (Q i)):
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(B+h*A).natDegree<=e /\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
  obtain⟨p,w⟩:=M
  let q:=X^(Vv-2)*p
  have G:(X:L[X])^2*q=r:=by
   dsimp only[q]
   rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le (by omega:2<=Vv),w]
  let D:=C q*liftQ h f h α
  have O:D.natDegree<=9:=
   (natDegree_C_mul_le _ _).trans (hyS α j s j)
  have g:(B+h*D).natDegree<=e:=
   (natDegree_add_le _ _).trans (max_le bd (natDegree_mul_le.trans (by omega)))
  refine⟨D,?_,g,?_⟩
  ·intro _
   have K:(X:L[X])∣q:=dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) K) _
  intro i b
  have H:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at b
   exact(a i).elim (fun h=>h b) (fun h=>h z)
  obtain⟨S,v⟩:=bOG (a i) b (m i)
  apply bzY (n i) (m i) g
  have t:=bh9 H (n i) (m i) j (x i)
  have J:high (Vv-2) (φ q):=aTm (dvd_mul_right _ _)
  have u:=(J.mul (t.pow 3)).mul (dxM N α v)
  rw[show Vv-2+k i*3+3=3*k i+Vv+1 by omega] at u
  convert u using 1
  dsimp only[D,liftQ]
  simp only[_root_.map_add,_root_.map_mul]
  rw[c,<-G,map_mul,map_pow,l]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X]
  ring
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
section
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
end
section
variable {I:Type} {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]}
variable (v:Frame w G H J e g h B P Q)
namespace Frame
include v
lemma hFc (x α:L) (p:I->ℕ)
  (a:13<=e)
  (b:∀i,p i=if (P i).eval x=α*(Q i).eval x then 1 else 0)
  (raw:∀i,X^(3*agb w H 4 h P Q (some x) i+2*ald w G g (some x))∣
   form (RG w J B (some x)) e (up w P Q (some x) i) (dn Q (some x) i)):
  aNz (RG w H h (some x)) (RG w J B (some x)) e (up w P Q (some x)) (dn Q (some x))
   (agb w H 4 h P Q (some x)) p α (ald w G g (some x)):=by
 refine⟨⟨?_,natDegree_map_le.trans v.sheet.bd,?_,fun i=>ay3 (v.sheet.qn i) _ _,
   v.sheet.brn _,?_,fun i=>rfl⟩,a,?_,?_,raw⟩
 ·exact(aUL v.btC.gn w H _).2.trans v.hd
 ·rw[RG,RG,resultant_map_map]
  exact(map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr v.rn
 ·intro i
  rw[up,dn,aIo 4 v.hc (v.sheet.pd i)]
  exact ay3 (v.fn i) _ _
 ·intro i
  simpa only[up,dn,uni,taylor_eval,zero_add] using b i
 intro d
 apply(v.sheet.epv (some x)).resolve_left
 intro c
 have gd:(RG w G g (some x)).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
 rw[eq_C_of_natDegree_eq_zero gd,Polynomial.map_C,coe_evalRingHom] at c
 have j:(RG w G g (some x)).coeff 0≠0:=by
   rw[<- gd]
   exact leadingCoeff_ne_zero.mpr (aUL v.sheet.gn w G _).1
 have f:((RG w G g (some x)).coeff 0).eval 0=0:=(rootMultiplicity_pos j).mp d
 exact c (by rw[f,C_0])
lemma cpp (x:L) {f:L[X][X]} {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
  (e:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y /\
     V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
  let b:=RG w H h (some x)
  let j:=f.map (Xd x)
  let a:=RG w G g (some x)
  let c:=RG w J B (some x)
  let r:=(a.coeff 0)^2
  X^(2*ald w G g (some x))∣r /\
  ∃y:I-> FractionRing L[X],(∀i,φ (dn Q (some x) i)*y i=φ (up w P Q (some x) i)) /\
    (∀i,V(y i) j=V(y i) b*d.d1 (y i)) /\
    (∀i,V(y i) c=φ r*(V(y i) b^3*d.d2 (y i))):=by
  intro b j a c r
  let y:=fun i=>φ (P i)/φ (Q i)
  refine⟨?_,fun i=>SV.move x (y i),?_,?_,?_⟩
  ·rw[mul_comm,pow_mul]
   exact pow_dvd_pow_of_dvd (by simpa only[ald,a,map_zero,sub_zero] using pow_rootMultiplicity_dvd (a.coeff 0) 0) _
  ·intro i
   change φ (taylor x (Q i))*SV.move x (y i)=φ (taylor x (P i))
   rw[<-aWU,<-aWU,<-map_mul]
   have k:φ (Q i)≠0:=(map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (v.sheet.qn i)
   rw[show φ (Q i)*y i=φ (P i) from mul_div_cancel₀ _ k]
  ·intro i
   have u:=congrArg (SV.move x) (e i).1
   rw[map_mul,SV.aSW,SV.aSW,(u4s N x (y i)).1] at u
   exact u
  intro i
  have u:=congrArg (SV.move x) (e i).2
  rw[map_mul,map_mul,map_pow,map_pow,SV.aSW,SV.aSW,SV.aSW,(u4s N x (y i)).2,mul_assoc] at u
  have gd:a.natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
  have l:V(SV.move x (y i)) a=φ (a.coeff 0):=by
   exact(congrArg (V(SV.move x (y i))) (eq_C_of_natDegree_eq_zero gd)).trans (eval₂_C _ _)
  unfold r
  rw[map_pow,<-l]
  exact u
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
