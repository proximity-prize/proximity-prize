import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartCount
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {C : Finset I} {M : Finset L} {d : Option L → uc7}
def sites (d:Option L->uc7) (M:Finset L):=active (places M) fun v => (d v).d
def funds (d:Option L->uc7) (M:Finset L):=∑ v ∈ places M,(d v).d.cost
def reward (d:Option L->uc7) (M:Finset L) (i:K):=∑ v ∈ places M,(d v).credit i
def tally (d:Option L->uc7) (M:Finset L) (i j:K):=∑ v ∈ places M,(d v).cnt i j
def wt (d:Option L->uc7) (k:Coord L):ℚ:=(d k.1).d.wt k.2
def hit (d:Option L->uc7) (i:K) (k:Coord L):ℚ:=
 if (d k.1).scored i k.2 then 1 else 0
def third (D:ubN):=Finset.univ.filter fun i:I => D.k i=3
def delta (D:ubN) (p a:ℚ) (k:Coord L):=
 if k ∈ (third D).image (target D) then 100000*p else a
def center (D:ubN) (t:K[X]) (p a:ℚ) (k:Coord L):=
 if k ∈ Ledger.qjT D t then delta D p a k else 0
def wuS77 (d:Option L->uc7) (D:ubN) (t:K[X]) (p a:ℚ) (i:K) (k:Coord L):=
 10000000*hit d i k-(100+p)*wt d k+center D t p a k
def fee (p a w:ℚ):=2*(100+p)*a*w-a^2
def debit (d:Option L->uc7) (D:ubN) (p a:ℚ) (i j:K) (k:Coord L):=
 fee p (delta D p a k) (wt d k)-10000000*delta D p a k*(hit d i k+hit d j k)
theorem moments (d:Option L->uc7) (M:Finset L) (i j:K) :
 (∑ k ∈ sites d M,wt d k^2)=(funds d M:ℚ)/\
 (∑ k ∈ sites d M,hit d i k*wt d k)=(reward d M i:ℚ)/\
 (∑ k ∈ sites d M,hit d i k*hit d j k)=(tally d M i j:ℚ):=by
 unfold sites active funds reward tally
 simp only [Finset.sum_sigma,Deck.cost,uc7.points,uc7.cnt,uc7.both,Finset.card_filter,wt,hit]
 push_cast
 refine ⟨rfl,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro v _ <;>
  apply Finset.sum_congr rfl <;> intro k _ <;> split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero,
   Nat.cast_one,Nat.cast_zero,not_true_eq_false,not_false_eq_true,and_self,true_and,false_and,and_true,and_false]
structure Marks (D : ubN) (U : Finset K) (P S : K → K[X]) (t : K[X])
 (C:Finset I) (d:Option L->uc7) (mark:ℕ):Prop where
 key : ∀ i ∈ Ledger.zCT D t,[y D i] ∈ (d (some (x i))).d.keys
 first : ∀ i ∈ Ledger.zCT D t,D.k i=1->(mark:ℚ) ≤ wt d (target D i)
 second : ∀ i ∈ regular D,wt d (target D i)=70500
 last : ∀ i ∈ Ledger.zCT D t,D.k i=3->wt d (target D i)=100000
 fits : ∀ j ∈ U,∀ i ∈ Ledger.zCT D t,hit d j (target D i) ≤ (wks D P S t j C i:ℚ)
variable {mark : ℕ}
theorem makeMarks (cap : ∀ i,D.k i ≤ 3) (lo : ∀ i ∈ C,D.k i=0)
 (two : ∀ i ∈ regular D,[y D i] ∈ (d (some (x i))).d.keys/\
  (d (some (x i))).d.wt [y D i]=70500/\∀ j ∈ U,
  (70500:ℤ)^2<=(d (some (x i))).value j [y D i]*(d (some (x i))).value j [y D i]
   + 4100000000*(wks D P S t j C i:ℤ))
 (other : ∀ i,t.eval (BinaryIRSProfile.domain i) ≠ 0->
  (D.k i=3->[y D i] ∈ (d (some (x i))).d.keys/\
   (d (some (x i))).d.wt [y D i]=100000/\
   ∀ j ∈ U,(d (some (x i))).scored j [y D i]->i ∈ uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i] ∈ (d (some (x i))).d.keys/\
   mark<=(d (some (x i))).d.wt [y D i]/\
   ∀ j ∈ U,(d (some (x i))).scored j [y D i]->i ∈ uff D (P j) (S j*t) t)) :
 Marks D U P S t C d mark:=by
 constructor
 ·intro i hi
  obtain ⟨n,h⟩:=(Finset.mem_filter.mp hi).2
  have:=cap i
  rcases (show D.k i=1\/D.k i=2\/D.k i=3 by omega) with e|e|e
  ·exact ((other i h).2 e).1
  ·exact (two i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)).1
  exact ((other i h).1 e).1
 ·intro i hi e
  exact Nat.cast_le.mpr (((other i (Finset.mem_filter.mp hi).2.2).2 e).2.1)
 ·intro i hi
  change ((d (some (x i))).d.wt [y D i]:ℚ)=_
  rw [(two i hi).2.1]
  norm_num
 ·intro i hi e
  change ((d (some (x i))).d.wt [y D i]:ℚ)=_
  rw [((other i (Finset.mem_filter.mp hi).2.2).1 e).2.1]
  norm_num
 intro j hj i hi
 obtain ⟨n,h⟩:=(Finset.mem_filter.mp hi).2
 have:=cap i
 change (if (d (some (x i))).scored j [y D i] then (1:ℚ) else 0)<=_
 split
 ·next sc =>
   have mem:i ∈ uff D (P j) (S j*t) t:=by
    rcases (show D.k i=1\/D.k i=2\/D.k i=3 by omega) with e|e|e
    ·exact ((other i h).2 e).2.2 j hj sc
    ·obtain ⟨_,q,s⟩:=two i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
     have b:=s j hj
     by_contra bad
     have z:wks D P S t j C i=0:=if_neg fun a => bad (Finset.mem_sdiff.mp a).1
     rw [uc7.value,q,if_pos sc,z] at b
     norm_num at b
    exact ((other i h).1 e).2.2 j hj sc
   have z:wks D P S t j C i=1:=if_pos (Finset.mem_sdiff.mpr ⟨mem,fun a => n (lo i a)⟩)
   simp [z]
 exact Nat.cast_nonneg _
variable (b : Marks D U P S t C d mark) (graph : udI D U P S r t u g ix loss)
 (ground:Ground M U D P S r t u g)
include b ground in
theorem contains:Ledger.qjT D t ⊆ sites d M:=by
 intro k hk
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
 have hm:some (x i) ∈ places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,ground.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 exact Finset.mem_sigma.mpr ⟨hm,b.key i hi⟩
include graph in
theorem regSub:regular D ⊆ Ledger.zCT D t:=by
 intro i hi
 have h:D.k i=2:=(Finset.mem_filter.mp hi).2
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,graph.clear i (by omega)⟩
theorem deltaAt (D:ubN) (i:I) (p a:ℚ) :
 delta D p a (target D i)=if D.k i=3 then 100000*p else a:=by
 simp only [delta,Finset.mem_image_of_mem,Finset.mem_image,(zoo D).eq_iff,
  exists_eq_right,third,Finset.mem_filter,Finset.mem_univ,true_and]
include b ground in
theorem expansion (p a:ℚ) (i j:K) :
 Count77.gram (sites d M) (wuS77 d D t p a) i j +
  (∑ z ∈ Ledger.zCT D t,debit d D p a i j (target D z))=
 (100+p)^2*funds d M+100000000000000*tally d M i j -
  10000000*(100+p)*((reward d M i:ℚ)+reward d M j):=by
 have eq:(∑ z ∈ Ledger.zCT D t,debit d D p a i j (target D z))=
  ∑ k ∈ sites d M,if k ∈ Ledger.qjT D t then debit d D p a i j k else 0:=by
  rw [<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (contains b ground),
   Ledger.qjT,Finset.sum_image (zoo D).injOn]
 obtain ⟨f,e,m⟩:=moments d M i j
 rw [eq,<- f,<- e,<- m,<- (moments d M j j).2.1]
 unfold Count77.gram
 simp only [Finset.mul_sum,<- Finset.sum_add_distrib,<- Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro k _
 unfold wuS77 center debit fee
 split <;> ring
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
