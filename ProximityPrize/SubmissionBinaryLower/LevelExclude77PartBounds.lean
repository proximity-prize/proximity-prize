import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartGram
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
variable {mark : ℕ} (b : Marks D U P S t C d mark) (graph : udI D U P S r t u g ix loss)
 (ground:Ground M U D P S r t u g)
theorem oneHit (d:Option L->uc7) (i:K) (z:Coord L):hit d i z<=1:=by
 unfold hit
 split <;> norm_num
def charge (D:ubN) (P S:K->K[X]) (t:K[X]) (C:Finset I)
 (i j:K) (p a mark gain:ℚ):=
 fee p a 70500*(2097152-(D.n0:ℚ)-D.n1-D.n3)+fee p a mark*((D.n1:ℚ)-ucL D t)+
 (fee p a 100000+gain)*D.n3-10000000*a*((Ledger.good D P S t i C:ℚ)+Ledger.good D P S t j C)
include b graph in
theorem charges (cap : ∀ i,D.k i ≤ 3) (i:K) (hi:i ∈ U) (j:K) (hj:j ∈ U)
 {p a gain:ℚ} (hp:0<=p) (ha:0<=a) (le:a<=100000*p)
 (hg:gain<=(100000*p-a)^2) :
 charge D P S t C i j p a mark gain<=
  ∑ z ∈ Ledger.zCT D t,debit d D p a i j (target D z):=by
 have step (z:I) :
  fee p a 70500*(1-(zero D z:ℚ)-one D z-three D z)+
  fee p a mark*((one D z:ℚ)-pilot D t z)+(fee p a 100000+gain)*three D z-
  10000000*a*((wks D P S t i C z:ℚ)+wks D P S t j C z)<=
  if z ∈ Ledger.zCT D t then debit d D p a i j (target D z) else 0:=by
  have hc:=cap z
  have e:=graph.clear z
  split
  ·next hz =>
    have nz:=(Finset.mem_filter.mp hz).2
    have q:=mul_le_mul_of_nonneg_left (add_le_add (b.fits i hi z hz) (b.fits j hj z hz))
     (show 0<=10000000*a by positivity)
    rcases (show D.k z=1\/D.k z=2\/D.k z=3 by omega) with hn|hn|hn
    ·have u:=mul_le_mul_of_nonneg_left (b.first z hz hn) (show 0<=2*(100+p)*a by positivity)
     norm_num [zero,one,three,pilot,flag,hn,nz.2,debit,deltaAt,fee]
     linear_combination q+u
    ·have reg:z ∈ regular D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
     norm_num [zero,one,three,pilot,flag,hn,nz.2,debit,deltaAt,fee,b.second z reg]
     linear_combination q
    have pos:=mul_nonneg (sub_nonneg.mpr le)
     (sub_nonneg.mpr (add_le_add (oneHit d i (target D z)) (oneHit d j (target D z))))
    norm_num [zero,one,three,pilot,flag,hn,nz.2,debit,deltaAt,fee,b.last z hz hn]
    linear_combination q+hg+10000000*pos
  ·next hz =>
    have nn:0<=10000000*a*((wks D P S t i C z:ℚ)+wks D P S t j C z):=by positivity
    simp only [Ledger.zCT,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    by_cases f:D.k z=0
    ·simpa [zero,one,three,pilot,flag,f] using nn
    have dry:t.eval (BinaryIRSProfile.domain z)=0:=by by_contra h;exact hz ⟨f,h⟩
    have oo:D.k z=1:=by by_contra h;exact e (by omega) dry
    simpa [zero,one,three,pilot,flag,oo,dry] using nn
 have q:=Finset.sum_le_sum (s:=Finset.univ) fun z _ => step z
 simp only [<- Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
  <- Nat.cast_sum,qK8,qRQ,qOl,qlf,Ledger.fits_sum,Finset.sum_const,Finset.card_univ,
  BinaryIRSProfile.card_index,nsmul_eq_mul,mul_one] at q
 simpa only [charge,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_ofNat] using q
include b graph ground in
theorem zoq77 (cap : ∀ i,D.k i ≤ 3) (i:K) (hi:i ∈ U) (j:K) (hj:j ∈ U)
 {p a gain:ℚ} (hp:0<=p) (ha:0<=a) (le:a<=100000*p)
 (hg:gain<=(100000*p-a)^2) :
 Count77.gram (sites d M) (wuS77 d D t p a) i j+charge D P S t C i j p a mark gain<=
 (100+p)^2*funds d M+100000000000000*tally d M i j -
  10000000*(100+p)*((reward d M i:ℚ)+reward d M j):=by
 rw [<- expansion b ground p a i j]
 exact add_le_add_right (charges b graph cap i hi j hj hp ha le hg) _
include b graph in
theorem diagonal (i:K) (hi:i ∈ U) (lim:Ledger.good D P S t i C<=1477517)
 (p h:ℚ) (small:h<=8000) :
 (7050000-h)^2*(2097152-(Ledger.bad D:ℚ))-(4100000-2*h)*10000000*1477517<=
  Count77.gram (targets D) (wuS77 d D t p (70500*p+h)) i i:=by
 let c:=(4100000-2*h)*10000000
 have pos:0<=c:=by unfold c;linear_combination 20000000*small
 have step (z:I) (hz:z ∈ regular D) :
  (7050000-h)^2-c*(wks D P S t i C z:ℚ)<=
  wuS77 d D t p (70500*p+h) i (target D z)*wuS77 d D t p (70500*p+h) i (target D z):=by
  have ht:=regSub graph hz
  have key:target D z ∈ Ledger.qjT D t:=Finset.mem_image_of_mem _ ht
  have eq:D.k z=2:=(Finset.mem_filter.mp hz).2
  have q:=mul_le_mul_of_nonneg_left (b.fits i hi z ht) pos
  simp only [wuS77,center,if_pos key,b.second z hz,deltaAt,eq,show ¬(2:ℕ)=3 by decide,if_false]
  unfold hit c at q ⊢
  split at q <;> simp only [*,if_true,if_false] <;> linear_combination q
 have total:(∑ z ∈ regular D,wks D P S t i C z)<=1477517:=by
  refine le_trans ?_ lim
  rw [<- Ledger.fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits:(∑ z ∈ regular D,(wks D P S t i C z:ℚ))<=1477517:=by exact_mod_cast total
 have sz:((regular D).card:ℚ)=2097152-(Ledger.bad D:ℚ):=by
  have e:(regular D).card+Ledger.bad D=2097152:=by
   unfold Ledger.bad
   have:=wvs D
   omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast e
 have q:=Finset.sum_le_sum step
 rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,sz,mul_comm] at q
 rw [Count77.gram,targets,Finset.sum_image (zoo D).injOn]
 exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hits pos) _) q
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
