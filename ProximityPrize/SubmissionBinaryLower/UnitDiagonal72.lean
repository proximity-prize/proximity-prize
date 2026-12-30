import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
include w
omit w in
theorem uAtS (j:K) (hj:j∈U) (lim:good D P S t j C<=1477405) :
  4366000000000000-5000000000*(bad D:ℤ)<=gram (targets D) b.row j j:=by
 have sz:=sumsR D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,kept50 D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(kept50 D P S t j C i:ℤ))<=1477405:=by
  exact_mod_cast hits.trans lim
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (target_inj D).injOn,bad]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
variable {s:ℤ} (ct:ChartNative47 D) (ok:rate D r t u ix loss s C.card)
variable (fm:∀j∈U,1479061<= good D P S t j C+loss)
include a ct ok fm in
theorem side72 (wide:2401<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
  gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j k <= 10000*(s*10000000000-7000000*(bad D:ℤ)) /\
  (s<=516 -> 1477405< good D P S t j C -> 1477405< good D P S t k C ->
   gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j k <= -100000000000000):=by
 have jp:=b.fee_bound a w ct ok fm j hj
 have kp:=b.fee_bound a w ct ok fm k hk
 have js:1479061<= good D P S t j C+loss:=fm j hj
 have ks:1479061<= good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 have ad:gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j k <=
    10000*(gram (b.sites M) b.row j k-1000*boost76 D r t u ix C.card 8+
     580000000*(max 0 ((good D P S t j C:ℤ)-1476660)+max 0 ((good D P S t k C:ℤ)-1476660))):=by
  unfold choose76
  split
  .next pos=>
   rw[if_pos (show (8:ℤ)=8 from rfl)]
   have sp:=b.left49 w ct
   have rj:=(b.right w j hj).1
   have rk:=(b.right w k hk).1
   have sz:=D.hWF_lo
   norm_num[wY] at sz
   unfold R N47.H at sp
   unfold heightH cover N47.H at rj rk
   have lc:=b.lc
   have gd:=natDegree_le_of_dvd a.gt a.tn
   unfold boost76 at pos ⊢
   simp only [if_neg (show ¬((8:ℤ)=11 ∧ 42000<bad D) by omega), if_pos (show (8:ℤ)=8 from rfl)] at pos ⊢
   have cz:b.charge=0:=by simp[charge,b.cz]
   have raw:=b.raw76 w cap 8 j k
   have paid:=b.save76 a cap loC j hj k hk 8 (by decide)
   clear * - pos raw paid sp rj rk sz lc gd cl cz
   simp only [price76] at paid
   lia
  .next neg=>
   have raw:=b.raw76 w cap 0 j k
   simp [adj76] at raw
   omega
 rw[gs] at ad
 clear * - ad jp kp js ks pair wide
 omega
def uAXv (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card<=N /\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=765000/\s<=516/\2*l+(bad D:ℤ)<=873200 /\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<= m+2*1479061+1048575 /\
  s*10000<=e+7*(bad D:ℤ) /\
  umd.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem uCW0 (wide:2401<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:uAXv D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card<=B+765001:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1477405
 let W:=U.filter fun j=>¬good D P S t j C<=1477405
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j j<= m*100000000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  have ad:=b.adjust76 a w ct cap loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear * - ad jp js er sd tl wide
  split at ad <;> omega
 have edge:=b.side72 a w ct ok fm wide cap loC cl
 have sc (i j:K):
   gram (b.sites M) (fun k a=>10*(b.row76 (choose76 D r t u ix C.card 8)) k a) i j=100*gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card<=765001:=by
  apply u3i.high W (b.sites M) (fun k a=>10*(b.row76 (choose76 D r t u ix C.card 8)) k a)
  .intro i hi
   rw[sc]
   have h:=up i (Finset.mem_filter.mp hi).1
   clear * - h ml
   omega
  intro i hi j hj ne
  rw[sc]
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  have h:=(edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
  omega
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.row76 (choose76 D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  .push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only [mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.diag76 a]
   have bd:=b.uAtS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end udI
theorem uCR8 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
  (U:Finset K) (P:K-> K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ) (wide:2401<=loss) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.uAXv D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card<=D.n0) :
  U.card<= B+765001:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.uCW0 a w wide cap loC cl ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
