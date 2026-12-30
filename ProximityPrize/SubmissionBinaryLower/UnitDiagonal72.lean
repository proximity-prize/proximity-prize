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
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix XC)
variable {M:Finset L}
namespace AOj
variable {C:Finset I} (b:AOj U D P S r t u g ix C) (w:CMA M U D P S r t u g)
include w
omit w in
theorem RWK (j:K) (hj:j∈U) (lim:good D P S t j C<=1477900):
  4363970000000000-5000000000*(KG D:ℤ)<=gram (targets D) b.row j j:=by
 have sz:=ByU D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.Ya i hi).2.2 j hj
 have AwU:(∑i∈regular D,Bfe D P S t j C i)<=good D P S t j C:=by
  rw[<-D0Q]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have IuN:(∑i∈regular D,(Bfe D P S t j C i:ℤ))<=1477900:=by
  exact_mod_cast AwU.trans lim
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (HTL D).injOn,KG]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
variable {s:ℤ} (ct:AYY D) (ok:rate D r t u ix XC s C.card)
variable (fm:∀j∈U,1479061<=good D P S t j C+XC)
include a ct ok fm in
theorem O4J (Yw:2401<=XC) (Kw:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.ON M) (b.BvF (CiW D r t u ix C.card 8)) j k<=10000*(s*10000000000-7000000*(KG D:ℤ))/\
  (s<=516 ->1477900<good D P S t j C ->1477900<good D P S t k C ->
   gram (b.ON M) (b.BvF (CiW D r t u ix C.card 8)) j k<= -10000000000000000):=by
 have jp:=b.Ep5 a w ct ok fm j hj
 have kp:=b.Ep5 a w ct ok fm k hk
 have js:1479061<=good D P S t j C+XC:=fm j hj
 have ks:1479061<=good D P S t k C+XC:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold AAO width at jp kp
 unfold width at pair
 have ad:=b.Flm a w ct Kw loC cl j hj k hk 8 (by decide)
 rw[gs] at ad
 clear * - ad jp kp js ks pair Yw
 split at ad<;>omega
def IEG (D:Mt) (span:ℕ) (s:ℤ) (B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N/\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=765000/\s<=516/\2*l+(KG D:ℤ)<=872794/\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<=m+2*1479061+1048575/\
  s*10000<=e+7*(KG D:ℤ)/\
  umd.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem SPI (Yw:2401<=XC) (Kw:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (ct:AYY D) (s:ℤ) (B:ℕ)
  (qt:IEG D (3*(r.natDegree+t.natDegree+ix)+2*XC) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+XC)
  (ok:rate D r t u ix XC s C.card):
  U.card<=B+7651:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1477900
 let W:=U.filter fun j=>¬good D P S t j C<=1477900
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.ON M) (b.BvF (CiW D r t u ix C.card 8)) j j<=m*100000000000000:=by
  have jp:=b.Ep5 a w ct ok fm j hj
  have js:1479061<=good D P S t j C+XC:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold AAO width at jp
  unfold B47 cover at er
  have ad:=b.Flm a w ct Kw loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear * - ad jp js er sd tl Yw
  split at ad<;>omega
 have A5B:=b.O4J a w ct ok fm Yw Kw loC cl
 have hi:W.card<=7651:=by
  apply u3i.high W (b.ON M) (b.BvF (CiW D r t u ix C.card 8))
  .intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (A5B i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.BvF (CiW D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  .push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only [mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.Ik0 a]
   have bd:=b.RWK i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (A5B i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end AOj
end
end udI
theorem SNF (ct:AYY D) (Kw:∀i,D.k i<=3)
  (U:Finset K) (P:K->K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (XC:ℕ) (Yw:2401<=XC) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (AGy:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+XC)
  (s:ℤ) (B:ℕ) (qt:udI.AOj.IEG D (2*XC) s B)
  (ok:udI.AOj.rate D 1 1 1 0 XC s C.card) (cl:C.card<=D.n0):
  U.card<=B+7651:=by
 have a:=udI.scalar inj deg graph (XC:=XC) (fun y hy=>(AGy y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.FpB ct Kw (udI.LHj ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.SPI a w Yw Kw loC cl ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.AOj.good,one_mul] using AGy) (by simpa only [natDegree_one] using ok)
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
