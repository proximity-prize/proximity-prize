import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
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
theorem uAtS (j:K) (hj:j∈U) (lim:good D P S t j C<=1477900):
  0xf8101f1a91400-5000000000*(bad D:ℤ)<=gram (targets D) b.row j j:=by
 have sz:=wvs D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,wks D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(wks D P S t j C i:ℤ))<=1477900:=by
  exact_mod_cast hits.trans lim
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (zoo D).injOn,bad]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
variable {s:ℤ} (ct:ChartNative47 D) (ok:rate D r t u ix loss s C.card)
variable (fm:∀j∈U,1479061<= good D P S t j C+loss)
include a ct ok fm in
theorem FEK (wide:2241<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j k <= 10000*(s*10000000000-7000000*(bad D:ℤ))/\
  (s<=516-> 1477900< good D P S t j C-> 1477900< good D P S t k C->
   gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j k <= -0x2386f26fc10000):=by
 have jp:=b.wxu a w ct ok fm j hj
 have kp:=b.wxu a w ct ok fm k hk
 have js:1479061<= good D P S t j C+loss:=fm j hj
 have ks:1479061<= good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 have ad:=b.zoq a w ct cap loC cl j hj k hk 8 (by decide)
 rw[gs] at ad
 clear*-ad jp kp js ks pair wide
 split at ad<;>omega
def Xmp (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N/\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=765000/\s<=516/\2*l+(bad D:ℤ)<=872794/\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<= m+2*1479061+1048575/\
  s*10000<=e+7*(bad D:ℤ)/\
  umd.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem uCW0 (wide:2241<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:Xmp D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card):
  U.card<=B+7651:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1477900
 let W:=U.filter fun j=>¬good D P S t j C<=1477900
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j j<= m*0x5af3107a4000:=by
  have jp:=b.wxu a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold wkd cover at er
  have ad:=b.zoq a w ct cap loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear*-ad jp js er sd tl wide
  split at ad<;>omega
 have edge:=b.FEK a w ct ok fm wide cap loC cl
 have hi:W.card<=7651:=by
  apply u3i.high W (b.sites M) (b.wuS (wlT D r t u ix C.card 8))
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear*-ml;omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.wuS (wlT D r t u ix C.card 8)) _ (b.sub w) bound (l*0x5af3107a4000) (e*10000000000)
    (m*0x5af3107a4000) B (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/0x5af3107a4000=(e:ℝ)/10000 by ring]
   simpa only [mul_div_cancel_right₀ _ (by norm_num:(0x5af3107a4000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.xiR a]
   have bd:=b.uAtS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear*-bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear*-el;omega)
 omega
end Ledger
end
end udI
theorem uCR8 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
  (U:Finset K) (P:K-> K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ) (wide:2241<=loss) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.Xmp D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card<=D.n0):
  U.card<= B+7651:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.zUa ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.uCW0 a w wide cap loC cl ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucB ucP ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem uCai {D:ubN} (S:ubh D) (ix:ℕ)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (degq:(q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)))
  (capr:(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1):
  let φ:=spatialDegree (rationalOdd (udN D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (spatialDegree (planeValue S)-wY)
  let E₀:=spatialDegree (planeMap q*ud5 S q r)
  E₀+ix<=φ+t-4\/E₀<=2*φ+2*ε-2:=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=>un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p<= r.natDegree\/
   spatialDegree p<= q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  ·left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=ukm pn
   change spatialDegree p<= max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·left;omega
 ·right
  have h:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change (q.natDegree:ℤ)+spatialDegree p-4194304<=
   2*spatialDegree (rationalOdd (udN D))+
    2*max 0 (spatialDegree v-wY)-2
  linarith only[second,h,degq,nn]
theorem uDH3 {D:ubN} {ix:ℕ} (H:uj3 D ix) (r:K[X])
  (r2:r^2=(D.gj 1*D.gj 0).derivative):(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have b:=(u07 H 1).1
 have c:=(u07 H 0).1
 simp[wY] at b c ⊢
 by_cases n:r=0
 ·rw[n,natDegree_zero]
  have:=D.hWF_lo
  simp[wY] at this
  lia
 have rn:(D.gj 1*D.gj 0).derivative≠0:=fun z=>pow_ne_zero 2 n (r2.trans z)
 have hn:(D.gj 1*D.gj 0).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-r2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 1) (q:=D.gj 0)
 lia
theorem uDH2 {D:ubN} (q:K[X]) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative):
  2*(q.natDegree:ℤ)+1<=(D.gj 2).natDegree+((D.gj 1).natDegree:ℤ):=by
 have rn:(D.gj 2*D.gj 1).derivative≠0:=fun z=>pow_ne_zero 2 qn (q2.trans z)
 have hn:(D.gj 2*D.gj 1).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-q2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=D.gj 1)
 lia
end ProximityPrize.SubmissionBinaryLower.ubQ
end
