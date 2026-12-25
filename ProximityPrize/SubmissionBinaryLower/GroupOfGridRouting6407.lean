import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
lemma t3Vrf0Ord_eq_large (mode dg dStarEff k rr:ℕ)
  (hdg_pos:0<dg) (hds_pos:0<dStarEff)
  (hdg_even:2*(dg/2)=dg) (hds_even:mode=3→2*(dStarEff/2)=dStarEff)
  (hk:dStarEff+3≤k):
  t3Vrf0Ord mode dg dStarEff k rr=2*dg*k+dStarEff*rr-dStarEff*dg:=by
 have hk0:(k == 0)=false:=by simp;omega
 have hdg_half_pos:0<dg/2:=by omega
 have h2km2:dStarEff+4≤2*k-2:=by omega
 have hvp_le: ∀ (rre:ℕ),
   ((List.range (dStarEff+1)).map (fun d0=>
    resOrdExact d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min
     (resOrdExact 0 (2*k-2) dg rre+dStarEff*(rre-dg)) ≤
   2*dg*k+dStarEff*rre-dStarEff*dg:=by
  intro rre
  have hfold_le_mem: ∀ (l:List ℕ) (init x:ℕ),x∈l→l.foldl Nat.min init≤x:=by
   intro l
   induction l with
   | nil=> intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx
    simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have hle: ∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z≤z:=by
      intro l';induction l' with
      | nil=> intro _;exact le_rfl
      | cons b bs ih'=> intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (hle t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
  have hmem:resOrdExact dStarEff (2*k-2) dg rre+(dStarEff-dStarEff)*(rre-dg) ∈
    (List.range (dStarEff+1)).map (fun d0=>
     resOrdExact d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg)):=
   List.mem_map.mpr ⟨dStarEff,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine (hfold_le_mem _ _ _ hmem).trans ?_
  simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold resOrdExact
  have hds0:dStarEff≠0:=Nat.ne_of_gt hds_pos
  have hdg0:dg≠0:=Nat.ne_of_gt hdg_pos
  simp only[hds0,hdg0, ↓reduceIte]
  have h0:dStarEff-(2*k-2)=0:=by omega
  rw[h0,Nat.zero_mul,Nat.add_zero]
  have h1:dStarEff*dg≤dg*(2*k-2)+dStarEff*rre:=by nlinarith
  have h2:dStarEff*dg≤2*dg*k+dStarEff*rre:=by nlinarith
  zify [h1,h2,show 2≤2*k by omega];nlinarith
 have hvk_std:resOrdWeighted dStarEff (4*k+4) (dg/2) rr 2-2*dg =
   2*dg*k+dStarEff*rr-dStarEff*dg:=by
  rw[resOrdWeighted_eq_of_two_mul_le dStarEff (4*k+4) (dg/2) rr hds_pos hdg_half_pos (by omega)]
  have h1:2*dStarEff*(dg/2)≤(dg/2)*(4*k+4)+dStarEff*rr:=by nlinarith
  have h2:2*dg≤(dg/2)*(4*k+4)+dStarEff*rr-2*dStarEff*(dg/2):=by
   zify [h1];nlinarith
  have h3:dStarEff*dg≤2*dg*k+dStarEff*rr:=by nlinarith
  zify [h1,h2,h3];nlinarith
 unfold t3Vrf0Ord
 simp only[hk0,Bool.false_eq_true, ↓reduceIte,resOrdWeighted2Fast_eq]
 by_cases hm3:mode=3
 ·subst hm3
  simp only[beq_self_eq_true, ↓reduceIte]
  have hds2:2*(dStarEff/2)=dStarEff:=hds_even rfl
  have hds_half_pos:0<dStarEff/2:=by omega
  have hvk_eq: ∀ rq≤rr,
    (2*resOrdWeighted (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq =
    2*dg*k+dStarEff*rr-dStarEff*dg:=by
   intro rq hrq
   rw[resOrdWeighted_eq_of_two_mul_le (dStarEff/2) (2*k+2) (dg/2) (rr-rq)
    hds_half_pos hdg_half_pos (by omega)]
   have h1:2*(dStarEff/2)*(dg/2)≤(dg/2)*(2*k+2)+(dStarEff/2)*(rr-rq):=by nlinarith
   have h2:2*dg≤2*((dg/2)*(2*k+2)+(dStarEff/2)*(rr-rq)-2*(dStarEff/2)*(dg/2)):=by
    zify [h1];nlinarith
   have h3:dStarEff*dg≤2*dg*k+dStarEff*rr:=by nlinarith
   zify [h1,h2,h3,hrq];nlinarith
  have heval_eq: ∀ rq≤rr,
    max ((2*resOrdWeighted (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq)
     (((List.range (dStarEff+1)).map (fun d0=>
      resOrdExact d0 (2*k-2) dg (rr-rq)+(dStarEff-d0)*(rr-rq-dg))).foldl Nat.min
       (resOrdExact 0 (2*k-2) dg (rr-rq)+dStarEff*(rr-rq-dg))+dStarEff*rq) =
    2*dg*k+dStarEff*rr-dStarEff*dg:=by
   intro rq hrq
   rw[hvk_eq rq hrq]
   apply Nat.max_eq_left
   have hvp:=hvp_le (rr-rq)
   have h3:dStarEff*dg≤2*dg*k+dStarEff*(rr-rq):=by nlinarith
   have h4:dStarEff*dg≤2*dg*k+dStarEff*rr:=by nlinarith
   zify [h3,h4,hrq] at hvp ⊢;nlinarith
  have hfold_const: ∀ (l:List ℕ) (f:ℕ→ℕ) (C:ℕ),
    (∀ x∈l,f x=C)→l.foldl (fun acc x=> Nat.min acc (f x)) C=C:=by
   intro l f C hC
   induction l with
   | nil=> rfl
   | cons a t ih=>
    simp only[List.foldl_cons,hC a (by simp),Nat.min_self]
    exact ih (fun x hx=> hC x (by simp[hx]))
  show ((List.range (rr+1)).filter (fun rq=> (rr-rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (max ((2*resOrdWeighted (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq)
     (((List.range (dStarEff+1)).map (fun d0=>
      resOrdExact d0 (2*k-2) dg (rr-rq)+(dStarEff-d0)*(rr-rq-dg))).foldl Nat.min
       (resOrdExact 0 (2*k-2) dg (rr-rq)+dStarEff*(rr-rq-dg))+dStarEff*rq)))
   (max ((2*resOrdWeighted (dStarEff/2) (2*k+2) (dg/2) (rr-rr) 2-2*dg)+dStarEff*rr)
     (((List.range (dStarEff+1)).map (fun d0=>
      resOrdExact d0 (2*k-2) dg (rr-rr)+(dStarEff-d0)*(rr-rr-dg))).foldl Nat.min
       (resOrdExact 0 (2*k-2) dg (rr-rr)+dStarEff*(rr-rr-dg))+dStarEff*rr))=_
  rw[heval_eq rr le_rfl]
  apply hfold_const
  intro rq hrq
  exact heval_eq rq (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hrq).1))
 ·have hm3b:(mode == 3)=false:=beq_false_of_ne hm3
  simp only[hm3b,Bool.false_eq_true, ↓reduceIte]
  split_ifs
  ·rw[hvk_std];exact Nat.max_eq_left (hvp_le rr)
  ·exact hvk_std
structure T3Cert where
 d2:ℕ
 dg:ℕ
 d1:ℕ
 hasDStar:Bool
 dStar:ℕ
 mode:ℕ
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 vlcg:ℕ
 vlch1:ℕ
 vlch2:ℕ
 vrh:ℕ
 vrf0:ℕ
 vx:ℕ
 vh11:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:CapWitness
 deriving Repr
def allNat:ℕ→(ℕ→Bool)→Bool
 | 0,_=> true
 | n+1,p=> p n && allNat n p
lemma allNat_eq_true_iff (n:ℕ) (p:ℕ→Bool):
  allNat n p=true↔∀ i<n,p i=true:=by
 induction n with
 | zero=> simp[allNat]
 | succ n ih=>
  simp only[allNat,Bool.and_eq_true,ih]
  constructor
  ·rintro ⟨hn,hlt⟩ i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
   ·exact hlt i h
   ·exact hn
  ·intro h
   exact ⟨h n (Nat.lt_succ_self n),fun i hi=> h i (Nat.lt_succ_of_lt hi)⟩
def rkDiffNat (d m s k:ℕ):ℕ:=
 if m == 0 then 0 else rankKerDFast m s-rankKerDFast (m-k) (s-d)
lemma rkDiffNat_cast (d m s k:ℕ):
  (rkDiffNat d m s k:ℤ)=rankDiffNum d m s k:=by
 unfold rkDiffNat rankDiffNum
 by_cases hm:m=0
 ·simp[hm]
 ·have hmb:(m == 0)=false:=beq_false_of_ne hm
  simp only[hmb,Bool.false_eq_true, ↓reduceIte]
  have hle:rankKerDFast (m-k) (s-d)≤rankKerDFast m s:=by
   rw[rankKerDFast_eq,rankKerDFast_eq]
   exact (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
  exact Nat.cast_sub hle
lemma nat_sub_cast_eq_max_zero (a b:ℕ):
  ((a-b:ℕ):ℤ)=max (0:ℤ) ((a:ℤ)-(b:ℤ)):=by
 by_cases h:b≤a
 ·rw[Nat.cast_sub h,max_eq_right (by omega)]
 ·rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left (by omega)]
lemma h1U_ge_h1 (ua vg vh1 vh2 k rr:ℕ) (hrr:rr≤2*k):
  ua-(vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr)) ≤
   ua-max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2)):=by
 have h1:min vg vh1*(2*k-1)≤vg*rr+vh1*(2*k-1-rr):=by
  by_cases hr:rr≤2*k-1
  ·have hsum:rr+(2*k-1-rr)=2*k-1:=by omega
   have ha:min vg vh1*rr≤vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg vh1*(2*k-1-rr)≤vh1*(2*k-1-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← hsum,mul_add]
   exact Nat.add_le_add ha hb
  ·have hle:2*k-1≤rr:=by omega
   calc
    min vg vh1*(2*k-1)≤vg*(2*k-1):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤vg*rr:=Nat.mul_le_mul_left vg hle
    _≤vg*rr+vh1*(2*k-1-rr):=Nat.le_add_right _ _
 have h2:min vg (vh1+vh2)*(2*k-2)≤vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
  have hmid:vg*rr+(vh1+vh2)*(2*k-2-rr) ≤
    vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
   have hsub:2*k-2-rr≤2*k-1-rr:=by omega
   have hm:=Nat.mul_le_mul_left vh1 hsub
   rw[add_mul];omega
  refine le_trans ?_ hmid
  by_cases hr:rr≤2*k-2
  ·have hsum:rr+(2*k-2-rr)=2*k-2:=by omega
   have ha:min vg (vh1+vh2)*rr≤vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg (vh1+vh2)*(2*k-2-rr)≤(vh1+vh2)*(2*k-2-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← hsum,mul_add]
   exact Nat.add_le_add ha hb
  ·have hle:2*k-2≤rr:=by omega
   calc
    min vg (vh1+vh2)*(2*k-2)≤vg*(2*k-2):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤vg*rr:=Nat.mul_le_mul_left vg hle
    _≤vg*rr+(vh1+vh2)*(2*k-2-rr):=Nat.le_add_right _ _
 have hmax:max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2)) ≤
   vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=
  max_le (h1.trans (Nat.le_add_right _ _)) h2
 exact Nat.sub_le_sub_left hmax ua
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
section
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
def t3_2BVrf0Sub (dSub k rSub:ℕ):ℕ:=
 if k == 0 then 0
 else
  let vk:=resOrdWeighted2Fast 11 (4*k+4) (dSub/2) rSub-2*dSub
  let vp0:=resOrdExact 0 (2*k-2) dSub rSub+11*(rSub-dSub)
  let vp:=((List.range 12).map (fun d0=>
   resOrdExact d0 (2*k-2) dSub rSub+(11-d0)*(rSub-dSub))).foldl Nat.min vp0
  max vk vp
lemma t3_2BVrf0Sub_eq_large (dSub k rSub:ℕ) (hd:dSub=2∨dSub=4) (hk:14≤k):
  t3_2BVrf0Sub dSub k rSub=2*dSub*k+11*rSub-11*dSub:=by
 have hk0:(k == 0)=false:=by simp;omega
 have hvp_le:((List.range 12).map (fun d0=>
   resOrdExact d0 (2*k-2) dSub rSub+(11-d0)*(rSub-dSub))).foldl Nat.min
    (resOrdExact 0 (2*k-2) dSub rSub+11*(rSub-dSub)) ≤
   2*dSub*k+11*rSub-11*dSub:=by
  have hfold_le_mem: ∀ (l:List ℕ) (init x:ℕ),x∈l→l.foldl Nat.min init≤x:=by
   intro l;induction l with
   | nil=> intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx;simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have hle: ∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z≤z:=by
      intro l';induction l' with
      | nil=> intro _;exact le_rfl
      | cons b bs ih'=> intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (hle t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
  have hmem:resOrdExact 11 (2*k-2) dSub rSub+(11-11)*(rSub-dSub) ∈
    (List.range 12).map (fun d0=> resOrdExact d0 (2*k-2) dSub rSub+(11-d0)*(rSub-dSub)):=
   List.mem_map.mpr ⟨11,List.mem_range.mpr (by omega),rfl⟩
  refine (hfold_le_mem _ _ _ hmem).trans ?_
  simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold resOrdExact
  have h0:11-(2*k-2)=0:=by omega
  rcases hd with rfl | rfl<;>(simp only[OfNat.ofNat_ne_zero, ↓reduceIte,h0,Nat.zero_mul,Nat.add_zero];omega)
 unfold t3_2BVrf0Sub
 simp only[hk0,Bool.false_eq_true, ↓reduceIte,resOrdWeighted2Fast_eq]
 have hvk:resOrdWeighted 11 (4*k+4) (dSub/2) rSub 2-2*dSub =
   2*dSub*k+11*rSub-11*dSub:=by
  rw[resOrdWeighted_eq_of_two_mul_le 11 (4*k+4) (dSub/2) rSub (by omega)
   (by rcases hd with rfl | rfl<;>omega) (by omega)]
  rcases hd with rfl | rfl<;>omega
 rw[hvk];exact Nat.max_eq_left hvp_le
structure T3_2BCert where
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vq:ℕ
 vg1:ℕ
 vh1:ℕ
 vu:ℕ
 vlcq:ℕ
 vlcg1:ℕ
 vlch1:ℕ
 vrq:ℕ
 vx:ℕ
 vrf0q:ℕ
 vrf0g1:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:CapWitness
 deriving Repr
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6407GridRouting
open B6401Params
open B6407T4Rows B6407IntFarkas B6407GridProfile B6407Table4Common B6407Table4K
open Native6407Grid
set_option maxHeartbeats 2400000
