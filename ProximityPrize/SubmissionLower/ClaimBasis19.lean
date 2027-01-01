import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.OrchardProof19x103
import ProximityPrize.SubmissionLower.OrchardGround19
import ProximityPrize.SubmissionLower.OrchardBundle19
import ProximityPrize.SubmissionLower.OrchardProof19x63
import ProximityPrize.SubmissionLower.FixedManyScene19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
section
set_option autoImplicit false
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest.Pack19
open Finset
variable{i u k n:ℕ}{x:Tri}{F:Tri→ℤ}
/-- A radix with a gap between successive signed digits. -/
def radix:ℤ:=35184372088832
def scale(i:ℕ):ℤ:=radix^i
def nearest(i:ℕ)(p:ℤ):=(2*p+scale i)/(2*scale i)
def digit(i:ℕ)(p:ℤ):=nearest i p-radix*nearest (i+1) p
def close(i:ℕ)(p:ℤ):Prop:= |scale i*nearest i p-p| *524288≤ scale i
instance (i:ℕ) (p:ℤ):Decidable (close i p):=by unfold close;infer_instance
theorem moment_linear(x:Tri)(a:ℤ)(f g:Tri→ℤ):
  a*moment x f-moment x g=moment x (fun y=>a*f y-g y):=by
 simp only[moment,Finset.mul_sum, ←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro r _
 ring
private theorem bin_bound{g:ℕ→ℤ}{d:ℤ}(n:ℕ)(h:∀i, |g i| * 524288≤d):
  |∑i∈range (n+1),signBin n i*g i| * 524288≤2^n*d:=by
 apply(mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (show(0:ℤ)≤524288 by decide)).trans
 rw[sum_mul]
 have hsum:(∑i∈range (n+1),(n.choose i:ℤ))=2^n:=by
  exact_mod_cast Nat.sum_range_choose n
 rw[←hsum,sum_mul]
 apply sum_le_sum
 intro i _
 rw[abs_mul,signBin,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
  abs_of_nonneg (Int.ofNat_nonneg _),mul_assoc]
 exact mul_le_mul_of_nonneg_left (h i) (Int.ofNat_nonneg _)
theorem moment_bound{F:Tri→ℤ}{d:ℤ}(x:Tri)(h:∀y, |F y| * 524288≤d):
  |moment x F| * 524288≤2^size x*d:=by
 simp only[moment,mul_assoc, ←Finset.mul_sum,size,pow_add]
 apply bin_bound
 intro i
 apply bin_bound
 intro j
 exact bin_bound _ (fun k=>h (expo x i j k))
theorem scale_pos(i:ℕ):0<scale i:=pow_pos (by decide:(0:ℤ)<radix) i
/-- Numbering from the largest third exponent downwards, within each fixed weight. -/
def ceiling(a:ℕ):=(a*a+6*a)/12
def rank(x:Tri):=ceiling (x.1+2*x.2.1)-x.2.1
private theorem band:Tests.check (fun a=>
  decide (a/2≤ceiling a∧ceiling a≤32) &&
  Tests.check (fun b=>decide (a+3≤b→ceiling a+b/2<ceiling b)) 18) 18=true:=
 by decide+kernel
private theorem in_band{a:ℕ}(ha:a≤17):
  a/2≤ceiling a∧ceiling a≤32:=by
 have h:=Tests.checked band (i:=a) (by omega)
 rw[Bool.and_eq_true] at h
 exact of_decide_eq_true h.1
private theorem apart{a b:ℕ}(ha:a≤17)(hb:b≤17)
  (h:a+3≤b):ceiling a+b/2<ceiling b:=by
 have ht:=Tests.checked band (i:=a) (by omega)
 rw[Bool.and_eq_true] at ht
 have ht':=ht.2
 exact of_decide_eq_true (Tests.checked ht' (i:=b) (by omega)) h
theorem rank_max(x:Tri)(hx:wt x≤17):rank x≤32:=by
 unfold rank
 exact(Nat.sub_le ..).trans (in_band (by unfold wt at hx;omega)).2
theorem rank_unique(x y:Tri)(hx:wt x≤17)(h:wt x=wt y)(e:rank x=rank y):
  x=y:=by
 unfold wt at hx h
 unfold rank at e
 have hx':x.1+2*x.2.1≤17:=by omega
 have hy':y.1+2*y.2.1≤17:=by omega
 have h₁:=in_band hx'
 have h₂:=in_band hy'
 have h₃:=apart hx' hy'
 have h₄:=apart hy' hx'
 have h₅:x.1+2*x.2.1=y.1+2*y.2.1:=by omega
 rw[h₅] at e h₁
 ext<;>omega
def target(x:Tri)(u i:ℕ):ℤ:=
 if wt x=u∧i≤rank x then scale (rank x-i) else 0
def packed(x:Tri)(u:ℕ):ℤ:=
 if wt x=u then scale (rank x) else 0
theorem target_close(x:Tri)(u i:ℕ):
  |scale i*target x u i-packed x u| * 2≤ scale i:=by
 let r:=rank x
 have hp:=scale_pos i
 unfold target packed
 by_cases hw:wt x=u
 · change |scale i*(if wt x=u∧i≤r then scale (r-i) else 0) -
     (if wt x=u then scale r else 0)| * 2≤ scale i
   by_cases hr:i≤r
   · rw[if_pos ⟨hw,hr⟩,if_pos hw,scale,scale,scale,←pow_add,Nat.add_sub_of_le hr,sub_self,abs_zero]
     simpa[scale] using hp.le
   rw[if_neg (by omega),if_pos hw,mul_zero,zero_sub,abs_neg,abs_of_pos (scale_pos r)]
   have ht:r+1≤ i:=by omega
   refine(mul_le_mul_of_nonneg_left (show(2:ℤ)≤radix by decide) (scale_pos r).le).trans ?_
   rw[scale,←pow_succ,scale]
   exact pow_le_pow_right₀ (by decide) ht
 rw[if_neg (by simp[hw]),if_neg hw,mul_zero,sub_zero,abs_zero,zero_mul]
 exact hp.le
private theorem decode{d q c t:ℤ}(hd:0<d)(hq: |d*q-c| * 4≤d)
  (ht: |d*t-c| *2≤d):q=t:=by
 by_contra he
 have hs:d≤ |d*(q-t)| := by
  rw[abs_mul,abs_of_pos hd]
  exact(le_mul_of_one_le_right hd.le (show(1:ℤ)≤ |q-t| by
   have:0 < |q-t| := abs_pos.mpr (sub_ne_zero.mpr he)
   omega))
 rw[mul_sub] at hs
 have htri:=abs_sub_le (d*q) c (d*t)
 rw[abs_sub_comm c (d*t)] at htri
 omega
theorem rounded(hx:wt x≤17)(hF:∀y,close i (F y))
  (hm:moment x F=packed x u):moment x (fun y=>nearest i (F y))=target x u i:=by
 apply decode (scale_pos i) _ (target_close x u i)
 rw[←hm,moment_linear]
 have hb:=moment_bound (F:=fun y=>scale i*nearest i (F y)-F y) x hF
 have hn:size x≤17:=by unfold wt at hx;unfold size;omega
 have h₂:(2:ℤ)^size x≤131072:=
  (pow_le_pow_right₀ (by decide:(1:ℤ)≤2) hn).trans_eq (by decide)
 have:=hb.trans (mul_le_mul_of_nonneg_right h₂ (scale_pos i).le)
 omega
theorem recover(hx:wt x≤17)(hF:∀y,close i (F y))(hG:∀y,close (i+1) (F y))
  (hm:moment x F=packed x u):
  moment x (fun y=>digit i (F y)) =
   if wt x=u∧rank x=i then 1 else 0:=by
 have h₁:=rounded hx hF hm
 have h₂:=rounded hx hG hm
 have hs:moment x (fun y=>digit i (F y)) =
   moment x (fun y=>nearest i (F y))-radix*moment x (fun y=>nearest (i+1) (F y)):=by
  simp only[moment,Finset.mul_sum,←Finset.sum_sub_distrib,digit]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring
 rw[hs,h₁,h₂,target,target]
 split_ifs
 all_goals try omega
 all_goals try simp[scale, *]
 all_goals
  rw[show rank x-i=(rank x-(i+1))+1 by omega,pow_succ']
  ring
end Aster71.Contact.Harvest.Pack19
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem na7T[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:3≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+3≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hb:m≤ν.degree+z+j:=(ncZ4 hu hν hw hH he hm hj).1
 have liftRow (p r:ℕ) (hp:p≤n) (hr:r≤u) (hx:plusRules u z p r=true):
   m+r≤ν.degree+z+j:=
  nB5r hu hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) hx hr
 change m≤ν.degree+z+j∧m+3≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 by_cases hz:z<3
 · have h₁:=liftRow 3 (3-z) hn (by omega) (plus_rules hu (by omega))
   by_cases heq:n=5∧z=2
   · have h₂:=liftRow 5 2 (by omega) (by omega) (plus_rules hu (by omega))
     omega
   omega
 by_cases h₃:4≤n∧z=3
 · have h₄:=liftRow 4 1 (by omega) (by omega) (plus_rules hu (by omega))
   omega
 by_cases h₄:n=5∧z=4
 · have h₅:=liftRow 5 1 (by omega) (by omega) (plus_rules hu (by omega))
   omega
 omega
open Scalar7109.Discs in
theorem ncH3[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)(hmin:∀x∈H.support,ord x=u→3≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(na7T hu hν hw hH he hm hj le_rfl (by decide) hmin).1
 obtain⟨j,hj,h⟩:=attained hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(na7T hu hν hw hH he hm hj le_rfl (by decide) hmin).2.1
open Disc18
variable{ι:Type} [Fintype ι][CharP k 2130706433]{pin msg:ι→k}{μ:ι→ℕ}
theorem mean_plus_generic(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(d:ℕ)
  (hn:3≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  ∃t,n≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*3+2*d*t≤2*altitude d H+262144*t ∧
   2*(∑i,μ i)+262144*n+3*d*t≤3*altitude d H+2*262144*t:=by
 obtain⟨ν,hν,hw,h⟩:=max_index hne hH
 let P:=fiber H ν
 let r:=P.natDegree
 let q:=P.coeff r
 have hq:q≠0:=by
  rw[show q=P.coeff P.natDegree from rfl,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h
 have hlt:n≤ν.degree:=by
  have hp:H.coeff (ν+Finsupp.single 0 r)≠0:=by
   rw[←fiber_coeff]
   exact hq
  have hl:=hmin _ (MvPolynomial.mem_support_iff.mpr hp) (by
   rw[←pos_ord,head_pos,pos_ord,hw])
  rw[head_pos] at hl
  rw[pos_degree]
  omega
 have hheight:q.natDegree+d*r+d*ν.degree≤altitude d H:=
  (Nat.add_le_add_right (height_le.mp le_rfl _ hq) _).trans (fiber_height h d)
 let z:=fun i=>Polynomial.rootMultiplicity (pin i) q
 have hz: ∑i,z i≤q.natDegree:=
  roots_bound hi hq (fun i _=>Polynomial.pow_rootMultiplicity_dvd q _)
 have hj (i:ι):
   μ i≤ν.degree+z i+r∧μ i+3≤ν.degree+2*z i+r ∧
   2*μ i+n≤2*(ν.degree+r)+3*z i:=by
  have hq':(Polynomial.taylor (Polynomial.C (msg i)) P).coeff r=q:=by
   rw[show r=P.natDegree from rfl,←Polynomial.natDegree_taylor P (Polynomial.C (msg i)),
    Polynomial.coeff_natDegree,Polynomial.leadingCoeff_taylor]
   exact Polynomial.coeff_natDegree.symm
  have hr:=na7T hu hν hw hH (fiber_coeff H ν) (hm i) (j:=r) (by
   rw[hq'];exact hq) hn hn' hmin
  dsimp only[P] at hq'
  simp only[hq'] at hr
  exact hr
 have h₁:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).1)
 have h₂:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2.1)
 have h₃:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2.2)
 simp only[sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←Finset.mul_sum] at h₁ h₂ h₃
 refine⟨r+ν.degree,by omega,fiber_degree h,?_⟩
 simp only[mul_assoc,Nat.mul_add] at h₃ ⊢
 omega
theorem ndb4(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(d:ℕ)
  (hmin:∀x∈H.support,ord x=u→5≤size (pos x)):
  ∃t,5≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*3+2*d*t≤2*altitude d H+262144*t ∧
   2*(∑i,μ i)+262144*5+3*d*t≤3*altitude d H+2*262144*t:=by
 exact mean_plus_generic hu hH hne hi hc hm d (by decide) (by decide) hmin
end Aster71.Contact.Harvest
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
def heel(P:Biv k):=(P.natDegree:Polynomial k)*P.leadingCoeff
def tip(P:Biv k):= -P.coeff (P.natDegree-1)
def centered(P:Biv k)(q:Polynomial k):=
 (∑i∈range P.natDegree,(P.natDegree:Polynomial k)*P.coeff i*q^i*heel P^(P.natDegree-1-i)) +
  q^P.natDegree
include K in
theorem heel_ne(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433):
  φ (heel P)≠0:=by
 rw[heel,map_mul,map_natCast]
 refine mul_ne_zero ?_ ?_
 · exact fun he=>hu.not_ge (Nat.le_of_dvd hd ((CharP.cast_eq_zero_iff K 2130706433 _).mp he))
 · exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _) (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr hp))
include K in
theorem centered_eval(hn:φ (heel P)≠0)(q:Polynomial k):
  φ (centered P q)*φ P.leadingCoeff =
  eval (φ q/φ (heel P)) (P.map φ)*(φ (heel P))^P.natDegree:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 rw[centered,map_add,map_sum,eval_eq_sum_range,natDegree_map_eq_of_injective hi,
  sum_range_succ,add_mul,add_mul,sum_mul,sum_mul]
 congr 1
 · apply sum_congr rfl
   intro i hi'
   rw[coeff_map,map_mul,map_mul,map_mul,map_pow,map_pow,div_pow]
   have hz:P.natDegree=i+1+(P.natDegree-1-i):=by have:=mem_range.mp hi';omega
   conv_rhs=>rhs;rw[hz,pow_add,pow_succ]
   field_simp
   conv_rhs=>rw[heel,map_mul]
   ring
 · rw[coeff_map,coeff_natDegree,map_pow,div_pow]
   field_simp
include K in
theorem centered_shift(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (β:Polynomial k):
  centered P (tip P)=centered (taylor β P) (tip P-β*heel P):=by
 have hn:=heel_ne K hp hd hu
 have he:heel (taylor β P)=heel P:=by rw[heel,natDegree_taylor,leadingCoeff_taylor,heel]
 have hn':φ (heel (taylor β P))≠0:=he.symm ▸ hn
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hl:φ P.leadingCoeff≠0:=map_ne_zero_iff _ hi |>.mpr (leadingCoeff_ne_zero.mpr hp)
 apply hi
 apply mul_right_cancel₀ hl
 have h:=centered_eval K hn' (tip P-β*heel P)
 rw[leadingCoeff_taylor,natDegree_taylor,map_taylor,taylor_eval,he,map_sub,map_mul] at h
 rw[centered_eval K hn,h]
 rw[show(φ (tip P)-φ β*φ (heel P))/φ (heel P)+φ β=φ (tip P)/φ (heel P) by field_simp;ring]
include K in
theorem centered_ne(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433):centered P (tip P)≠0:=by
 have hn:=heel_ne K hp.ne_zero (by omega) hu
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp (by omega)).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hr:=roots_eq_zero_of_irreducible_of_natDegree_ne_one hm (by
  rw[natDegree_map_eq_of_injective hi];omega)
 intro hz
 have he:=centered_eval K hn (tip P)
 rw[hz,map_zero,zero_mul] at he
 have hh:=(mem_roots hm.ne_zero).mpr ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hn))
 rw[hr] at hh
 exact(Multiset.notMem_zero _ hh)
def centerLoad(α β:k)(P:Biv k):=
 if level α β 2 P=P.natDegree then level α β 1 P else 0
include K in
theorem center_dvd(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^centerLoad α β P∣centered P (tip P):=by
 unfold centerLoad
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have hz:=level_shape hp.ne_zero α β
  have ht:Polynomial.X-C α∣tip P-C β*heel P:=by
   have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=
    level_dvd h.ge le_rfl (by omega)
   rw[tr_eq (by omega),pow_one] at he
   rw[show tip P-C β*heel P= -tr P (C β) by unfold tip tr heel;ring]
   exact dvd_neg.mpr he
  rw[centered_shift K hp.ne_zero (by omega) hu,centered,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     level_dvd h.ge le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · exact(pow_dvd_pow _ (hz.1.trans_eq h)).trans (pow_dvd_pow_of_dvd ht _)
theorem center_degree(hd:2≤P.natDegree){e:ℕ}
  (he:height D P=D*P.natDegree+e):
  (centered P (tip P)).natDegree≤P.natDegree*(D+e):=by
 have hh:=height_le.mp he.le
 have hq:(tip P).natDegree≤D+e:=by
  rw[tip,natDegree_neg]
  by_cases hn:P.coeff (P.natDegree-1)=0
  · rw[hn,natDegree_zero];omega
  have ht:=hh _ hn
  rw[Nat.mul_sub,mul_one] at ht
  omega
 have hheel:(heel P).natDegree≤e:=by
  by_cases hn:P.leadingCoeff=0
  · rw[heel,hn,mul_zero,natDegree_zero];omega
  have hz:=hh P.natDegree (by rwa[coeff_natDegree])
  rw[coeff_natDegree] at hz
  rw[heel]
  apply natDegree_mul_le.trans
  rw[natDegree_natCast]
  omega
 rw[centered]
 refine natDegree_add_le .. |>.trans (max_le ?_ ?_)
 · apply natDegree_sum_le_of_forall_le
   intro i hi
   rw[mem_range] at hi
   by_cases hn:P.coeff i=0
   · simp[hn]
   have hv:=hh i hn
   have hv':((P.natDegree:Polynomial k)*P.coeff i).natDegree≤(P.coeff i).natDegree:=by
    apply natDegree_mul_le.trans
    rw[natDegree_natCast,zero_add]
   have hx:=Nat.add_le_add (Nat.mul_le_mul_left i hq)
    (Nat.mul_le_mul_left (P.natDegree-1-i) hheel)
   have h₁:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.coeff i) (q:=(tip P)^i)
   rw[natDegree_pow] at h₁
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have h₂:i*(D+e)+(P.natDegree-1-i)*e+e=D*i+P.natDegree*e:=by
    have h₃:=congrArg (fun j=>j*e) (show i+(P.natDegree-1-i)+1=P.natDegree by omega)
    rw[add_mul,add_mul,one_mul] at h₃
    rw[mul_add,mul_comm i D]
    omega
   rw[mul_add,mul_comm P.natDegree D]
   omega
 · rw[natDegree_pow]
   exact Nat.mul_le_mul_left _ hq
include K in
theorem center_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:2≤P.natDegree)(hu:P.natDegree<2130706433){e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,centerLoad (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=centered_ne K hp hd hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (center_dvd K hp hd hu (pin i) (msg i))
 exact hs.trans ((Scalar7109.Discs.total hi hn).trans (center_degree hd he))
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b p n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dues(pin msg:ι→k)(a b p:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P)
theorem dues_mul(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b p:ℕ):
  dues pin msg a b p (P*Q)≤dues pin msg a b p P+dues pin msg a b p Q:=by
 unfold dues
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (level_mul hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (level_mul hp hq (pin i) (msg i) 2)
 have h₃:=Nat.mul_le_mul_left p (mid_mul hp hq (pin i) (msg i))
 rw[mul_add] at h₁ h₂ h₃
 omega
theorem dues_scalar(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (hcost:a+2*b+3*p≤w)(D:ℕ)(msg:ι→k):
  dues pin msg a b p P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  have h₃:=mid_le ht (pin i)
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  rw[hc,he,mul_zero,add_zero] at h₃
  refine(Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)) (Nat.mul_le_mul_left p h₃)).trans ?_
  rw[←mul_assoc b,mul_comm b 2,←mul_assoc p,mul_comm p 3,←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ hcost
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((Scalar7109.Discs.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
def Rate(D d a b p w c u t v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  z*(a*x+b*y+p*q)≤u*density x y q+t*(if y=d then x else 0)+v
instance (D d a b p w c u t v z:ℕ):Decidable (Rate D d a b p w c u t v z):=by
 unfold Rate
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem center_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:Rate D P.natDegree a b p w c u t v z)(msg:ι→k):
  dues pin msg a b p P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 have ht:=load_bound K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,load (pin i) (msg i) P)≤D*d*(d-1)+(d+(d-1))*e:=by
  rw[he] at ht
  change _≤D*P.natDegree*(P.natDegree-1)+(P.natDegree+(P.natDegree-1))*e
  rw[mul_add] at ht
  have heq:(P.natDegree+(P.natDegree-1))*(D*P.natDegree)=
    D*(P.natDegree*P.natDegree)+D*P.natDegree*(P.natDegree-1):=by ring
  rw[heq] at ht
  omega
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P) ≤
   u*load (pin i) (msg i) P+t*centerLoad (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  have hq:=mid_shape hp.ne_zero (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2 _
   (mem_Icc.mpr ⟨hq.1,le_min hq.2.1 hq.2.2⟩)
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b p P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hh':=Nat.mul_le_mul_left t (center_bound K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure Profile(D n a b p w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b+3*p≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,Rate D d a b p w c u t v z
abbrev Line(pin msg:ι→k) (D a b p w c:ℕ) (P:Biv k):=
 Disc18.LineCap pin msg D 0 (a+b+2*p) w c P
include K in
theorem aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b p w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:Line pin msg D a b p w c P):
  dues pin msg a b p P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b p G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     refine le_trans (Nat.add_le_add_right ?_ _) (hl G (dvd_mul_right ..) hG h₁)
     unfold dues Disc18.dues
     apply sum_le_sum
     intro i _
     have hx:=Nat.mul_le_mul_left a (level_shape hG.ne_zero (pin i) (msg i)).1
     have hq:=Nat.mul_le_mul_left p (mid_shape hG.ne_zero (pin i) (msg i)).2.2
     rw[zero_mul,zero_add,add_mul,add_mul,mul_assoc 2 p,mul_left_comm 2 p]
     omega
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact center_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b p
  omega
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{ν:Shape}{H:Form k}{μ:ι→ℕ}
include K in
theorem total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b p w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:Line pin msg D a b p w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u)
  (hp:∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν)):
  (a+b+2*p)*(∑i,μ i)+(b*((u+2)/3)+p*t)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b+2*p)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b+2*p)*μ i+(b*((u+2)/3)+p*t) ≤
   (a+b+2*p)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  have h₃:=Nat.mul_le_mul_left p (hp i)
  rw[mul_add,mul_add] at h₃
  simp only[add_mul,mul_assoc,mul_left_comm p 2] at h₃ ⊢
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b p o f g n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dues(pin msg:ι→k)(a b p o f g:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P)
theorem dues_mul(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b p o f g:ℕ):
  dues pin msg a b p o f g (P*Q)≤dues pin msg a b p o f g P+dues pin msg a b p o f g Q:=by
 unfold dues
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (level_mul hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (level_mul hp hq (pin i) (msg i) 2)
 have h₃:=Nat.mul_le_mul_left p (mid_mul hp hq (pin i) (msg i))
 have h₄:=Nat.mul_le_mul_left o (level_mul hp hq (pin i) (msg i) 3)
 have h₅:=Nat.mul_le_mul_left f (narrow_mul hp hq (pin i) (msg i))
 have h₆:=Nat.mul_le_mul_left g (level_mul hp hq (pin i) (msg i) 4)
 rw[mul_add] at h₁ h₂ h₃ h₄ h₅ h₆
 omega
theorem dues_scalar(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (hcost:a+2*b+3*p+3*o+4*f+4*g≤w)(D:ℕ)(msg:ι→k):
  dues pin msg a b p o f g P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  have h₃:=mid_le ht (pin i)
  have h₄:=level_le ht (pin i) 3
  have h₅:=narrow_le ht (pin i)
  have h₆:=level_le ht (pin i) 4
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  rw[hc,he,mul_zero,add_zero] at h₃
  rw[hc,he,add_zero] at h₄ h₆
  rw[hc,he,mul_zero,add_zero] at h₅
  have h₇:=Nat.mul_le_mul_left a h₁
  have h₈:=Nat.mul_le_mul_left b h₂
  have h₉:=Nat.mul_le_mul_left p h₃
  have h₁₀:=Nat.mul_le_mul_left o h₄
  have h₁₁:=Nat.mul_le_mul_left f h₅
  have h₁₂:=Nat.mul_le_mul_left g h₆
  have h₁₃:=Nat.mul_le_mul_right (P.leadingCoeff.rootMultiplicity (pin i)) hcost
  simp only[add_mul,mul_assoc,mul_left_comm b 2,mul_left_comm p 3,mul_left_comm o 3,
   mul_left_comm f 4,mul_left_comm g 4] at h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((Scalar7109.Discs.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
def Pitch(D d a b p o f g w c u t v z:ℕ):Prop:=
 0<z∧u*(2*d-2)+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  ∀r∈Icc y (min d (3*y-q)), ∀s∈Icc (x+q) (min (4*x) (2*q-y)),
  ∀l∈Icc r (min d (2*r-y)),
  z*(a*x+b*y+p*q+o*r+f*s+g*l)≤u*density x y q r s l+t*(if l=d then x else 0)+v
instance (D d a b p o f g w c u t v z:ℕ):Decidable (Pitch D d a b p o f g w c u t v z):=by
 unfold Pitch
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
def centerLoad(α β:k)(P:Biv k):=
 if level α β 4 P=P.natDegree then level α β 1 P else 0
include K in
theorem center_dvd(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^centerLoad α β P∣centered P (tip P):=by
 unfold centerLoad
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have hz:=level_shape hp.ne_zero α β
  have ht:Polynomial.X-C α∣tip P-C β*heel P:=by
   have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=
    by
     by_cases hq:(taylor (C β) P).coeff (P.natDegree-1)=0
     · rw[hq];exact dvd_zero _
     have hz:=level_le hq α 4
     exact(le_rootMultiplicity_iff hq).mp (by omega)
   rw[tr_eq (by omega),pow_one] at he
   rw[show tip P-C β*heel P= -tr P (C β) by unfold tip tr heel;ring]
   exact dvd_neg.mpr he
  rw[centered_shift K hp.ne_zero (by omega) hu,centered,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     level_dvd (Nat.zero_le _) le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · exact(pow_dvd_pow _ (hz.1.trans (level_cap hp (by omega) α β))).trans (pow_dvd_pow_of_dvd ht _)
include K in
theorem center_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:2≤P.natDegree)(hu:P.natDegree<2130706433){e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,centerLoad (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=centered_ne K hp hd hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (center_dvd K hp hd hu (pin i) (msg i))
 exact hs.trans ((Scalar7109.Discs.total hi hn).trans (center_degree hd he))
include K in
theorem disc_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:Pitch D P.natDegree a b p o f g w c u t v z)(msg:ι→k):
  dues pin msg a b p o f g P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,load (pin i) (msg i) P)≤D*d*(d-1)+(2*d-2)*e:=
  six_bound K hi hp hd hu he msg
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P) ≤
   u*load (pin i) (msg i) P+t*centerLoad (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  have hq:=mid_shape hp.ne_zero (pin i) (msg i)
  have h₄:=shape hp.ne_zero (pin i) (msg i)
  have h₅:=full_cap hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2 _
   (mem_Icc.mpr ⟨hq.1,le_min hq.2.1 hq.2.2⟩)
   _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega))
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b p o f g P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (2*d-2)] at hv
  have hh':=Nat.mul_le_mul_left t (center_bound K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure Net(D n a b p o f g w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b+3*p+3*o+4*f+4*g≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,Pitch D d a b p o f g w c u t v z
abbrev Line(pin msg:ι→k) (D a b p o f g w c:ℕ) (P:Biv k):=
 Disc18.LineCap pin msg D 0 (a+b+2*p+o+3*f+g) w c P
include K in
theorem disc_aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Net D n a b p o f g w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:Line pin msg D a b p o f g w c P):
  dues pin msg a b p o f g P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b p o f g G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     refine le_trans (Nat.add_le_add_right ?_ _) (hl G (dvd_mul_right ..) hG h₁)
     unfold dues Disc18.dues
     apply sum_le_sum
     intro i _
     have hx:=Nat.mul_le_mul_left a (level_shape hG.ne_zero (pin i) (msg i)).1
     have hq:=Nat.mul_le_mul_left p (mid_shape hG.ne_zero (pin i) (msg i)).2.2
     have hty:=shape hG.ne_zero (pin i) (msg i)
     have hy:=full_cap hG (by omega) (pin i) (msg i)
     have ho:=Nat.mul_le_mul_left o
      (show level (pin i) (msg i) 3 G≤level (pin i) (msg i) 2 G by omega)
     have hf:=Nat.mul_le_mul_left f
      (show narrow (pin i) (msg i) G≤3*level (pin i) (msg i) 2 G by
       have:=mid_shape hG.ne_zero (pin i) (msg i);omega)
     have hg:=Nat.mul_le_mul_left g
      (show level (pin i) (msg i) 4 G≤level (pin i) (msg i) 2 G by omega)
     simp only[zero_mul,zero_add,add_mul,mul_assoc,mul_left_comm p 2,mul_left_comm f 3] at hq hf ⊢
     omega
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact disc_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b p o f g
  omega
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{o₀ f₀ g₀:ℕ}{ν:Shape}{H:Form k}{μ:ι→ℕ}
include K in
theorem disc_total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Net D n a b p o f g w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:Line pin msg D a b p o f g w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u)
  (hp:∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν))
  (ho:∀i,μ i+o₀≤ν.degree+level (pin i) (msg i) 3 (fiber H ν))
  (hf':∀i,3*μ i+f₀≤3*ν.degree+narrow (pin i) (msg i) (fiber H ν))
  (hg:∀i,μ i+g₀≤ν.degree+level (pin i) (msg i) 4 (fiber H ν)):
  (a+b+2*p+o+3*f+g)*(∑i,μ i)+(b*((u+2)/3)+p*t+o*o₀+f*f₀+g*g₀)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b+2*p+o+3*f+g)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b+2*p+o+3*f+g)*μ i+(b*((u+2)/3)+p*t+o*o₀+f*f₀+g*g₀) ≤
   (a+b+2*p+o+3*f+g)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  have h₃:=Nat.mul_le_mul_left p (hp i)
  rw[mul_add,mul_add] at h₃
  have h₄:=Nat.mul_le_mul_left o (ho i)
  have h₅:=Nat.mul_le_mul_left f (hf' i)
  have h₆:=Nat.mul_le_mul_left g (hg i)
  simp only[mul_add] at h₄ h₅ h₆
  simp only[add_mul,mul_assoc,mul_left_comm p 2,mul_left_comm f 3] at h₃ h₅ ⊢
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=disc_aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
end Aster71.Disc18.Hexa18
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest.Pack19
open Finset
variable{i u k n:ℕ}{x v:Tri}{p:ℕ→ℤ}
def sumZ(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>sumZ f n+f n
theorem sumZ_eq(f:ℕ→ℤ)(n:ℕ):sumZ f n= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[sumZ]
 | succ n ih=>rw[sumZ,ih,sum_range_succ]
def fastMoment(x:Tri)(f:Tri→ℤ):ℤ:=
 sumZ (fun i=>sumZ (fun j=>sumZ (fun r=>
  signBin x.1 i*signBin x.2.1 j*signBin x.2.2 r*f (expo x i j r))
  (x.2.2+1)) (x.2.1+1)) (x.1+1)
theorem fastMoment_eq(x:Tri)(f:Tri→ℤ):fastMoment x f=moment x f:=by
 simp only[fastMoment,sumZ_eq,moment]
def sweep(u:ℕ)(g:Tri→Bool):Bool:=
 Tests.check (fun r=>Tests.check (fun q=>Tests.check (fun a=>g (a,q,r))
  (u-3*r-2*q+1)) ((u-3*r)/2+1)) (u/3+1)
theorem sweep_ok{g:Tri→Bool}(h:sweep u g)(hx:wt x≤u):g x:=by
 obtain⟨a,q,r⟩:=x
 change a+2*q+3*r≤u at hx
 unfold sweep at h
 have hr:=Tests.checked h (i:=r) (by omega)
 have hq:=Tests.checked hr (i:=q) (by omega)
 exact Tests.checked hq (i:=a) (by omega)
def read(m:ℕ)(p:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then p (x.1+32*x.2.1+512*x.2.2) else 0
def check(u k:ℕ)(p:ℕ→ℤ):Bool:=
 let m:=stop u k
 decide (u≤17) &&
  sweep m (fun y=>Tests.check (fun i=>decide (close i (read m p y))) 34) &&
  sweep u (fun x=>if u≤wt x+k then
   decide (fastMoment x (read m p)=packed x u) else true)
def Has(u k:ℕ):Prop:=
 ∀v:Tri,wt v=u→ ∃f:Tri→ℤ,(∀y,stop u k<wt y→f y=0) ∧
  (∀x,wt x≤u→u≤wt x+k→moment x f=if x=v then 1 else 0)
theorem decoded(h:check u k p):Has u k:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hu,hd⟩,hm⟩:=h
 intro v hv
 let i:=rank v
 let F:=read (stop u k) p
 have hi:i≤32:=rank_max v (hv.trans_le hu)
 have hz (y:Tri) (hy:stop u k<wt y):F y=0:=if_neg (not_le.mpr hy)
 have hclose (j:ℕ) (hj:j<34) (y:Tri):close j (F y):=by
  by_cases hy:wt y≤ stop u k
  · exact of_decide_eq_true (Tests.checked (sweep_ok hd hy) hj)
  rw[hz y (lt_of_not_ge hy)]
  have hs:nearest j 0=0:=by
   unfold nearest
   rw[mul_zero,zero_add]
   have:=scale_pos j
   exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simpa[close,hs] using (scale_pos j).le
 refine⟨fun y=>digit i (F y),?_,?_⟩
 · intro y hy
   change digit i (F y)=0
   rw[hz y hy]
   have ht (j:ℕ):nearest j 0=0:=by
    unfold nearest
    rw[mul_zero,zero_add]
    have:=scale_pos j
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
   simp[digit,ht]
 intro x hx hk
 have he:=sweep_ok hm hx
 rw[if_pos hk,decide_eq_true_eq,fastMoment_eq] at he
 have hc:(wt x=u∧rank x=i)↔x=v:=by
  refine⟨fun hs=> ?_,fun h=>by subst x;exact⟨hv,rfl⟩⟩
  exact rank_unique x v (hx.trans hu) (hs.1.trans hv.symm) hs.2
 rw[recover (hx.trans hu) (hclose i (by omega)) (hclose (i+1) (by omega)) he]
 simp only[hc]
def top(v:Tri)(x:Tri):ℤ:=if x=v then (-1)^size v else 0
theorem topMoment(hx:wt x≤wt v):
  moment x (top v)=if x=v then 1 else 0:=by
 have vanish (a b c:ℕ) (ha:a≤x.1) (hb:b≤x.2.1) (hc:c≤x.2.2)
   (hs:a≠x.1∨b≠x.2.1∨c≠x.2.2):
   top v (expo x a b c)=0:=by
  apply if_neg
  intro he
  subst v
  unfold expo wt at *
  simp only at hx
  omega
 unfold moment
 rw[sum_eq_single_of_mem x.1 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem x.2.1 (mem_range.mpr (by omega))]
   · rw[sum_eq_single_of_mem x.2.2 (mem_range.mpr (by omega))]
     · have hh:expo x x.1 x.2.1 x.2.2=x:=by simp[expo]
       rw[hh,top]
       split
       next he=>
        subst v
        simp only[signBin,Nat.choose_self,Int.cast_one,Nat.cast_one,mul_one,←pow_add,←pow_add,size]
        rw[←two_mul,pow_mul]
        norm_num
       · rw[mul_zero]
     intro c hc h
     rw[vanish _ _ _ le_rfl le_rfl (Nat.le_of_lt_succ (mem_range.mp hc)) (.inr (.inr h)),mul_zero]
   intro b hb h
   apply sum_eq_zero
   intro c hc
   rw[vanish _ _ _ le_rfl (Nat.le_of_lt_succ (mem_range.mp hb))
     (Nat.le_of_lt_succ (mem_range.mp hc)) (.inr (.inl h)),mul_zero]
 intro a ha h
 apply sum_eq_zero
 intro b hb
 apply sum_eq_zero
 intro c hc
 rw[vanish _ _ _ (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hb))
   (Nat.le_of_lt_succ (mem_range.mp hc)) (.inl h),mul_zero]
theorem tail(h:(u+2)/3≤k):Has u k:=by
 intro v hv
 refine⟨top v,?_,fun _ hx _=>topMoment (hx.trans_eq hv.symm)⟩
 intro y hy
 apply if_neg
 unfold stop at hy
 intro e
 subst y
 omega
end Aster71.Contact.Harvest.Pack19
end
section
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High19
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Aster71.Biv
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
theorem quotient_sum{δ:ι→ℕ}(h₁:∀i,finrank k ((physical k a w w d n).map
  (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ i)
  (h₂:(∑i,δ i)+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
  (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
 exact sum_le_sum fun i _=>h₁ i
structure AffineBar where
 c:ℕ
 h:ℕ
 f:ℕ
 g:ℕ
def AffineBar.Pays(z:AffineBar)(L S:ℕ):=
 z.c*S+z.h≤z.f*L+z.g
theorem between{a b c d i j L:ℕ}(hi:i≤L)(hj:L≤j)
  (hx:a+b*i<c+d*i)(hy:a+b*j<c+d*j):a+b*L<c+d*L:=by
 rcases eq_or_lt_of_le hi with rfl | hi
 · exact hx
 rcases eq_or_lt_of_le hj with rfl | hj
 · exact hy
 by_contra! he
 have h₁:=Nat.mul_lt_mul_of_pos_left hx (Nat.sub_pos_of_lt hj)
 have h₂:=Nat.mul_lt_mul_of_pos_left hy (Nat.sub_pos_of_lt hi)
 have h₃:=Nat.mul_le_mul_left (j-i) he
 rw[show j-i=j-L+(L-i) by omega] at h₃
 have e₁:j-L+L=j:=Nat.sub_add_cancel hj.le
 have e₂:L-i+i=L:=Nat.sub_add_cancel hi.le
 have e₃:(j-L)*i+(L-i)*j=(j-L+(L-i))*L:=by
  have h₄:=congrArg (fun x=>(j-L)*x) e₂
  have h₅:=congrArg (fun x=>(L-i)*x) e₁
  nlinarith only[h₄,h₅]
 have h₄:=congrArg (fun x=>b*x) e₃
 have h₅:=congrArg (fun x=>d*x) e₃
 nlinarith only[h₁,h₂,h₃,h₄,h₅]
structure MeanRow where
 a:ℕ
 w:ℕ
 m:ℕ
 slope:ℕ
 base:ℕ
def MeanRow.endpoint(b u:ℕ)(z:AffineBar)(x:MeanRow)(L:ℕ):=
 let n:=x.m*178286
 let baseBox:=massFast (x.a-b) (x.w-u)
 decide (z.c*(262144*x.base+132178*degFast x.a x.w+n*baseBox)+x.slope*z.g +
   x.slope*z.f*L <
  z.c*(n*massFast x.a x.w+132178*degFast (x.a-b) (x.w-u)) +
   x.slope*z.h+z.c*baseBox*L)
def MeanRow.check(b u n i j:ℕ)(z:AffineBar)(x:MeanRow):Bool:=
 decide (0<z.c∧b≤x.a∧u≤x.w∧x.w≤x.a∧x.w-u≤x.a-b ∧
  132178*x.a≤x.m*178286∧132178*(x.a-b)+j≤x.m*178286 ∧
  Price b u n x.a x.w x.m) &&
 Biv.hot (x.a-b) (x.w-u) x.m &&
 Tests.check (fun v=>decide (costFast x.a x.w x.m ≤
  x.base+x.slope*v+costFast (x.a-b) (x.w-u) (x.m-v))) (b+u+1) &&
 x.endpoint b u z i && x.endpoint b u z j
variable{z:AffineBar}{x:MeanRow}
theorem MeanRow.surplus{S:ℕ}
  (ht:x.check b u n i j z=true)
  (hi:i≤L)(hj:L≤j)(hz:z.Pays L S):
  262144*x.base+x.slope*S+columns (x.a-b) (x.w-u) (x.w-u) 132178 (x.m*178286-L) <
   columns x.a x.w x.w 132178 (x.m*178286):=by
 simp only[check,endpoint,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨⟨hc,_,_,hw,hw',ha,ha',_⟩,_⟩,_⟩,hr⟩,hr'⟩:=ht
 have hmid:=between hi hj hr hr'
 have h₀:=linear_exact ha x.w
 have h₁:=linear_exact (a:=x.a-b) (n:=x.m*178286-L) (d:=132178)
  (by omega) (x.w-u)
 rw[mass_fast hw,deg_fast hw] at h₀
 rw[mass_fast hw',deg_fast hw'] at h₁
 have h₂:=congrArg (fun y=>z.c*(y+L*massFast (x.a-b) (x.w-u))) h₁
 rw[←Nat.add_mul,Nat.sub_add_cancel (by omega:L≤x.m*178286)] at h₂
 have h₃:=congrArg (fun y=>z.c*y) h₀
 have h₄:=Nat.mul_le_mul_left x.slope hz
 apply(Nat.mul_lt_mul_left hc).mp
 nlinarith only[h₂,h₃,h₄,hmid]
theorem MeanRow.pick{μ:ι→ℕ}
  (ht:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132178 H)(hj:altitude 132178 H≤j)
  (hz:z.Pays (altitude 132178 H) (∑i,μ i))
  (hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H):
  ∃F∈physical k x.a x.w x.w 132178 (limitAt 132178 (altitude 132178 H) x.m 0),
   ¬H∣F∧congruent pin msg (fun i=>x.m-0*μ i) H F:=by
 apply quotient_sum (δ:=fun i=>x.base+x.slope*μ i) (r₀:=fun i=>x.m-0*μ i)
 · simp only[check,Bool.and_eq_true,decide_eq_true_eq] at ht
   obtain⟨⟨⟨⟨⟨_,hb,hu',hw,hw',_,_,_⟩,hhot⟩,hfee⟩,_⟩,_⟩:=ht
   obtain⟨t,hmt,ht⟩:=Biv.hot_sound hw' hhot
   intro y
   have hf:=of_decide_eq_true (Tests.checked hfee (Nat.lt_succ_of_le (hu y)))
   have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    hb hu' (hm y) ht (show x.m-0*μ y-μ y≤t by omega)
    (physical k x.a x.w x.w 132178 (limitAt 132178 (altitude 132178 H) x.m 0)) phys_le
   simp only[zero_mul,Nat.sub_zero] at hh ⊢
   rw[cost_fast hw,cost_fast hw'] at hh
   exact Nat.le_of_add_le_add_right (hh.trans hf)
 · simp only[limitAt,zero_mul,Nat.sub_zero,Finset.sum_add_distrib,Finset.sum_const,card_univ,hc,
    smul_eq_mul,←Finset.mul_sum]
   exact x.surplus ht hi hj hz
theorem quote_weight{μ:I→ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))(fit:Fits fam 132178)
  (ht:altitude 132178 H≤(H.totalDegree+Raw.index H)*178286)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hx:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132178 H)(hj:altitude 132178 H≤j)
  (hz:z.Pays (altitude 132178 H) (∑i,μ i)):(T.card:ℚ)<n:=by
 obtain⟨F,hF,hn,he⟩:=x.pick hx hi hj hz IRSProfile.card_index hμ
  (fun y=>contact_bound hA (hμ y).divides)
 have hp:Price H.totalDegree (Raw.index H) n x.a x.w x.m:=by
  simp only[MeanRow.check,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.1.1.1.1.2.2.2.2.2.2.2
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨v,hv⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hv).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.mem_frame.mpr ⟨(flat.mem_frame.mp hframe).1.pd 3,(flat.mem_frame.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (x.a+(H.totalDegree-1)) (x.w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.frame_mul (mapped_frame hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((local_dvd hA.prime hA.degree_pos).mp h₁)
  exact partial_out h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>read_zero.mpr ?_
  obtain⟨J,hc,hJ⟩:=chosen ρ fam hl
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (read_zero.mp (h.vanishes z hz)) (mt read_zero.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.mid_intersection g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤x.m*178286:=
  (altitude_mono (by decide:132080≤132178) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178286:=
  (altitude_mono (by decide:132080≤132178) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(x.m+(H.totalDegree+Raw.index H))*178286:=by
  rw[show G=F*pderiv 3 H from rfl,altitude_mul hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((partial_height 3 hpd 132080).trans hHlt))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨altitude_iff.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=flat_mem.mp hG
  rw[base_degree,base_index] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(solid_intersection h g hH hG hdegree hs hnot hv).trans_lt hp.sound
end Aster71.Contact.High19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxTiny19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{b j q:ℕ}
theorem fits_data(ρ:K →+* k)(h:Fits fam 132178):
  AffineData (grid ρ) (word ρ fam) 132178 178286:=by
 have occ (z:K) (hz:z∈fam.labels):
   178286≤(∑i,if ((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i then 1 else 0:ℕ):=by
  obtain⟨s,hs,hh⟩:=chosen ρ fam hz
  rw[←hs]
  calc
   _= ∑i∈s,(1:ℕ):=by simp
   _≤ ∑i∈s,if ((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i then 1 else 0:=by
    exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
   _≤_:=sum_le_sum_of_subset (subset_univ _)
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 exact AffineData.of_two (fun he=>hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective he)))
  ((Polynomial.natDegree_map_le ..).trans (h x hx)) ((Polynomial.natDegree_map_le ..).trans (h y hy))
  (occ x hx) (occ y hy)
theorem profile6:Profile 132178 6 16 14 44 6481080:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,92,3,by decide+kernel⟩
 · exact⟨16,174,3,by decide+kernel⟩
 · exact⟨44,420,7,by decide+kernel⟩
 · exact⟨44,634,9,by decide+kernel⟩
 · exact⟨44,924,11,by decide+kernel⟩
def affine6(b:ℕ):AffineBar:=
 ⟨30,14*2*262144+44*(132178*b),44,30*2*262144+6481080*(b-2)⟩
open Koala73.Pivot7101
variable{ν:Shape}{μ:I→ℕ}
include E in
theorem punch{u:ℕ}(hdata:AffineData (grid ρ) (word ρ fam) 132178 178286)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hp:ν.degree=2∧u=6∨3≤ν.degree∧ν.degree≤4∧u=7)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν u):
  (affine6 H.totalDegree).Pays (altitude 132178 H) (∑i,μ i):=by
 have h₁:=total_rate E (grid_inj ρ) IRSProfile.card_index profile6 hf (by omega)
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _) (by decide) hv
 change (16+14)*(∑i,μ i)+14*((u+2)/3)*262144+44*(132178*H.totalDegree)
  ≤ 44*altitude 132178 H+(16+14)*ν.degree*262144+6481080*(H.totalDegree-ν.degree) at h₁
 have h₂:=fiber_degree hf
 simp only[affine6,AffineBar.Pays]
 omega
theorem punch5{L t S:ℕ}(hd:b≤8)(ht:t≤b)(hl:L≤(b+6)*178286)
  (hs:2*S+262144*5+3*132178*t≤3*L+2*262144*t):
  (affine6 b).Pays L S:=by
 simp only[affine6,AffineBar.Pays]
 omega
def LocalBundle(ρ:K →+* k)(fam:Family)(μ:I→ℕ)(H:Form k):=
 (∃ν:Shape,fiber H ν≠0∧3≤ν.degree∧ν.degree≤4 ∧
  LocalLaw (grid ρ) (word ρ fam) μ H ν 7) ∨
 (∃t:ℕ,t≤H.totalDegree ∧
  2*(∑i,μ i)+262144*5+3*132178*t≤3*altitude 132178 H+2*262144*t)
def AboveTwo:Prop:=
 ∀{k:Type} [Field k] [CharP k 2130706433] {ρ:K →+* k} {fam:Family}
  {μ:I→ℕ}{H:Form k},H≠0→Raw.index H=6 →
  (∀x∈H.support,ord x=6→3≤Harvest.size (Harvest.pos x)) →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  LocalBundle ρ fam μ H
include E in
theorem payment(ha:AboveTwo)(hdata:AffineData (grid ρ) (word ρ fam) 132178 178286)
  (hH:H≠0)(hu:Raw.index H=6)(hd:H.totalDegree≤8)
  (hl:altitude 132178 H≤(H.totalDegree+6)*178286)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132178 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=6→3≤Harvest.size (Harvest.pos x)
 · rcases ha hH hu hmin hm with ⟨ν,hf,h₁,h₂,hv⟩ | ⟨t,ht,hs⟩
   · exact punch (E:=E) hdata hf hd (Or.inr ⟨h₁,h₂,rfl⟩) hv
   · exact punch5 hd ht hl hs
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hν:ν.degree=2:=by simp[ν,deg_eq];omega
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 exact punch (E:=E) hdata hf hd (Or.inl ⟨hν,rfl⟩)
  (localLaw_of_precision (Or.inl rfl) (Finsupp.erase_same ..) hw' hu hf hm)
open Harvest
theorem aboveTwo:AboveTwo:=by
 intro k _ _ ρ fam μ H hH hu hmin hm
 have hu':6=6∨6=7:=Or.inl rfl
 by_cases hh:∀x∈H.support,ord x=6→5≤size (pos x)
 · obtain⟨t,_,ht,_,_,h₅⟩:=ndb4 hu' hu hH (grid_inj ρ)
    IRSProfile.card_index hm 132178 hh
   exact Or.inr ⟨t,ht,h₅⟩
 push Not at hh
 obtain⟨x,hx,hw,hz⟩:=hh
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 have hν:ν.degree=size (pos x):=by simp[ν,Harvest.pos_degree,size,pos]
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 refine Or.inl ⟨ν,hf,(hmin x hx hw).trans hν.ge,hν.le.trans (by omega),?_⟩
 intro i
 exact ncH3 hu' (Finsupp.erase_same ..) hw' hu (fiber_coeff H ν) hf (hm i) hmin
include E in
theorem payment7(hdata:AffineData (grid ρ) (word ρ fam) 132178 178286)
  (hH:H≠0)(hu:Raw.index H=7)(hd:H.totalDegree≤8)
  (hl:altitude 132178 H≤(H.totalDegree+7)*178286)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132178 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=7→5≤Harvest.size (Harvest.pos x)
 · obtain⟨t,_,ht,_,_,hs⟩:=Harvest.ndb4 (Or.inr rfl) hu hH
    (grid_inj ρ) IRSProfile.card_index hm 132178 hmin
   change 2*(∑i,μ i)+262144*5+3*132178*t≤3*altitude 132178 H+2*262144*t at hs
   simp only[affine6,AffineBar.Pays]
   omega
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hn:3≤ν.degree∧ν.degree≤4:=by simp[ν,deg_eq];omega
 have hw':ord ν=7:=by simpa[ν,ord_eq] using hw
 exact punch (E:=E) hdata hf hd (Or.inr ⟨hn.1,hn.2,rfl⟩)
  (localLaw_of_precision (Or.inr rfl) (Finsupp.erase_same ..) hw' hu hf hm)
theorem profile5:Triad18.Profile 132178 5 9 7 7 44 6500000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,0,92,3,by decide+kernel⟩
 · exact⟨7,0,53,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
variable{n:ℕ}
include E in
theorem punch_five(hdata:AffineData (grid ρ) (word ρ fam) 132178 178286)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hn:2≤ν.degree)(hn':ν.degree≤5)
  (hν:ν 0=0)(hw:ord ν=5)(hu:Raw.index H=5)
  (hmin:∀x∈H.support,ord x=5→min ν.degree 4≤Harvest.size (Harvest.pos x))
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132178 H) (∑i,μ i):=by
 have hv (i:I):=Harvest.five_local hν hw hu (fiber_coeff H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..) hmin
 by_cases h₂:ν.degree=2
 · refine punch (E:=E) hdata hf hd (u:=6) (Or.inl ⟨h₂,rfl⟩) ?_
   intro i
   have hl:=(hv i).2.1
   rw[h₂] at hl
   refine⟨(hv i).1,?_⟩
   rw[h₂]
   exact hl
 let t:=min ν.degree 4
 let v:=3*Harvest.dcut t
 have he:(v+2)/3=Harvest.dcut t:=by unfold v;omega
 have hr:LocalLaw (grid ρ) (word ρ fam) μ H ν v:=by
  intro i
  refine⟨(hv i).1,?_⟩
  rw[he]
  exact(hv i).2.1
 have h₁:=Triad18.total_rate E (grid_inj ρ) IRSProfile.card_index profile5 hf (by omega)
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _)
  (by decide) hr (fun i=>(hv i).2.2)
 rw[he] at h₁
 change 30*(∑i,μ i)+(7*Harvest.dcut t+7*t)*262144+44*(132178*H.totalDegree)
  ≤ 44*altitude 132178 H+30*ν.degree*262144+6500000*(H.totalDegree-ν.degree) at h₁
 have hl:=fiber_degree hf
 have hc:(t=3∧ν.degree=3∧Harvest.dcut t=2) ∨
   (t=4∧Harvest.dcut t=3):=by unfold Harvest.dcut t;split<;>omega
 simp only[affine6,AffineBar.Pays]
 omega
include E in
theorem payment5(hdata:AffineData (grid ρ) (word ρ fam) 132178 178286)
  (hH:H≠0)(hu:Raw.index H=5)(hd:H.totalDegree≤8)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132178 H) (∑i,μ i):=by
 let s:=H.support.filter (fun x=>ord x=5)
 have hs:s.Nonempty:=by
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hH) ord
  exact⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨x,hx,hmin⟩:=s.exists_min_image (fun x=>Harvest.size (Harvest.pos x)) hs
 obtain⟨hx',hw⟩:=mem_filter.mp hx
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx'
 have hw':ord ν=5:=by simpa[ν,ord_eq] using hw
 have hn:ν.degree=Harvest.size (Harvest.pos x):=by
  simp[ν,deg_eq,Harvest.size,Harvest.pos]
 have hh:2≤ν.degree∧ν.degree≤5:=by
  rw[ord_eq] at hw
  rw[hn]
  simp only[Harvest.size,Harvest.pos]
  omega
 refine punch_five (E:=E) hdata hf hd hh.1 hh.2 (Finsupp.erase_same ..) hw' hu ?_ hm
 intro y hy hg
 exact(min_le_left ..).trans (hn.le.trans (hmin _ (mem_filter.mpr ⟨hy,hg⟩)))
end Aster71.Contact.BoxTiny19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open scoped Classical Pointwise
def nae1(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:Form k}{T:Finset K},
  Atom F H →
  Full fam (fieldJet E ρ fam) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
   H.totalDegree (Raw.index H) T →
  MidConcrete k fam (fieldJet E ρ fam) →
  PolyBox k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H) →
  Fits fam 132178→H.totalDegree=b→Raw.index H=u→T.card≤1000000000000*q
variable{b u q j:ℕ}
theorem nae1.mono(hb:nae1 b u q)(h:q≤j):nae1 b u j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit he hu
 exact(hb ha hf g hp fit he hu).trans (Nat.mul_le_mul_left _ h)
namespace BoxTiny19
theorem simple(hu:u=5∨u=6∨u=7)(hb:b≤8)
  (hp:Quote (118023^2) b u 335 145 (1000000000000*q+1))
  (x:MeanRow)
  (hx:x.check b u (1000000000000*q+1) (132178*b) ((b+u)*178286) (affine6 b)=true):
  nae1 b u q:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf g hH fit h₁ h₂
 subst b u
 by_contra! he
 apply(not_lt_of_ge (Nat.cast_le.mpr he:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude 132178 H
 · exact(High19.tall_cost ha hf g fit ht).trans_lt hp.basic
 have hl:=(lt_of_not_ge ht).le
 choose μ hm using fun i=>precision_exists ha (grid ρ i) (word ρ fam i)
 refine quote_weight ha hf g hH fit hl hm hx (altitude_degree _ ha.prime.ne_zero) hl ?_
 have hd:=fits_data ρ fit
 rcases hu with hz|hz|hz
 · exact payment5 (E:=E) hd ha.prime.ne_zero hz hb hm
 · rw[hz] at hl
   exact payment (E:=E) aboveTwo hd ha.prime.ne_zero hz hb hl hm
 rw[hz] at hl
 exact payment7 (E:=E) hd ha.prime.ne_zero hz hb hl hm
end BoxTiny19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
namespace Aster71.Contact.BoxTiny19
theorem ngl5:nae1 6 5 239:=
 simple Dp Dp Kq ⟨300,132,229,10046325,100393447⟩ Kq
theorem ngl9:nae1 7 5 281:=
 simple Dp Dp Kq ⟨500,220,378,78209244,744050685⟩ Kq
theorem ngk5:nae1 2 6 407:=
 simple Dp Dp Kq ⟨140,58,111,383413,5903515⟩ Kq
theorem ngk6:nae1 3 6 424:=
 simple Dp Dp Kq ⟨180,72,141,963639,14727984⟩ Kq
theorem ngk9:nae1 4 6 440:=
 simple Dp Dp Kq ⟨180,86,141,1542808,19115806⟩ Kq
theorem ngl2:nae1 5 6 457:=
 simple Dp Dp Kq ⟨260,114,201,5455084,70157082⟩ Kq
theorem ngl6:nae1 6 6 473:=
 simple Dp Dp Kq ⟨340,149,260,16106756,197184272⟩ Kq
theorem ngm0:nae1 7 6 502:=
 simple Dp Dp Kq ⟨580,243,438,122576308,1498739914⟩ Kq
theorem ngm5:nae1 8 6 2018:=
 simple Dp Dp Kq ⟨2140,898,1595,23440960295,262562887618⟩ Kq
theorem ngk7:nae1 3 7 803:=
 simple Dp Dp Kq ⟨180,86,142,1511537,22362866⟩ Kq
theorem ngl0:nae1 4 7 830:=
 simple Dp Dp Kq ⟨260,104,201,4201892,70439250⟩ Kq
theorem ngl3:nae1 5 7 858:=
 simple Dp Dp Kq ⟨300,126,231,8466092,133366334⟩ Kq
theorem ngl7:nae1 6 7 885:=
 simple Dp Dp Kq ⟨380,174,291,28082110,379100746⟩ Kq
theorem ngm1:nae1 7 7 912:=
 simple Dp Dp Kq ⟨580,255,439,138618498,1869542399⟩ Kq
theorem ngm6:nae1 8 7 2381:=
 simple Dp Dp Kq ⟨1540,646,1151,6227188003,82927366463⟩ Kq
end Aster71.Contact.BoxTiny19
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k][CharP k 2130706433]{ι:Type} [Fintype ι]{pin msg:ι→k}
 {H:Form k}{ν:Shape}{u t:ℕ}{μ:ι→ℕ}
theorem local_mid(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hf:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(ht:3≤t)(ht':t≤5)
  (hmin:∀x∈H.support,ord x=u→t≤Harvest.size (Harvest.pos x)):
  ∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν):=by
 intro i
 obtain⟨j,hj,he⟩:=mid_attain hf (pin i) (msg i)
 have hs:=(Harvest.na7T hu hν hw hH (fiber_coeff H ν) (hm i) hj ht ht' hmin).2.2
 omega
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableDeep:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,5,(3,2,0),t=>if t=0 then -252 else if t=1 then -92 else if t=8 then -52 else if t=2 then -22 else if t=32 then -52 else if t=9 then -10 else if t=33 then -10 else if t=4 then 2 else 0
 | 7,1,5,(4,0,1),t=>if t=0 then 42 else if t=1 then 32 else if t=8 then 12 else if t=2 then 17 else if t=32 then 12 else if t=9 then 7 else if t=3 then 6 else if t=33 then 5 else if t=10 then 2 else if t=4 then 1 else 0
 | 7,1,5,(5,1,0),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -32 else if t=2 then -8 else if t=32 then -32 else if t=9 then -4 else if t=33 then -4 else 0
 | 7,1,5,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,3,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -16 else if t=2 then -16 else if t=32 then -12 else if t=9 then -12 else if t=3 then -12 else if t=16 then -8 else if t=33 then -8 else if t=10 then -8 else if t=4 then -8 else if t=40 then -4 else if t=17 then -4 else if t=34 then -4 else if t=11 then -4 else if t=5 then -4 else 0
 | 7,5,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | _,_,_,_,_=>0
def deepRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableDeep u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nEx0:deepRules 7 0 5 4=true:=by decide+kernel
theorem nEx1:deepRules 7 1 5 3=true:=by decide+kernel
theorem nEx2:deepRules 7 3 7 2=true:=by decide+kernel
theorem nEx3:deepRules 7 5 7 1=true:=by decide+kernel
theorem recover_deep{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:deepRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableDeep u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nB5s[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:deepRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_deep hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
theorem nb95[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:5≤n):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z):=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:deepRules 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  nB5s (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=na7T (Or.inr rfl) hν hw hH he hm hj (n:=5)
  (by decide) (by decide) (fun x h h'=>hn.trans (hmin x h h'))
 change m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z)
 by_cases h:z=0
 · have:=hh 0 4 5 hn nEx0 (by decide) h
   omega
 by_cases h:z=1
 · have:=hh 1 3 5 hn nEx1 (by decide) h
   omega
 by_cases h:z=3∧7≤n
 · have:=hh 3 2 7 h.2 nEx2 (by decide) h.1
   omega
 by_cases h:z=5∧7≤n
 · have:=hh 5 1 7 h.2 nEx3 (by decide) h.1
   omega
 omega
open Aster71.Disc18 Scalar7109.Discs
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem local_deep[CharP k 2130706433](hν:ν 0=0)(hw:ord ν=7)
  (hH:Raw.index H=7)(hf:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(hn:5≤n)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x)):
  LocalLaw pin msg μ H ν 10 ∧
  (7≤n→ ∀i,2*μ i+6≤2*ν.degree+Triad18.mid (pin i) (msg i) (fiber H ν)):=by
 constructor
 · intro i
   refine⟨(localLaw_of_precision (Or.inr rfl) hν hw hH hf hm i).1,?_⟩
   obtain⟨j,hj,he⟩:=attained hf (pin i) (msg i) 2
   have hs:=(nb95 hν hw hH (fiber_coeff H ν) (hm i) hj hmin hn).1
   rw[he]
   omega
 intro hn' i
 obtain⟨j,hj,he⟩:=Triad18.mid_attain hf (pin i) (msg i)
 have hs:=(nb95 hν hw hH (fiber_coeff H ν) (hm i) hj hmin hn).2 hn'
 omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=7→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=7):
  ∃ν:Shape,ν 0=0∧ord ν=7∧fiber H ν≠0 ∧
   3≤ν.degree∧ν.degree≤7∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=7:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=7)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ord_eq] at hv
 refine⟨?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
def order2(n:ℕ):=if n≤4 then 7 else 10
def order3(n:ℕ):=if n=7 then 6 else min n 5
theorem combined(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
  ∀i,2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν):=by
 have hv:=Triad18.local_mid (Or.inr rfl) hν hw hu hf hm (t:=min ν.degree 5)
  (by omega) (by omega) (fun y hy hz=>(min_le_left ..).trans (hmin y hy hz))
 unfold order2 order3
 split
 next hs=>
  rw[if_neg (by omega)]
  exact⟨localLaw_of_precision (Or.inr rfl) hν hw hu hf hm,hv⟩
 next hs=>
  have hj:=Harvest.local_deep hν hw hu hf hm (by omega) hmin
  refine⟨hj.1,?_⟩
  split
  · exact hj.2 (by omega)
  exact hv
end Aster71.Contact.FluxSeven18
end
noncomputable section
namespace Aster71.Contact.FluxFive18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=5→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=5):
  ∃ν:Shape,ν 0=0∧ord ν=5∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤5∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=5:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=5)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ord_eq] at hv
 refine⟨?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
def order2(n:ℕ):=3*Harvest.dcut (min n 4)
def order3(n:ℕ):=min n 4
theorem combined(hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
  ∀i,2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν):=by
 have h (i:I):=Harvest.five_local hν hw hu (fiber_coeff H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..)
  (fun x hx hz=>(min_le_left ..).trans (hmin x hx hz))
 have he:(order2 ν.degree+2)/3=Harvest.dcut (min ν.degree 4):=by unfold order2;omega
 refine⟨fun i=>⟨(h i).1,?_⟩,fun i=>(h i).2.2⟩
 rw[he]
 exact(h i).2.1
end Aster71.Contact.FluxFive18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableOuter:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,4,(1,3,0),t=>if t=0 then 28 else if t=1 then 20 else if t=2 then 12 else if t=3 then 4 else 0
 | 7,0,4,(2,1,1),t=>if t=0 then 84 else if t=1 then 36 else if t=8 then 16 else if t=2 then 8 else if t=9 then 4 else 0
 | 7,0,4,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,4,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,4,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,4,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,6,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,6,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,7,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,5,6,(5,1,0),t=>if t=0 then -28 else if t=1 then -24 else if t=8 then -24 else if t=2 then -20 else if t=32 then -24 else if t=9 then -20 else if t=3 then -16 else if t=16 then -20 else if t=33 then -20 else if t=10 then -16 else if t=4 then -12 else if t=40 then -20 else if t=17 then -16 else if t=34 then -16 else if t=11 then -12 else if t=5 then -8 else if t=64 then -20 else if t=24 then -16 else if t=41 then -16 else if t=18 then -12 else if t=35 then -12 else if t=12 then -8 else if t=6 then -4 else 0
 | 7,5,6,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | 7,6,7,(7,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else if t=40 then 4 else if t=17 then 4 else if t=34 then 4 else if t=11 then 4 else if t=5 then 4 else if t=64 then 4 else if t=24 then 4 else if t=41 then 4 else if t=18 then 4 else if t=35 then 4 else if t=12 then 4 else if t=6 then 4 else 0
 | _,_,_,_,_=>0
def outerRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableOuter u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nsg3:outerRules 7 0 4 4=true :=Kq
theorem nsg4:outerRules 7 0 5 5=true :=Kq
theorem nsg5:outerRules 7 0 6 6=true :=Kq
theorem nsg6:outerRules 7 0 7 7=true :=Kq
theorem nsg7:outerRules 7 1 7 4=true :=Kq
theorem nsg8:outerRules 7 5 6 1=true :=Kq
theorem nsg9:outerRules 7 6 7 1=true :=Kq
theorem recover_outer{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:outerRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableOuter u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nB5t[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:outerRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_outer hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
open Scalar7109.Discs
theorem edge_loss[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:3≤n)(hn':n≤7):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:outerRules 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  nB5t (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=na7T (Or.inr rfl) hν hw hH he hm hj (n:=min n 5)
  (by omega) (by omega) (fun x h h'=>(min_le_left ..).trans (hmin x h h'))
 have h₁ (h:5≤n):=nb95 hν hw hH he hm hj hmin h
 change m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 by_cases hz:z=0
 · have h₄:=hh 0 4 4
   have h₅:=hh 0 5 5
   have h₆:=hh 0 6 6
   have h₇:=hh 0 7 7
   by_cases hn₇:7≤n
   · have:=h₇ hn₇ nsg6 Dp hz
     split_ifs<;>omega
   by_cases hn₆:6≤n
   · have:=h₆ hn₆ nsg5 Dp hz
     split_ifs<;>omega
   by_cases hn₅:5≤n
   · have:=h₅ hn₅ nsg4 Dp hz
     split_ifs<;>omega
   by_cases hn₄:4≤n
   · have:=h₄ hn₄ nsg3 Dp hz
     split_ifs<;>omega
   split_ifs<;>omega
 by_cases hn₅:5≤n
 · have ht:=h₁ hn₅
   by_cases h:z=1∧7≤n
   · have:=hh 1 4 7 h.2 nsg7 Dp h.1
     split_ifs<;>omega
   by_cases h:z=5∧6≤n
   · have:=hh 5 1 6 h.2 nsg8 Dp h.1
     split_ifs<;>omega
   by_cases h:z=6∧7≤n
   · have:=hh 6 1 7 h.2 nsg9 Dp h.1
     split_ifs<;>omega
   split_ifs<;>omega
 split_ifs<;>omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableLast:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,5,(5,0,0),t=>if t=0 then 4 else 0
 | 5,4,5,(5,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else 0
 | _,_,_,_,_=>0
def lastRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableLast u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nz7p:lastRules 5 0 5 5=true:=by decide+kernel
theorem nz7q:lastRules 5 4 5 1=true:=by decide+kernel
theorem recover_last{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:lastRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableLast u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem special_last[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:lastRules u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_last hu h₀ hn hr
 have h₁:=probe_plus_diff (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
open Scalar7109.Discs Disc18.Triad18
open Disc18.Hexa18
theorem six_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z ∧
  m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:fiveRules 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  special_bound5 rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 have top {l r:ℕ} (ht:lastRules 5 l 5 r=true) (hp:5≤n) (hr:r≤5)
   (hx:z≤l):m+r≤ν.degree+z+j:=
  special_last rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr (Or.inl hx)
 change m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have hb:=liftRow nel4 hn Dp (by omega)
 by_cases hz:z=0
 · by_cases h5:n=5
   · have h:=top nz7p (by omega) Dp (by omega)
     omega
   by_cases h4:n=4
   · have h:=liftRow nek9 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow nek8 (by omega) Dp (by omega)
     omega
   have h:=liftRow nek7 hn Dp (by omega)
   omega
 by_cases h1:z=1
 · by_cases h4:4≤n
   · have h:=liftRow nel1 (by omega) Dp (by omega)
     omega
   have h:=liftRow nel0 hn Dp (by omega)
   omega
 by_cases h5:n=5∧z≤4
 · have h:=top nz7q (by omega) Dp (by omega)
   omega
 by_cases h4:n=4∧z≤3
 · have h:=liftRow nel3 (by omega) Dp (by omega)
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow nel2 (by omega) Dp (by omega)
   omega
 omega
theorem six_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m+min n 4≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh,←add_assoc ν.degree]
   exact(six_single hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have hz:=(six_single hν hw hH he hm hj hn hn' hmin).2.1
   omega
 obtain⟨j,hj,hh⟩:=attained hne α β 4
 rw[hh,←add_assoc ν.degree]
 exact(six_single hν hw hH he hm hj hn hn' hmin).2.2
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def sixTable:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,5,(6,0,0),t=>if t=0 then 4 else 0
 | 6,1,5,(4,1,0),t=>if t=0 then -50 else if t=1 then -10 else if t=8 then -10 else
   if t=2 then 2 else if t=32 then -10 else if t=3 then 2 else 0
 | 6,1,5,(6,0,0),t=>if t=0 then -20 else if t=1 then -4 else if t=8 then -4 else
   if t=32 then -4 else 0
 | _,_,_,_,_=>0
def sixRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (sixTable u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem six_rules{z:ℕ}(hz:z≤1):sixRules 6 z 5 (4-z)=true:=by
 interval_cases z<;>decide+kernel
theorem recover_six{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:sixRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (sixTable u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nc7C[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:sixRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_six hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Contact Layers Raw Census Harvest Scalar7109.Discs
open scoped Classical Pointwise
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]{pin msg:ι→k}
 {μ:ι→ℕ}{H:Form k}{ν:Shape}
theorem four_local(hν:ν 0=0)(hw:ord ν=6)(hH:Raw.index H=6)
  (hne:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))
  (hmin:∀x∈H.support,ord x=6→5≤size (pos x)):LocalLaw pin msg μ H ν 10:=by
 intro i
 have hu:6=6∨6=7:=Or.inl rfl
 refine⟨(ncH3 hu hν hw hH (fiber_coeff H ν) hne (hm i)
  (fun x hx h=>(by omega:3≤5).trans (hmin x hx h))).1,?_⟩
 obtain⟨j,hj,he⟩:=attained hne (pin i) (msg i) 2
 rw[he]
 let z:=Polynomial.rootMultiplicity (pin i)
  ((Polynomial.taylor (Polynomial.C (msg i)) (fiber H ν)).coeff j)
 change μ i+4≤ν.degree+(2*z+j)
 have hh:=(na7T hu hν hw hH (fiber_coeff H ν) (hm i) hj
  (by decide:3≤5) le_rfl hmin).2.2
 change 2*μ i+5≤2*(ν.degree+j)+3*z at hh
 by_cases hz:z≤1
 · have h₀:=nc7C hu hν hw hH (fiber_coeff H ν) (hm i) hj hmin
    (six_rules hz) (by omega)
   change μ i+(4-z)≤ν.degree+z+j at h₀
   omega
 omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def bonusTable:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,4,(2,2,0),t=>if t=0 then 36 else if t=1 then 16 else if t=2 then 4 else 0
 | 6,0,4,(3,0,1),t=>if t=0 then 24 else if t=1 then 4 else if t=8 then 4 else 0
 | 6,0,4,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,4,(6,0,0),t=>if t=0 then 4 else 0
 | 6,0,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,5,(6,0,0),t=>if t=0 then 4 else 0
 | 6,0,6,(6,0,0),t=>if t=0 then 4 else 0
 | 6,5,6,(6,0,0),_=> -4
 | _,_,_,_,_=>0
def bonusRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (bonusTable u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem bon604:bonusRules 6 0 4 4=true:=by decide+kernel
theorem bon605:bonusRules 6 0 5 5=true:=by decide+kernel
theorem bon606:bonusRules 6 0 6 6=true:=by decide+kernel
theorem bon656:bonusRules 6 5 6 1=true:=by decide+kernel
theorem recover_bonus{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:bonusRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (bonusTable u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nf7s[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:bonusRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_bonus hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
theorem six_edge[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=6)(hH:Raw.index H=6)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=6→n≤size (pos x))
  (hn:3≤n)(hn':n≤6):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 5≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:bonusRules 6 k t r=true)
   (hr:r≤6)(he':z=k):m+r≤ν.degree+z+j:=
  nf7s (Or.inl rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have hs:=na7T (Or.inl rfl) hν hw hH he hm hj (n:=min n 5)
  (by omega) (by omega) (fun x h h'=>(min_le_left ..).trans (hmin x h h'))
 change m+min n 5≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 by_cases hz:z=0
 · have h₄:=hh 0 4 4
   have h₅:=hh 0 5 5
   have h₆:=hh 0 6 6
   by_cases hn₆:6≤n
   · have:=h₆ hn₆ bon606 (by decide) hz
     omega
   by_cases hn₅:5≤n
   · have:=h₅ hn₅ bon605 (by decide) hz
     omega
   by_cases hn₄:4≤n
   · have:=h₄ hn₄ bon604 (by decide) hz
     omega
   omega
 by_cases hz':z=1∧5≤n
 · have:=nc7C (Or.inl rfl) hν hw hH he hm hj
    (fun x h h'=>hz'.2.trans (hmin x h h')) (six_rules hz'.1.le) (by omega)
   omega
 by_cases h:z=5∧6≤n
 · have:=hh 5 1 6 h.2 bon656 (by decide) h.1
   omega
 omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
open Scalar7109.Discs
def order4(n:ℕ):=if n=6 then 5 else if n=7 then 6 else n
theorem extra_law(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (∀i,μ i+order4 ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
  (∀i,3*μ i+ν.degree≤3*ν.degree+Hexa18.narrow (grid ρ i) (word ρ fam i) (fiber H ν)) ∧
  (∀i,μ i+ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 4 (fiber H ν)):=by
 refine⟨?_,?_,?_⟩
 · intro i
   obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 3
   have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').1
   unfold order4
   rw[he]
   omega
 · intro i
   obtain⟨j,hj,he⟩:=Hexa18.narrow_attain hf (grid ρ i) (word ρ fam i)
   have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.1
   rw[he]
   omega
 intro i
 obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 4
 have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.2
 rw[he]
 omega
def norm6(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def sixBar(b n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm6 a r p o f g,(r*((order2 n+2)/3)+p*order3 n+o*order4 n+f*n+g*n)*262144+w*(132178*b),
  w,norm6 a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem sixPay{a r p o f g w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (sixBar H.totalDegree ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 obtain⟨h₃,h₄,h₅⟩:=extra_law hν hw hf hu hn hn' hmin hm
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc
  h₁ h₂ h₃ h₄ h₅
 simp only[sixBar,norm6,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
end Aster71.Contact.FluxSeven18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSix18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=6→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=6):
  ∃ν:Shape,ν 0=0∧ord ν=6∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤6∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=6:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=6)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ord_eq] at hv
 refine⟨?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
def order2(n:ℕ):=if n≤4 then 7 else 10
def order3(n:ℕ):=min n 5
theorem combined(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
  ∀i,2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν):=by
 have hv:=Triad18.local_mid (Or.inl rfl) hν hw hu hf hm (t:=min ν.degree 5)
  (by omega) (by omega) (fun y hy hz=>(min_le_left ..).trans (hmin y hy hz))
 refine⟨?_,hv⟩
 unfold order2
 split
 · exact fun i=>Harvest.ncH3 (Or.inl rfl) hν hw hu (fiber_coeff H ν) hf (hm i)
    (fun y hy h=>hn.trans (hmin y hy h))
 · exact Disc18.four_local hν hw hu hf hm (fun y hy h=>(by omega:5≤ν.degree).trans (hmin y hy h))
open Scalar7109.Discs
def order4(n:ℕ):=min n 5
theorem extra_law(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)(hn':ν.degree≤6)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (∀i,μ i+order4 ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
  (∀i,3*μ i+ν.degree≤3*ν.degree+Hexa18.narrow (grid ρ i) (word ρ fam i) (fiber H ν)) ∧
  (∀i,μ i+ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 4 (fiber H ν)):=by
 refine⟨?_,?_,?_⟩
 · intro i
   obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 3
   have h:=(Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').1
   unfold order4
   rw[he]
   omega
 · intro i
   obtain⟨j,hj,he⟩:=Hexa18.narrow_attain hf (grid ρ i) (word ρ fam i)
   have h:=(Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.1
   rw[he]
   omega
 intro i
 obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 4
 have h:=(Harvest.six_edge hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.2
 rw[he]
 omega
def norm6(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def sixBar(b n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm6 a r p o f g,(r*((order2 n+2)/3)+p*order3 n+o*order4 n+f*n+g*n)*262144+w*(132178*b),
  w,norm6 a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem sixPay{a r p o f g w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)(hn':ν.degree≤6)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (sixBar H.totalDegree ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 obtain⟨h₃,h₄,h₅⟩:=extra_law hν hw hf hu hn hn' hmin hm
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc
  h₁ h₂ h₃ h₄ h₅
 simp only[sixBar,norm6,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
end Aster71.Contact.FluxSix18
end
noncomputable section
namespace Aster71.Contact.FluxSixFive18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f t w c:ℕ}
open FluxFive18
def bar(b n a r p o f t w c:ℕ):AffineBar:=
 ⟨a+r+2*p+o+3*f+t,(r*((order2 n+2)/3)+p*order3 n+o*min n 4+f*n+t*n)*262144+w*(132178*b),w,
  (a+r+2*p+o+3*f+t)*n*262144+c*(b-n)⟩
include E in
theorem pay{a r p o f t w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)(hn':ν.degree≤5)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132178 d a r p o f t w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f t w c (fiber H ν))
  (hc:w*132178≤c):
  (bar H.totalDegree ν.degree a r p o f t w c).Pays (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 have hx (i:I):=Harvest.six_local hν hw hu (fiber_coeff H ν) hf (hm i) hn hn' hmin
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc h₁ h₂
  (fun i=>(hx i).1) (fun i=>(hx i).2.1) (fun i=>(hx i).2.2)
 simp only[bar,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
end Aster71.Contact.FluxSixFive18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxOrder19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
open Scalar7109.Discs
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f g w c u:ℕ}
def norm(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def twoBar(b n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*2+p*2+o*2+f*2+g*2)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 if u=5 then FluxSixFive18.bar b n a r p o f g w c
 else if u=7 then FluxSeven18.sixBar b n a r p o f g w c
 else if n=2 then twoBar b n a r p o f g w c
 else FluxSix18.sixBar b n a r p o f g w c
theorem extra{P:Scalar7109.Discs.Biv k}{α β:k}{m:ℕ}(hf:P≠0)
  (h:m≤n+level α β 1 P∧m+2≤n+level α β 2 P):
  2*m+2≤2*n+Triad18.mid α β P∧m+2≤n+level α β 3 P ∧
  3*m+2≤3*n+Hexa18.narrow α β P∧m+2≤n+level α β 4 P:=by
 refine⟨?_,?_,?_,?_⟩
 · obtain⟨i,hi,he⟩:=Triad18.mid_attain hf α β
   have h₁:=level_le hi α 1
   have h₂:=level_le hi α 2
   omega
 · obtain⟨i,hi,he⟩:=attained hf α β 3
   have h₂:=level_le hi α 2
   omega
 · obtain⟨i,hi,he⟩:=Hexa18.narrow_attain hf α β
   have h₁:=level_le hi α 1
   have h₂:=level_le hi α 2
   omega
 obtain⟨i,hi,he⟩:=attained hf α β 4
 have h₂:=level_le hi α 2
 omega
include E in
theorem twoPay(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (twoBar H.totalDegree ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i):=by
 have hv:=localLaw_of_precision (Or.inl rfl) hν hw hu hf hm
 have hz (i:I):=extra hf (hv i)
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hv
  (fun i=>(hz i).1) (fun i=>(hz i).2.1) (fun i=>(hz i).2.2.1) (fun i=>(hz i).2.2.2)
 simpa only[twoBar,norm,AffineBar.Pays,add_assoc,show(6+2)/3=2 by decide] using ht
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:5≤u)(hv:u≤7)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0∧(u+2)/3≤ν.degree∧ν.degree≤u ∧
   (∀x∈H.support,ord x=u→ν.degree≤Harvest.size (Harvest.pos x))∧Handles ρ fam H μ u ν:=by
 interval_cases u
 · obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=FluxFive18.exists_minimal hh hy
   exact⟨ν,hν,hw,hf,hn,hn',hmin,fun h hd hl hc=>
    FluxSixFive18.pay (E:=E) hν hw hf hy hn hn' hmin hm h hd hl hc⟩
 · obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=FluxSix18.exists_minimal hh hy
   refine⟨ν,hν,hw,hf,hn,hn',hmin,?_⟩
   intro d a r p o f g w c h hd hl hc
   simp only[bar,show ¬(6:ℕ)=5 by decide,show ¬(6:ℕ)=7 by decide,if_false]
   split
   · exact twoPay (E:=E) hν hw hf hy hm h hd hl hc
   exact FluxSix18.sixPay (E:=E) hν hw hf hy (by omega) hn' hmin hm h hd hl hc
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=FluxSeven18.exists_minimal hh hy
 exact⟨ν,hν,hw,hf,hn,hn',hmin,fun h hd hl hc=>
  FluxSeven18.sixPay (E:=E) hν hw hf hy hn hn' hmin hm h hd hl hc⟩
end Aster71.Contact.BoxOrder19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxOrder19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
open Scalar7109.Discs
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f g w c u:ℕ}
variable{i t:ℕ}
def Available(b u q n i j:ℕ):Prop:=
 ∀L,i≤L→ L≤j →
  ∃(d a r p o f g w c i₀ i₁:ℕ) (x:MeanRow),Hexa18.Net 132178 d a r p o f g w c ∧
  b≤d+n∧w*132178≤c∧(0+norm a r p o f g)*(262144-178286+132178)≤c ∧
  x.check b u (1000000000000*q+1) i₀ i₁ (bar b u n a r p o f g w c)=true ∧
  i₀≤L∧L≤ i₁
theorem leaf(h:Hexa18.Net 132178 d a r p o f g w c)
  (hd:b≤d+n)(hw:w*132178≤c)
  (hc:(0+norm a r p o f g)*(262144-178286+132178)≤c)
  (x:MeanRow)(hx:x.check b u (1000000000000*q+1) i j (bar b u n a r p o f g w c)=true):
  Available b u q n i j:=
 fun _ hi hj=>⟨d,a,r,p,o,f,g,w,c,i,j,x,h,hd,hw,hc,hx,hi,hj⟩
theorem connect(h:Available b u q n i t)(h':Available b u q n (t+1) j):
  Available b u q n i j:=by
 intro L h₀ h₁
 by_cases ht:L≤t
 · exact h L h₀ ht
 exact h' L (by omega) h₁
theorem bare(hlo:5≤u)(hhi:u≤7)
  (hp:Quote (118023^2) b u 335 145 (1000000000000*q+1))
  (h:∀n,(u+2)/3≤n→n≤u→ Available b u q n (132178*b) ((b+u)*178286)):
  nae1 b u q:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf geo hH fit h₁ h₂
 subst b u
 by_contra! he
 apply(not_lt_of_ge (Nat.cast_le.mpr he:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude 132178 H
 · exact(High19.tall_cost ha hf geo fit ht).trans_lt hp.basic
 have hl:=(lt_of_not_ge ht).le
 choose μ hm using fun i=>precision_exists ha (grid ρ i) (word ρ fam i)
 obtain⟨ν,_,_,_,hn,hn',_,hfull⟩:=basis (E:=E) ha.prime.ne_zero rfl hlo hhi hm
 obtain⟨d,a,r,p,o,f,g,w,c,i₀,i₁,x,hn₀,hd,hw,hc,hx,hi,hj⟩:=
  h _ hn hn' _ (altitude_degree _ ha.prime.ne_zero) hl
 have hl₁:=(BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index
   (by have:=hn₀.constant;unfold norm;omega:0+norm a r p o f g≤w) hc (fiber H ν)
 exact quote_weight ha hf geo hH fit hl hm hx hi hj (hfull hn₀ hd hl₁ hw)
end Aster71.Contact.BoxOrder19
end
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5u:Done19 108:=
 nad4 108 36 0xb943ad02e40eb00b8c3aa82e20ea60b843a802e00e9c0b7cba602de2e920b74ba382dc2e8a0b6cba102da2e800b64b9e82d82e760b5cb9c82d62e6c0b54b9a02d42e640b4cb9782d24e5a0b4539502d04e500b3d39302ce4e460b3539082cc4e3e0b2d38e02ca4e340b25b8b82c86e2a0b1db8982c66e200b15b8702c46e180b0db8482c26e0e0b0638282c08e040afe38002be8dfc0af637d82bc8df20aeeb7b02baade80ae6b7902b8adde0adeb7682b6cdd60ad737402b4cdcc0acf37202b2cdc20ac7b6f82b0edba0abfb6d02aeedb00ab836b02ad0da60ab036882ab0d9e0aa836602a92d940aa0b6402a72d8a0a9936182a54d820a9135f02a34d780a89b5d02a16d700a81b5a829f8d660a7a358829d8d5c0a72356029bad540a6ab538299ad4a0a633518297cd420a5b34f0295ed380a53b4d02940d2e0a4c34a82920d260a44b4802902d1c0a3cb46028e4d140a35343828c6d0a0a2db41828a6d020a2633f02888cf80a1eb3d0286acee0a1733a8284cce60a0fb388282ecdc0a0833602810cd40a00334027f2cca09f8b31827d4cc209f132f827b6cb809ea32d02798cb009e2b2b0277aca609db3288275cc9e09d3b268273ec9609cc32402722c8c09c4b2202704c8409bd31f826e6c7a09b631d826c8c7209aeb1b826aac6809a73190268ec60099fb1702670c580998b1482652c4e099131282636c460989b1082618c3c0982b0e025fcc34097b30c025dec2c097430a025c2c22096cb07825a4c1a0965b0582588c12095e3038256ac0809573010254ec0009502ff02532bf80948afd02514bf00941afa824f8be6093aaf8824dcbde0933af6824c0bd6092c2f4824a2bce09252f202486bc4091e2f00246abbc09172ee0244ebb409102ec02432bac09092ea02416ba409022e7823fab9a08fb2e5823deb9208f42e3823c4b8a08edae1823a8b8208e6adf8238cb7a08dfadd82370b7208d8adb82356b6a08d22d98233ab6208cb2d78231eb5a08c4ad582304b5208bdad3822e8b4a08b72d1822ceb4208b02cf822b2b3a08a9acd82298b3208a32cb8227eb2a089c2c982264b220895ac782248b1a088f2c58222eb120888ac382214b0a08822c1821fab02087babf821e0afa08752bd821c6af2086eabb821aeaec08682ba02194ae40861ab80217aadc085bab602160ad408552b402148acc084f2b28212eac60848ab082116abe0842aae820fcab6083c2ad020e4ab008362ab020ccaa808302a9020b4aa0082a2a78209ca9a08242a582084a92081e2a40206ca8c08182a202054a8408122a08203ca7e080c29e82024a760806a9d0200ea700800a9b01ff6a6a07fb29981fe0a6207f529801fc4a5c07ec29601f9ca5607e229481f74a4e07d829301f4ca4807ce29101f24a4207c428f81efea3c07baa8e01ed6a3607b0a8c81eaea2e07a6a8b01e88a28079d28981e60a22079328801e3aa1c0789a8681e12a16077fa8501deca10077628381dc6a0c076ca8201d9ea06076328081d78a000759a7f81d529f8075027c81d2e9ec074727a01d0c9e2073ea7781cea9d80736a7501cc89ce Kq Kq
private theorem nv5v:Done19 109:=
 nad4 109 37 0x2e98ecc0ba23b202e78ec20b9a3af82e58eb80b923ad02e38eb00b8a3aa82e18ea60b823a802df8e9c0b7a3a602ddae920b72ba382dbae8a0b6aba102d9ae800b62b9e82d7ae760b5ab9c82d5ae6c0b52b9a02d3ae620b4ab9782d1ae5a0b4339502cfce500b3b39302cdce460b3339082cbce3e0b2b38e02c9ce340b23b8b82c7ee2a0b1bb8982c5ee200b13b8702c3ee180b0bb8482c20e0e0b0438282c00e040afc38002be0dfc0af437d82bc2df20aecb7b82ba2de80ae4b7902b82dde0add37682b64dd60ad537402b44dcc0acd37202b26dc20ac5b6f82b06dba0abdb6d02ae8db00ab636b02ac8da60aae36882aaad9e0aa6b6682a8ad940a9eb6402a6cd8c0a9736182a4cd820a8f35f82a2ed780a87b5d02a0ed700a8035a829f0d660a78358829d2d5c0a70b56029b2d540a6935402994d4a0a6135182976d420a59b4f02956d380a5234d02938d300a4ab4a8291ad260a42b48828fcd1c0a3b346028ded140a33b44028c0d0a0a2c341828a0d020a24b3f82882cf80a1d33d02864cf00a15b3a82846ce60a0e33882828cde0a06b360280acd409ff334027ecccc09f7b31827cecc209f032f827b0cba09e8b2d82792cb009e132b02774ca809d9b2902758c9e09d23268273ac9609cab248271cc8e09c3b22026fec8409bc320026e0c7c09b4b1d826c4c7209ad31b826a6c6a09a631982688c60099eb170266cc5809973150264ec50099031302632c460988b1082614c3e0981b0e825f8c36097a30c825dac2c097330a025bec24096bb08025a0c1c0964b0602584c12095db0382568c0a09563018254ac02094f2ff8252ebfa09482fd02512bf009412fb024f6be80939af9024d8be00932af7024bcbd8092baf5024a0bce0924af282484bc6091daf082468bbe0916aee8244cbb6090faec82430bae0908aea82414ba60901ae8023fab9c08fb2e6023deb9408f42e4023c2b8c08ed2e2023a6b8408e62e00238cb7c08dfade02370b7408d8adc02354b6c08d22da0233ab6408cb2d80231eb5c08c4ad602304b5408bdad4022eab4c08b72d2022ceb4408b0ad0022b4b3c08a9ace0229ab3408a32cc02280b2c089caca02264b2408962c80224ab1c088fac602230b1408892c402216b0e0882ac2821fcb06087c2c0821e4afe0875abe821caaf6086fabc821b0aee08692ba82198ae80862ab90217eae0085cab702164ad808562b50214cad008502b382134aca084a2b18211aac20843aaf82102aba083daae020eaab40837aac020d2aac0831aaa820baaa6082baa8820a2a9e0825aa68208aa98081faa502072a90081a2a38205ca8a08142a182044a82080e2a00202ea7c0808a9e02016a76080329c81ffea6e07faa9b01fd6a6807f0a9901faea6207e6a9781f88a5c07dd29601f60a5407d329481f38a4e07c929301f10a4807bf29101ee8a4207b528f81ec2a3c07aba8e01e9aa3607a1a8c81e74a30079828b01e4ca2a078e28981e26a240784a8881dfea1e077b28701dd8a18077128581db2a140767a8401d8ca0c075ea8201d68a02075627f81d469f8074da7d01d249ee Kq Kq
private theorem nv5x:Done19 110:=
 nad4 110 37 0x2ee0ee40bb43b782ec0eda0bac3b582ea0ed00ba43b302e80ec80b9c3b082e60ebe0b943ae02e40eb40b8c3ac02e20eaa0b843a982e00ea00b7c3a702de0e980b743a482dc2e8e0b6cba202da2e840b64ba002d82e7a0b5cb9d82d62e720b54b9b02d42e680b4cb9882d22e5e0b4539682d04e540b3d39402ce4e4c0b3539182cc4e420b2d38f82ca4e380b2538d02c86e2e0b1db8a82c66e260b15b8802c46e1c0b0db8602c28e120b0638382c08e0a0afe38102be8e000af637f02bcadf60aeeb7c82baadee0ae6b7a02b8ade40adf37802b6cdda0ad737582b4cdd20acf37302b2edc80ac7b7102b0edbe0abfb6e82af0db60ab836c02ad0dac0ab036a02ab2da20aa8b6782a92d9a0aa136502a74d900a9936302a54d860a91b6082a36d7e0a89b5e02a18d740a8235c029f8d6c0a7ab59829dad620a72b57829bcd580a6b3550299cd500a63b528297ed460a5bb5082960d3e0a5434e02942d340a4cb4c02922d2c0a4534982904d220a3db47828e6d180a36345028c8d100a2e343028aad060a26b408288ccfe0a1f33e8286ecf40a17b3c02850cec0a1033a02832ce20a08b3782814cda0a01335827f6cd009f9b33027d8cc809f2331027bacbe09eb32e8279ccb609e3b2c8277ecae09dc32a02760ca409d4b2802744c9c09cd32582726c9209c632382708c8a09beb21826ecc8009b731f026cec7809b031d026b0c7009a8b1a82694c6609a131882676c5e099a31682658c560992b140263cc4c098bb120261ec44098431002602c3c097d30d825e6c320975b0b825c8c2a096eb09825acc220967b070258ec18096030502572c10095930302556c0809523010253ac00094b2fe8251ebf60943afc82500bee093cafa824e4be60935af8824c8bde092eaf6824acbd40927af402490bcc0920af202474bc40919af002458bbc0912aee0243ebb4090c2ec02422bac09052ea02406ba408fe2e8023eab9a08f72e5823ceb9208f0ae3823b4b8a08e9ae182398b8208e2adf8237eb7a08dc2dd82362b7208d52db82348b6a08cead98232cb6208c82d782312b5a08c12d5822f8b5208baad3822dcb4a08b42d1822c2b4208adacf822a8b3a08a72ce0228eb3408a02cc02274b2c0899aca0225ab240893ac802240b1c088d2c602226b140886ac40220cb0c08802c2021f4b060879ac0821daafe0873abe821c0af6086d2bc821a8aee08672bb0218eae80860ab902176ae0085aab70215ead80854ab582146ad2084e2b38212caca08482b182114ac408422b0020fcabc083c2ae020e4ab408362ac820ccaae0830aaa820b6aa6082aaa90209eaa00824aa702086a9a081f2a582070a9208192a382058a8c0813aa202042a84080e2a082026a7e0804a9f01ffea7807faa9d01fd6a7207f0a9b81faea6a07e6a9a01f86a6407dca9881f5ea5e07d2a9701f36a5807c929501f10a5207bf29381ee8a4c07b529201ec0a4607ab29081e9aa4007a1a8f81e72a3a0797a8e01e4ca34078e28c81e24a2e0784a8b01dfea2a077aa8981dd8a240771a8881db6a1e076928601d92a140760a8381d70a0a Kq Kq
private theorem nv5y:Done19 111:=
 nad4 111 37 0x2f28efc0bc63bd82f08ef20bbe3bb82ee8ee80bb63b902ec8ede0bae3b682ea8ed60ba63b402e88ecc0b9e3b182e68ec20b963af82e48eb80b8e3ad02e28eb00b863aa82e08ea60b7e3a802de8e9c0b763a602dc8e920b6eba382daae880b66ba102d8ae800b5eb9e82d6ae760b56b9c82d4ae6c0b4eb9a02d2ae640b46b9782d0ce5a0b3f39502cece500b3739302ccce460b2f39082cace3e0b2738e02c8ee340b1fb8c02c6ee2a0b17b8982c4ee200b0fb8702c30e180b0838482c10e0e0b0038282bf0e040af838002bd2dfc0af0b7d82bb2df20ae8b7b82b92de80ae137902b74de00ad937682b54dd60ad1b7482b36dcc0ac9b7202b16dc40ac236f82af8dba0aba36d82ad8db00ab2b6b02abada80aaab6882a9ad9e0aa336682a7cd940a9b36402a5ed8c0a93b6202a3ed820a8c35f82a20d7a0a8435d02a02d700a7cb5b029e2d660a75358829c4d5e0a6d356829a6d540a65b5402988d4c0a5e35182968d420a56b4f8294ad3a0a4f34d0292cd300a4734b0290ed280a3fb48828f0d1e0a38346828d2d140a30b44028b4d0c0a2934202896d020a21b3f82876cfa0a1a33d8285acf00a12b3b0283cce80a0b3390281ece00a03b3682800cd609fc334827e2cce09f4b32027c4cc409ed330027a6cbc09e632d82788cb209deb2b8276acaa09d73298274eca009cfb2702730c9809c8b2502712c9009c1322826f6c8609b9b20826d8c7e09b2b1e826bac7409ab31c0269ec6c09a431a02680c64099cb1802664c5a0995b1582646c52098e3138262ac4a09873118260cc40097fb0f025f0c380978b0d025d4c300971b0b025b6c28096a3088259ac1e09633068257ec16095c30482562c0e095530282546c06094e30002528bfc0946afe0250cbf4093fafc024f0bec0938afa024d4be40931af8024b8bdc092aaf58249cbd209242f382482bca091d2f182466bc209162ef8244abba090f2ed8242ebb209082eb82412baa0901ae9823f8ba208faae7823dcb9a08f3ae5823c2b9208ed2e3823a6b8a08e62e18238cb8208dfadf82370b7a08d92dd82356b7208d22db8233cb6a08cbad982320b6208c52d782306b5a08be2d5822ecb5208b7ad3822d2b4a08b12d1822b8b4208aaacf8229eb3a08a42cd82284b32089dacb8226ab2a08972ca02250b2408912c802236b1c088aac60221eb1408842c402204b0c087e2c2821eab060877ac0821d2afe0871abe821baaf6086b2bc821a0af008652bb02188ae8085f2b902170ae008592b782158ada08532b582140ad2084d2b382128acc08472b202110ac408412b0020f8abe083b2ae820e0ab608352ac820caab0082faab020b2aa80829aa98209caa208242a782084a9c081eaa60206ea940818aa48204ea8e080eaa282026a880804aa101ffea8207faa9f81fd6a7a07f0a9e01faea7407e6a9c81f86a6e07dca9b01f5ea6807d2a9981f36a6207c8a9781f0ea5c07bea9681ee6a5607b529501ec0a5007ab29381e98a4a07a129201e72a440797a9081e4aa40078e28f01e26a3a078528e01e02a38077c28d01de0a2e0773a8a81dbea24 Kq Kq
private theorem nv5z:Done19 112:=
 nad4 112 38 0xbdc3c502f60f0e0bd43c282f40f060bcc3c002f20efc0bc43bd82f00ef20bbc3bb82ee0ee80bb43b902ec0ede0bac3b682ea0ed60ba43b402e80ecc0b9c3b182e60ec20b943af82e40eb80b8c3ad02e20eb00b843aa82e00ea60b7c3a802de0e9c0b743a602dc2e920b6cba382da2e8a0b64ba102d82e800b5cb9e82d62e760b54b9c82d42e6c0b4cb9a02d22e640b4539782d04e5a0b3d39502ce4e500b3539302cc4e460b2d39082ca6e3e0b25b8e02c86e340b1db8c02c66e2a0b15b8982c46e220b0e38702c28e180b0638482c08e0e0afe38282beae040af6b8002bcadfc0aeeb7d82baadf20ae737b82b8cde80adf37902b6cde00ad7b7682b4edd60acfb7482b2edcc0ac837202b10dc40ac037002af0dba0ab8b6d82ad2db20ab0b6b02ab2da80aa936902a94d9e0aa136682a76d960a99b6402a56d8c0a9236202a38d820a8a35f82a1ad7a0a82b5d829fad700a7b35b029dcd680a73b58829bed5e0a6bb56829a0d560a6435402980d4c0a5cb5202962d440a5534f82944d3a0a4db4d82926d300a45b4b02908d280a3e349028ead1e0a36b46828ccd160a2f344828aed0c0a27b4202890d040a2034002872cfa0a18b3d82854cf20a1133b82836ce80a09b3902818ce00a02b37027facd809fb334827dccce09f3b32827c0cc609ec330027a2cbc09e4b2e02784cb409ddb2c02766caa09d63298274aca209ceb278272cc9a09c7b250270ec9009c0323026f2c8809b8b21026d4c7e09b1b1e826b8c7609aa31c8269ac6e09a331a8267ec64099bb1802660c5c0994b1602644c54098d31402626c4c09863118260ac42097f30f825eec3a097830d825d0c320970b0b825b4c280969b0902598c200962b070257cc18095bb0502560c100954b0302544c08094db0082528bfe0946afe8250cbf6093fafc824f0bee0938afa824d4be60931af8824b8bde092aaf68249cbd60923af402480bcc091caf202464bc409162f00244abbc090f2ee0242ebb409082ec02412bac0901aea023f8ba408faae8023dcb9c08f42e6023c2b9408ed2e4023a6b8c08e6ae20238cb8408dfae002372b7c08d92de02356b7408d2adc0233cb6c08cc2da02322b6408c5ad802308b5c08bead6022eeb5408b82d4822d4b4e08b22d2822bab4608abad0822a0b3e08a52ce82286b36089eacc8226eb2e08982ca82254b2808922c90223ab20088bac702222b180885ac502208b10087f2c3821f0b0a08792c1821d8b020872abf821beafa086cabe021a6af40866abc0218eaec0860aba02176ae6085aab88215eade0854ab682146ad8084eab50212ead008492b302118aca08432b182100ac2083d2b0020eaabc0837aae020d2ab408322ac820bcaae082c2aa820a6aa80826aa90208aaa2081d2a782060a9a08132a602038a9408092a482010a8e07ff2a281fe8a8807f52a101fc0a8207eb29f81f98a7c07e129e01f70a7607d729c81f48a7007cd29b01f20a6a07c3a9981efaa6407b9a9801ed2a5e07afa9681eaca5807a629581e84a52079ca9401e60a50079429381e3ea4c078b29281e1aa44 Kq Kq
theorem noX4:nac3 108 112:=(nac3.extend (nac3.extend nv5u.seed nv5v.seed) (nac3.extend nv5x.seed (nac3.extend nv5y.seed nv5z.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5A:Done19 113:=
 nad4 113 38 0xbee3cb02fa8f260be63c882f88f1e0bde3c602f68f140bd63c382f48f0a0bce3c182f28f000bc63bf02f08ef60bbe3bc82ee8eee0bb63ba02ec8ee40bae3b782ea8eda0ba63b582e88ed00b9e3b302e68ec80b963b082e48ebe0b8e3ae02e28eb40b863ac02e08eaa0b7e3a982de8ea00b763a702dcae980b6eba482daae8e0b66ba282d8ae840b5eba002d6ae7a0b56b9d82d4ae720b4eb9b02d2ce680b4739902d0ce5e0b3f39682cece560b3739402ccce4c0b2f39182caee420b27b8f82c8ee380b1fb8d02c6ee300b17b8a82c50e260b1038882c30e1c0b0838602c10e140b00b8382bf2e0a0af8b8182bd2e000af0b7f02bb4df80ae937c82b94dee0ae137a82b76de40ad9b7802b56ddc0ad1b7582b38dd20aca37382b18dc80ac237102afadc00abab6e82adadb60ab336c82abcdac0aab36a02a9cda40aa3b6802a7ed9a0a9bb6582a60d920a9436302a40d880a8cb6102a22d7e0a8535e82a04d760a7d35c829e6d6c0a75b5a029c6d640a6e357829a8d5a0a66b558298ad520a5f3530296cd480a573510294ed400a4fb4e82930d360a4834c82912d2e0a40b4a028f4d240a39348028d6d1c0a31b45828b8d120a2a3438289ad0a0a22b410287cd000a1b33f0285ecf80a13b3c82840cee0a0c33a82822ce60a0533802804cdc09fdb36027e6cd409f6334027cacca09eeb31827accc209e7b2f8278ecba09e032d02772cb009d8b2b02754ca809d1b2902736c9e09ca3268271ac9609c2b24826fcc8e09bbb22826e0c8409b4320026c2c7c09ad31e026a6c7409a5b1c02688c6a099eb198266cc620997b178264ec5a099031582632c50098931302616c480982311025fac40097ab0f025dcc380973b0d025c0c2e096cb0a825a4c260965b0882588c1e095eb068256cc160957b0482550c0e0950b0282534c040949b0002518bfc0942afe024fcbf4093bafc024e0bec0934afa024c4be4092daf8024aabdc09272f60248ebd409202f402472bcc09192f202456bc40912aef8243cbba090baed82420bb209052eb82406baa08fe2e9823eaba208f7ae7823d0b9a08f0ae5823b6b9208ea2e38239ab8a08e3ae182380b8408dd2e002366b7c08d62de0234cb7408cfadc02332b6c08c92da02318b6408c2ad8022feb5c08bc2d6022e4b5408b62d4022cab4c08afad2822b0b4608a92d082298b3e08a2ace8227eb36089cacc82266b2e08962cb0224cb2808902c902234b200889ac70221ab180883ac582202b12087dac3821eab0a0877ac1821d2b020871ac0021baafc086babe021a2af40865abc8218aaee085faba82172ae60859ab90215aae00853ab702144ad8084e2b58212cad208482b382116acc0842ab2020feac4083d2b0820e8abe08372ae820d2ab808312ad020b0ab008272ab82088aaa081d2aa02060aa408132a882038a9e0808aa68200ea9807feaa501fe6a9207f4aa381fbea8c07eaaa201f96a8607e0aa081f6ea8007d729f01f48a7a07cd29d81f20a7407c329c81ef8a6e07b929b01ed2a6807b029a01eaea6607a729901e8aa62079ea9801e68a60 Kq Kq
private theorem nv5B:Done19 114:=
 nad4 114 38 0xc003d102ff0f400bf83ce82fd0f360bf03cc02fb0f2c0be83c982f90f220be03c782f70f180bd83c502f50f0e0bd03c282f30f060bc83c002f10efc0bc03bd82ef0ef20bb83bb82ed0ee80bb03b902eb0ede0ba83b682e90ed60ba03b402e70ecc0b983b202e50ec20b903af82e30eb80b883ad02e10eb00b803aa82df0ea60b783a802dd2e9c0b70ba602db2e920b68ba382d92e8a0b60ba102d72e800b58b9f02d52e760b50b9c82d34e6c0b4939a02d14e640b4139782cf4e5a0b3939582cd4e500b31b9302cb6e480b29b9082c96e3e0b21b8e82c76e340b1a38c02c58e2a0b1238982c38e220b0a38702c1ae180b02b8502bfae0e0afab8282bdae060af338002bbcdfc0aeb37e02b9cdf20ae3b7b82b7edea0adbb7902b5ede00ad437702b40dd80acc37482b22dce0ac4b7282b02dc40abcb7002ae4dbc0ab536d82ac4db20aadb6b82aa6da80aa5b6902a88da00a9e36702a68d960a96b6482a4ad8e0a8eb6202a2cd840a8736002a0ed7c0a7fb5d829eed720a7835b829d0d680a70b59029b2d600a68b5702994d560a6135482976d4e0a59b5282958d440a523500293ad3c0a4ab4d8291cd320a4334b828fed2a0a3bb49828e0d200a34347028c2d180a2cb45028a4d0e0a2534282886d060a1db4082868cfc0a1633e0284acf40a0f33c0282ccea0a07b398280ece20a00337827f2cda09f8b35027d4cd009f1b33027b6cc809ea3310279acbe09e2b2e8277ccb609dbb2c8275ecae09d432a02742ca409ccb2802724c9c09c5b2602708c9409be323826eac8a09b7321826cec8209afb1f826b0c7a09a8b1d02694c7009a1b1b02678c68099a3190265ac6009933170263ec58098c31482622c4e098531282606c46097db10825e8c3e0976b0e825ccc36096fb0c025b0c2c0968b0a02594c240961b0802578c1c095ab060255cc140953b0402540c0c094cb0202524c020945aff82508bfa093f2fd824eebf209382fb824d2bea09312f9824b6be2092a2f78249cbda0923af582480bd2091caf382464bca09162f18244abc2090f2ef8242ebba0908aed82414bb20901aeb823fabaa08fb2e9823deba208f4ae7823c4b9a08ee2e5823aab9208e72e382390b8a08e0ae182376b8208da2df8235cb7a08d3add82342b7208cd2dc02328b6c08c6ada0230eb6408c0ad8022f4b5c08ba2d6022dab5408b3ad4022c2b4c08adad2822a8b4608a72d082290b3e08a0ace82276b36089aacc8225eb300894acb02246b28088e2c90222cb2008882c782214b1a08822c5821fcb12087c2c3821e4b0c08762c2021ccb0408702c0021b4afe086aabe8219eaf60864abc82186af0085eabb0216eae808592b982158ae208532b782142adc084dab60212aad408482b482114ace0842ab2820feac8083b2b1020d8ac008312af820aeaba0826aae02086ab4081caac8205eaae0812aaa82036aa80808aa90200eaa207feaa781fe6a9c07f4aa601fbea9607eaaa481f96a9007e0aa301f6ea8a07d6aa201f46a8407ccaa081f20a8007c3a9f81efca7c07baa9e81ed8a7807b1a9e01eb4a76 Kq Kq
private theorem nv5C:Done19 115:=
 nad4 115 39 0x3048f5c0c0e3d603028f520c063d383008f480bfe3d102fe8f400bf63ce82fc8f360bee3cc02fa8f2c0be63c982f88f220bde3c782f68f180bd63c502f48f0e0bce3c282f28f060bc63c002f08efc0bbe3bd82ee8ef20bb63bb82ec8ee80bae3b902ea8ee00ba63b682e88ed60b9e3b402e68ecc0b963b202e48ec20b8e3af82e28eb80b863ad02e08eb00b7e3aa82deaea60b76ba882dcae9c0b6eba602daae920b66ba382d8ae8a0b5eba102d6ae800b5739f02d4ce760b4f39c82d2ce6e0b4739a02d0ce640b3f39782cece5a0b37b9582ccee500b2fb9302caee480b27b9082c8ee3e0b2038e82c70e340b1838c02c50e2c0b1038982c32e220b08b8782c12e180b00b8502bf4e100af938282bd4e060af138082bb6dfc0ae9b7e02b96df40ae1b7b82b78dea0ada37982b58de00ad237702b3add80acab7482b1adce0ac337282afcdc60abb37002adedbc0ab3b6e02abedb20aac36b82aa0daa0aa436902a82da00a9cb6702a62d980a9536482a44d8e0a8d36282a26d840a85b6002a08d7c0a7e35e029ead720a76b5b829cad6a0a6f359829acd600a67b570298ed580a6035482970d4e0a58b5282952d460a5135002934d3c0a4934e02916d340a4234b828f8d2a0a3ab49828dad220a33347828bcd180a2bb450289ed100a2434302880d060a1cb4082864cfe0a1533e82846cf60a0db3c02828cec0a06b3a0280ace409ff337827eecda09f7b35827d0cd209f0b33827b2cca09e933102796cc009e1b2f02778cb809dab2d0275ccae09d332a8273eca609cc32882722c9e09c4b2682704c9409bdb24026e8c8c09b6322026cac8409af320026aec7a09a831d82692c7209a0b1b82674c6a0999b1982658c620992b178263cc58098bb1502620c500984b1302604c48097db11025e8c40097630f025cac38096f30c825aec2e096830a82594c260961b0882578c1e095ab068255cc160953b0482540c0e094cb0282524c060945b0082508bfe093eafe824eebf609382fc024d2bec09312fa024b6be4092aaf80249cbdc0923af602480bd4091d2f402466bcc09162f20244abc4090faf002430bbc0908aee02416bb409022ec023fcbac08fbaea023e0ba408f52e8823c6b9e08eeae6823acb9608e82e482392b8e08e1ae282378b8608db2e08235eb7e08d4ade82344b7608ce2dc8232cb7008c7adb02312b6808c1ad9022f8b6008bb2d7022e0b5808b4ad5022c6b5208aead3822aeb4a08a8ad182294b4208a22cf8227cb3c089c2ce02264b3408962cc0224cb2c08902ca82234b26088a2c88221cb1e08842c682204b18087e2c5021ecb1008782c3021d4b0a08722c1821beb02086cac0021a6afc0866abe02190af608612bc82178aee085baba82162ae80855ab90214cae208502b782136ada084a2b602112ad4083fab4020eaace0835ab2820c2ac8082bab102098ac208212af82070abc08172ae02048ab4080d2ac82020aae08032ab01ff8aaa07f92a981fd0aa407ef2a801fa8a9e07e52a681f80a9807dbaa581f5ca9407d2aa481f38a9007c9aa401f14a8e Kq Kq
private theorem nv5D:Done19 116:=
 nad4 116 39 0x3090f740c203dc03070f6a0c183d983050f600c103d703030f580c083d483010f4e0c003d202ff0f440bf83d002fd0f3a0bf03cd82fb0f300be83cb02f90f280be03c882f70f1e0bd83c602f50f140bd03c402f30f0a0bc83c182f10f000bc03bf02ef0ef80bb83bc82ed0eee0bb03ba02eb0ee40ba83b802e90eda0ba03b582e70ed00b983b302e50ec80b903b082e30ebe0b883ae82e12eb40b80bac02df2eaa0b78ba982dd2ea20b70ba702db2e980b68ba502d92e8e0b60ba282d74e840b593a002d54e7c0b5139d82d34e720b4939b82d14e680b41b9902cf6e600b39b9682cd6e560b31b9482cb6e4c0b2a39202c98e440b2238f82c78e3a0b1a38d02c5ae300b12b8b02c3ae260b0ab8882c1ae1e0b0338602bfce140afb38402bdce0c0af3b8182bbee020aebb7f82b9edf80ae437d02b80df00adc37a82b62de60ad4b7882b42ddc0acd37602b24dd40ac537382b04dca0abdb7182ae6dc20ab636f02ac8db80aae36d02aaadae0aa6b6a82a8ada60a9f36882a6cd9c0a9736602a4ed940a8fb6382a30d8a0a8836182a10d820a80b5f029f2d780a7935d029d4d700a71b5a829b6d660a6a35882998d5c0a62b560297ad540a5b3540295cd4a0a53b518293ed420a4c34f82920d380a44b4d02902d300a3d34b028e4d280a35b48828c6d1e0a2e346828aad160a26b440288cd0c0a1f3420286ed040a1834002850cfa0a10b3d82832cf20a0933b82816cea0a01b39027f8ce009fab37027dacd809f3335027becce09ec332827a0cc609e4b3082784cbe09dd32e82766cb409d632c0274acac09ceb2a0272cca409c7b2802710c9a09c0b25826f4c9209b9323826d6c8a09b2321826bac8209ab31f0269ec7809a431d02680c70099cb1b02664c680995b1902648c60098eb168262cc560987b1482610c4e0980b12825f4c460979b10825d8c3e0972b0e825bcc36096bb0c825a0c2c0964b0a02584c24095db0802568c1c09573060254ec14095030402532c0c094930202516c040942300024fcbfc093bafe024e0bf40934afc024c6bec092e2fa024aabe409272f802490bdc0920af602474bd4091a2f40245abcc09132f202440bc4090caf002424bbc09062ee0240abb408ffaec023f0bac08f92ea023d6ba408f2ae8023bcb9c08ec2e6023a2b9608e5ae482388b8e08df2e282370b8608d8ae082356b7e08d2ade8233cb7608cc2dd02324b7008c5adb0230ab6808bfad9022f2b6008b92d7022d8b5a08b32d5822c0b5208ad2d3822a8b4a08a72d18228eb4408a0ad002276b3c089aace0225eb360894acc82246b2e088f2ca82230b2808892c902218b2008832c702200b1a087d2c5821eab120877ac3821d2b0c0871ac2021bcb04086c2c0821a4afe0866abe8218eaf808612bd02178af2085babb82162aea0853aba0213aae40849ab882112ade083f2b6820e8ad808352b5020c0ad2082b2b382098acc0820ab20206eac60816ab082046ac0080caaf0201eaba0802aad81ff6ab407f8aac01fceaae07ef2ab01faaaaa07e62aa81f86aa807dd2a981f62aa4 Kq Kq
private theorem nv5E:Done19 117:=
 nad4 117 39 0x30daf8c0c323e2030b8f820c2a3df83098f7a0c223dd03078f700c1a3da83058f660c123d803038f5c0c0a3d603018f520c023d382ff8f480bfa3d102fd8f400bf23ce82fb8f360bea3cc02f98f2c0be23ca02f78f220bda3c782f58f180bd23c502f38f100bca3c282f18f060bc23c002ef8efc0bba3be02ed8ef20bb23bb82eb8ee80baa3b902e98ee00ba23b682e78ed60b9a3b482e58ecc0b923b202e3aec20b8abaf82e1aeba0b82bad02dfaeb00b7abab02ddaea60b72ba882dbae9c0b6aba602d9ce940b633a382d7ce8a0b5b3a182d5ce800b5339f02d3ce780b4bb9c82d1ee6e0b43b9a02cfee640b3bb9802cdee5a0b3439582cc0e520b2c39302ca0e480b2439102c82e3e0b1cb8e82c62e360b14b8c02c42e2c0b0d38a02c24e220b0538782c04e1a0afdb8502be6e100af5b8302bc6e060aee38082ba8dfe0ae637e82b8adf40adeb7c02b6adec0ad737982b4cde20acf37782b2cdd80ac7b7502b0edd00ac037282af0dc60ab837082ad2dbe0ab0b6e02ab2db40aa936c02a94daa0aa136982a76da20a99b6782a58d980a9236502a3ad900a8ab6302a1ad860a83360829fcd7e0a7bb5e829ded740a7435c029c0d6c0a6cb59829a2d620a6535782984d5a0a5db5502966d500a5635302948d480a4eb510292ad3e0a4734e8290cd360a3fb4c828eed2c0a3834a028d2d240a30b48028b4d1c0a2934582896d120a2234382878d0a0a1ab410285cd000a1333f0283ecf80a0c33d02820cee0a04b3a82804ce609fd338827e6cde09f6336827c8cd409eeb34027acccc09e7b320278ecc409e033002772cba09d932d82756cb209d1b2b82738caa09cab298271cca009c3b2702700c9809bc325026e2c9009b5323026c6c8809ae321026aac7e09a731e8268ec7609a031c82672c6e0998b1a82654c660991b1882638c5e098ab160261cc540983b1402600c4c097cb12025e4c440976310025cac3c096f30e025aec34096830c02592c2c096130a02576c24095a3080255cc1a0953b0582540c12094cb0382524c0a09463018250ac02093f2ff824eebfa0938afd824d4bf20931afb824b8bea092b2f98249ebe209242f782484bda091daf58246abd209172f38244ebca0910af202434bc4090a2f00241abbc0903aee02400bb408fd2ec023e6bac08f6aea023ccba408f02e8023b4b9c08e9ae60239ab9608e32e482380b8e08dd2e282366b8608d6ae08234eb7e08d0ade82334b7808ca2dd0231cb7008c42db02304b6808be2d9022eab6208b7ad7822d2b5a08b1ad5822bab5208abad4022a2b4c08a5ad20228ab44089fad082272b3e0899ace8225cb3608942cd02244b30088e2cb0222cb2808882c982216b220882ac7821feb1c087d2c6021e8b1408772c4821d2b0e0871ac2821bcb08086c2c1021a6b020866abf8218aafa085dabe02162af408532bc82138aee08492ba82110ae8083eab9020e6ae20834ab7820beadc082aab602096ad608202b48206cad008162b302044aca080c2b20201cac40802ab081ff8ac207f9ab001fd4abe07f0aaf01fb0aba Kq Kq
theorem noX5:nac3 113 117:=(nac3.extend (nac3.extend nv5A.seed nv5B.seed) (nac3.extend nv5C.seed (nac3.extend nv5D.seed nv5E.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5F:Done19 118:=
 nad4 118 40 0xc48be903112fa00c40be7030f2f960c38be4830d0f8c0c303e2030b0f820c283df83090f7a0c203dd03070f700c183da83050f660c103d883030f5c0c083d603010f520c003d382ff0f480bf83d102fd0f400bf03ce82fb0f360be83cc02f90f2c0be03ca02f70f220bd83c782f50f180bd03c502f30f100bc83c282f10f060bc03c002ef0efc0bb83be02ed0ef20bb03bb82eb0eea0ba83b902e90ee00ba03b682e72ed60b98bb482e52ecc0b90bb202e32ec40b88baf82e12eba0b80bad02df2eb00b78bab02dd2ea60b713a882db4e9e0b693a602d94e940b613a402d74e8a0b593a182d56e800b51b9f02d36e780b49b9c82d16e6e0b41b9a82cf8e640b3a39802cd8e5c0b3239582cb8e520b2ab9382c9ae480b22b9102c7ae400b1b38e82c5ce360b1338c82c3ce2c0b0b38a02c1ee240b03b8782bfee1a0afc38582be0e100af438302bc0e080aecb8082ba2dfe0ae4b7e82b84df60add37c02b64dec0ad5b7a02b46de20acdb7782b28dda0ac637502b08dd00abeb7302aeadc80ab6b7082accdbe0aaf36e82aaedb40aa7b6c02a8edac0aa036a02a70da20a98b6782a52d9a0a90b6582a34d900a8936302a16d880a81b61029f8d7e0a7a35e829dad760a72b5c829bcd6c0a6b35a0299ed640a63b5802980d5a0a5c35582962d520a54b5382944d480a4db5102926d400a4634f02908d360a3eb4c828ead2e0a3734a828ced260a2fb48028b0d1c0a28b4602892d140a2134402874d0a0a19b4182858d020a1233f8283acfa0a0b33d0281ecf00a03b3b02800ce809fcb39027e2ce009f5336827c6cd609ee334827aacce09e6b328278ccc609dfb3002770cbc09d8b2e02752cb409d132c02736cac09ca32a0271aca209c3327826fec9a09bbb25826e0c9209b4b23826c4c8a09adb21826a8c8009a6b1f0268cc78099fb1d02670c700998b1b02654c680991b1902638c60098ab170261cc580983b1482600c4e097cb12825e4c460975b10825cac3e096f30e825aec36096830c82592c2e096130a82576c26095ab088255cc1e0953b0682540c16094d30482526c0e09463028250ac06093fb00824f0bfe0938afe824d6bf609322fc824babee092bafa824a0be609252f882486bde091e2f68246cbd60917af482452bce09112f282438bc6090aaf08241ebc009042ef02404bb808fe2ed023eabb008f7aeb023d0ba808f12e9023b8ba008eaae70239eb9a08e4ae582386b9208de2e38236cb8a08d82e182354b8408d22e00233ab7c08cbade02322b7408c5adc0230ab6e08bfada822f2b6608b9ad8822dab5e08b3ad7022c2b5808adad5022aab5008a7ad382292b4a08a1ad18227cb44089c2d002264b3c08962ce0224eb360890acc82236b2e088aacb02220b2808852c90220ab22087fac7821f4b1a087a2c6021deb140874ac4821c6b0e086cac28219cb0808622c102174b020857abf8214aafc084dabe02122af608432bc820f8af008392bb020d0aea082f2b9820a8ae40824ab80207eade081b2b70205aada0811ab602034ad60808ab502010ad2 Kq Kq
private theorem nv5G:Done19 119:=
 nad4 119 40 0xc5abef8315afb80c52bed0313afae0c4abea8311afa40c42be8030faf9c0c3abe5830daf920c32be3030b8f880c2a3e083098f7e0c223de83078f740c1a3dc03058f6a0c123d983038f620c0a3d703018f580c023d482ff8f4e0bfa3d282fd8f440bf23d002fb8f3a0bea3cd82f98f320be23cb02f78f280bda3c882f58f1e0bd23c682f38f140bca3c402f18f0a0bc23c182ef8f020bba3bf02ed8ef80bb23bc82eb8eee0baabba82e9aee40ba2bb802e7aedc0b9abb582e5aed20b92bb302e3aec80b8abb102e1aebe0b82bae82dfceb60b7b3ac02ddceac0b733a982dbcea20b6b3a782d9ce980b63ba502d7ee900b5bba282d5ee860b53ba082d3ee7c0b4c39e02d20e740b4439b82d00e6a0b3c39982ce0e600b34b9702cc2e580b2cb9482ca2e4e0b2539282c84e440b1d39002c64e3c0b15b8d82c46e320b0db8b82c26e280b0638902c08e200afe38682be8e160af6b8482bcae0c0aeeb8202bace040ae738002b8cdfa0adfb7d82b6edf20ad7b7b02b50de80ad037902b30dde0ac8b7682b12dd60ac137482af4dcc0ab937202ad6dc40ab1b6f82ab8dba0aaa36d82a98db20aa2b6b02a7ada80a9b36902a5cda00a93b6682a3ed960a8bb6482a20d8e0a8436202a02d840a7cb60029e4d7c0a7535d829c6d720a6db5b829a8d6a0a66b590298ad600a5f3570296cd580a57b548294ed4e0a5035282930d460a48b5082914d3c0a4134e028f6d340a3a34c028d8d2c0a32b49828bad220a2b3478289ed1a0a23b4582880d100a1cb4302862d080a1534102846d000a0e33e82828cf60a06b3c8280ccee09ffb3a827eece609f8338027d2cdc09f1336027b6cd409e9b3402798ccc09e2b320277ccc209dbb2f82760cba09d432d82742cb209cd32b82726caa09c63290270aca009bf327026eec9809b8325026d2c9009b1323026b6c8809a9b2102698c8009a2b1e8267ec76099c31c82662c6e099531a82646c66098e3188262ac5e09873168260ec560980314825f2c4e0979312825d8c460972b10825bcc3e096bb0e025a0c340964b0c02586c2c095e30a0256ac24095730802550c1c0950b0602534c14094a3040251ac0c094330202500c04093cb00024e4bfc09362fe824cabf6092fafc824b0bee09292fa82496be609222f88247cbde091baf682462bd60915af482448bce090f2f28242ebc60908af082416bc009022ef023fcbb808fbaed023e2bb008f5aeb023caba808ef2e9023b0ba208e92e782398b9a08e32e58237eb9208dcae382366b8c08d6ae20234eb8408d0ae002336b7c08caade8231eb7608c4adc82306b6e08beadb022eeb6808b8ad9022d6b6008b2ad7822beb5a08ad2d5822a8b5208a72d402290b4c08a12d20227ab46089bad082262b3e08962cf0224cb380890acd02236b32088b2cb82220b2c0885aca0220ab2408802c8821ecb1e08762c7021c4b18086bac50219ab120861ac382172b0c08572c202148b06084d2c082120b000842abf020f6afa0838abd820ceaf4082eabc820a8af00825abb82084aec081c2bb0205eaea Kq Kq
private theorem nv5I:Done19 120:=
 nad4 120 40 0xc6d3f5831a4fd00c653f303184fc60c5cbf083162fbe0c54bee03142fb40c4cbeb83122faa0c44be903102fa00c3cbe7030e2f960c34be4830c2f8c0c2cbe2030a2f840c243df83080f7a0c1c3dd03060f700c143da83040f660c0c3d883020f5c0c043d603000f520bfc3d382fe0f4a0bf43d102fc0f400bec3ce82fa0f360be43cc82f80f2c0bdc3ca02f60f220bd43c782f40f1a0bcc3c502f20f100bc43c302f02f060bbcbc082ee2efc0bb4bbe02ec2ef40bacbbb82ea2eea0ba4bb902e82ee00b9cbb702e62ed60b94bb482e44ece0b8d3b202e24ec40b853b002e04eba0b7d3ad82de4eb00b753ab02dc6ea80b6dba882da6e9e0b65ba682d86e940b5dba402d66e8c0b563a182d48e820b4e39f82d28e780b4639d02d0ae700b3eb9a82ceae660b36b9882ccce5c0b2f39602cace540b2739382c8ce4a0b1fb9182c6ee400b17b8f02c50e380b1038c82c30e2e0b0838a82c12e240b00b8802bf2e1c0af938582bd4e120af138382bb6e0a0ae9b8102b96e000ae237f02b78df60ada37c82b5adee0ad2b7a02b3ade40acb37802b1cddc0ac337582afedd20abbb7382ae0dca0ab437102ac2dc00aacb6f02aa2db60aa536c82a84dae0a9db6a82a66da40a9636802a48d9c0a8eb6602a2ad920a8736382a0cd8a0a7fb61829eed800a7835f029d0d780a70b5d029b2d6e0a6935a82994d660a61b5882978d5e0a5a3560295ad540a52b540293cd4c0a4bb520291ed420a4434f82900d3a0a3cb4d828e4d300a3534b028c6d280a2e349028a8d200a26b470288cd160a1fb448286ed0e0a1834282852d060a1134002834cfc0a09b3e02818cf40a02b3c027facec09fb33a027dece209f4337827c2cda09ecb35827a4cd209e5b3382788cca09deb310276ccc009d7b2f02750cb809d032d02732cb009c932b02716ca809c2328826fac9e09bb326826dec9609b4324826c2c8e09ad322826a6c8609a63208268ac7e099f31e8266ec76099831c02654c6c0991b1a02638c64098ab180261cc5c0983b1602600c54097d314025e6c4c0976312025cac44096f310025b0c3c0968b0e02594c340961b0c0257ac2c095b30a0255ec240954b0802544c1c094db060252ac1409473040250ec0c0940b02024f4c04093a300024dabfc0933afe024c0bf4092d2fc024a6bee0926afa8248cbe609202f882472bde0919af68245abd609132f482440bce090d2f282426bc80906af10240ebc009002ef023f4bb808fa2ed023dcbb008f3aeb823c2baa08edae9823aaba208e7ae782392b9a08e1ae60237ab9408dbae402362b8c08d5ae28234ab8608cfae082332b7e08c9ade8231ab7808c3add02302b7008bdadb822eab6a08b82d9822d4b6208b22d8022bcb5c08acad6022a6b5608a6ad482290b4e08a12d30227ab48089bad102264b4208962cf8224eb3c0890ace02238b34088a2cc82214b2e08802cb021eab280875ac9821c0b22086b2c802198b1c08612c68216eb160856ac502146b10084c2c38211eb0a0842ac2020f8b0808392c1820d2b0408302c0820aeb00 Kq Kq
private theorem nv5J:Done19 121:=
 nad4 121 41 0x31fcfee0c7b3fa831dcfe40c733f8031bcfda0c6b3f58319cfd00c633f30317cfc80c5abf08315afbe0c52bee0313afb40c4abeb8311afaa0c42be9830fafa00c3abe7030daf960c32be4830baf8c0c2abe20309af840c22bdf8307af7a0c1abdd0305af700c123db03038f660c0a3d883018f5c0c023d602ff8f540bfa3d382fd8f4a0bf23d102fb8f400bea3cf02f98f360be2bcc82f7af2c0bdabca02f5af240bd2bc782f3af1a0bcabc502f1af100bc2bc302efaf060bbabc082edaefe0bb2bbe02ebaef40baabbb82e9aeea0ba2bb982e7cee00b9b3b702e5ced80b933b482e3cece0b8b3b202e1cec40b833b002dfeeba0b7bbad82ddeeb20b73bab02dbeea80b6bba902da0e9e0b643a682d80e960b5c3a402d60e8c0b543a202d42e820b4cb9f82d22e7a0b44b9d02d02e700b3d39b02ce4e660b3539882cc4e5e0b2db9602ca6e540b25b9402c86e4a0b1e39182c68e420b1638f02c4ae380b0eb8d02c2ae2e0b06b8a82c0ce260aff38802bece1c0af7b8602bcee140aefb8382bb0e0a0ae838182b90e000ae0b7f02b72df80ad937d02b54dee0ad137a82b36de60ac9b7802b18ddc0ac237602af8dd40abab7382adadca0ab337182abcdc20aabb6f02a9edb80aa3b6d02a80db00a9c36a82a62da60a94b6882a44d9e0a8d36602a26d940a85b6402a08d8c0a7eb61829ead820a7735f829ccd7a0a6fb5d029aed700a6835b02992d680a60b5902974d5e0a5935682956d560a5235482938d4c0a4ab520291cd440a43350028fed3c0a3c34d828e0d320a34b4b828c4d2a0a2d349828a6d220a2634702888d180a1eb450286cd100a17b4302850d080a1034082832cfe0a0933e82816cf60a01b3c827f8cee09fab3a827dcce409f3b38027c0cdc09ecb36027a2cd409e533402786ccc09de3318276acc209d732f8274ecba09d032d82732cb209c932b82716caa09c2329826faca209bb327026dec9809b4325026c2c9009ad323026a6c8809a63210268ac80099f31f0266ec780998b1d02654c700991b1b02638c68098ab190261cc60098431702602c58097d315025e6c500976b13025ccc48096fb11025b0c40096930f02596c38096230d0257cc30095bb0b02560c28095530902546c20094eb070252cc18094830502512c100941303024f8c08093ab01024dec000934aff024c4bf8092e2fd024aabf00927afb82490bea09212f982478be2091aaf78245ebda0914af582444bd2090e2f40242cbcc09082f202414bc40901af0023fabbc08fbaee823e2bb608f5aec823cabae08efaea823b2ba808e9ae902398ba008e32e702382b9808ddae58236ab9208d7ae382352b8a08d1ae20233ab8408cbae002322b7e08c62de8230cb7608c02dc822f4b7008baadb022deb6808b52d9822c8b6208af2d7822b2b5c08a9ad60229cb5608a42d482286b4e089ead302270b4808992d182250b42088eacf82226b3c0884ace021fcb36087a2cc821d2b30086facb021aab2a08652c982180b24085b2c88215ab2008522c782134b1c0848ac682110b18 Kq Kq
private theorem nv5K:Done19 122:=
 nad4 122 41 0x32470060c8dc0083226ffc0c85bfe03206ff20c7d3fb831e4fea0c753f9031c4fe00c6d3f6831a4fd60c653f403184fcc0c5d3f203164fc20c54bef83142fb80c4cbed03122fae0c44bea83102fa60c3cbe8030e2f9c0c34be5830c2f920c2cbe3830a2f880c24be103082f7e0c1cbde83062f760c14bdc03042f6c0c0cbd983022f620c04bd703002f580bfcbd502fe2f4e0bf4bd282fc2f460becbd002fa2f3c0be4bcd82f82f320bdcbcb82f62f280bd4bc902f42f1e0bccbc682f22f160bc4bc402f02f0c0bbcbc182ee2f020bb53bf82ec4ef80bad3bd02ea4ef00ba53ba82e84ee60b9d3b882e64edc0b953b602e46ed20b8dbb382e26eca0b85bb102e06ec00b7dbaf02de6eb60b763ac82dc8eae0b6e3aa02da8ea40b663a802d88e9a0b5eba582d6ae920b56ba302d4ae880b4eba102d2ce7e0b4739e82d0ce760b3f39c02ceee6c0b37b9a02ccee620b2fb9782cb0e5a0b2839502c90e500b20b9302c72e460b18b9082c52e3e0b1138e02c34e340b0938c02c16e2c0b01b8982bf6e220afa38782bd8e180af238502bbae100aeab8282b9ae060ae338082b7cdfe0adbb7e02b5edf40ad3b7c02b40dea0acc37982b22de20ac4b7782b04dd80abd37502ae4dd00ab5b7302ac6dc60aae37082aa8dbe0aa6b6e82a8adb40a9f36c02a6cdac0a97b6a02a4eda20a9036782a30d9a0a88b6582a12d900a81363029f6d880a79b61029d8d800a7235e829bad760a6b35c8299cd6e0a63b5a0297ed640a5c35802962d5c0a54b5602944d520a4db5382926d4a0a463518290ad420a3eb4f828ecd380a37b4d028d0d300a3034b028b2d280a2934882894d1e0a21b4682878d160a1ab448285cd0e0a133428283ed040a0c34002822cfc0a0533e02806cf409fdb3c027e8cec09f6b39827ccce209efb37827b0cda09e8b3582794cd209e1b3382778cca09dab318275ccc009d3b2f02740cb809ccb2d02724cb009c5b2b02708ca809beb29026ecca009b7b27026d0c9809b0b25026b4c9009a9b2282698c8609a33208267ec7e099c31e82662c76099531c82646c6e098eb1a8262cc660987b1882610c5e0981316825f6c56097a314825dcc4e0973b12825c0c46096d310825a6c3e096630e8258cc36095fb0c82570c2e095930a82556c260952b090253cc20094c30702522c180945b0502508c10093f303024eec080938b01024d6c0009322ff024bcbf8092c2fd824a2bf20925afb8248abea091f2f982470be209192f782458bdc0912af60243ebd4090caf402426bcc0906af20240ebc60900af0823f6bbe08fa2ee823dcbb608f42ed023c4bb008ee2eb023aeba808e8ae982396ba208e2ae78237eb9a08dcae602366b9408d72e402350b8e08d12e282338b8608cbae082322b8008c5adf0230cb7808c02dd822f4b7208baadc022deb6c08b52da022c8b6608afad8822b4b6008aa2d70229eb5808a32d582276b520898ad40224cb4c088e2d282222b460883ad1021fab4008792cf821d0b3a086f2ce021aab360865acd02184b32085cacc8215eb30 Kq Kq
theorem noX6:nac3 118 122:=(nac3.extend (nac3.extend nv5F.seed nv5G.seed) (nac3.extend nv5I.seed (nac3.extend nv5J.seed nv5K.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5L:Done19 123:=
 nad4 123 42 0xca44080328101a0c9bc058325f0100c93c030323f0060c8bc008321effc0c83bfe031feff40c7bbfb831dcfea0c733f9031bcfe00c6b3f68319cfd60c633f48317cfcc0c5b3f20315cfc20c533ef8313cfb80c4b3ed0311afb00c42bea830fafa60c3abe8030daf9c0c32be6030baf920c2abe38309af880c22be10307af7e0c1abde8305af760c12bdc0303af6c0c0abd98301af620c02bd782ffaf580bfabd502fdaf4e0bf2bd282fbaf460beabd002f9af3c0be2bce02f7af320bdabcb82f5af280bd2bc902f3cf200bcb3c682f1cf160bc33c402efcf0c0bbb3c202edcf020bb33bf82ebcefa0bab3bd02e9cef00ba3bbb02e7eee60b9bbb882e5eedc0b93bb602e3eed40b8bbb382e20eca0b843b182e00ec00b7c3af02de0eb80b743ac82dc2eae0b6cbaa82da2ea40b64ba802d82e9c0b5d3a582d64e920b553a382d44e880b4d3a102d26e800b45b9e82d06e760b3db9c82ce8e6c0b3639a02cc8e640b2eb9782caae5a0b26b9582c8ae500b1f39302c6ce480b1739082c4ee3e0b0fb8e82c2ee360b0838c02c10e2c0b0038a02bf2e220af8b8782bd2e1a0af138582bb4e100ae9b8302b96e080ae1b8082b78dfe0ada37e82b5adf60ad2b7c02b3adec0acb37a02b1cde40ac3b7782afedda0abc37582ae0dd20ab4b7302ac2dc80aad37102aa4dc00aa5b6e82a86db60a9e36c82a68dae0a96b6a02a4ada40a8f36802a2cd9c0a87b6582a10d920a80363829f2d8a0a78b61829d4d800a71b5f029b6d780a6a35d02998d700a62b5a8297cd660a5b3588295ed5e0a5435682940d540a4cb5402924d4c0a45b5202906d440a3e34f828ead3a0a3734d828ccd320a2fb4b828b0d2a0a28b4902892d200a2134702876d180a1a3450285ad100a133430283cd060a0bb4082820cfe0a04b3e82804cf609fdb3c827e8cee09f6b3a827ccce409efb38027aecdc09e833602792cd409e133402776ccc09da3320275acc409d33300273ecbc09ccb2d82724cb209c5b2b82708caa09beb29826ecca209b7b27826d0c9a09b0b25826b4c9209aa3238269ac8a09a33218267ec82099c31f82664c7a0995b1d82648c72098eb1b8262ec6a098831982612c620981b17825f8c5a097ab15825dec520974313825c2c4a096db11825a8c42096730f8258ec3a0960b0d82574c32095a30b8255ac2a0953b0982540c24094d30802526c1c0946b060250ec140940304024f4c0c093a302024dac040933b00024c2bfe092d2fe824a8bf609272fc82490bee0920afa82476be8091aaf90245ebe00914af702446bd8090eaf50242ebd209082f382414bca09022f1823fcbc408fcaf0023e6bbc08f6aee023cebb608f0aec823b6bae08eaaea8239eba808e52e902388ba008df2e782370b9a08d9ae58235ab9408d3ae402344b8c08ce2e28232eb8608c8ae082318b8008c32df02302b7808bdadd822ecb7208b82dc022d6b6c08b22da822b2b6608a7ad882288b60089d2d70225eb5a0892ad582234b5408882d48220eb50087ead3821e6b4c08752d2821c2b48 Kq Kq
private theorem nv5M:Done19 124:=
 nad4 124 43 0x32db0380cb240c832b902e0caa40a032990240ca24080327901a0c9a405832570100c91c03032370060c89c0083216ffe0c81bfe031f6ff40c79bfb831d6fea0c713f9031b4fe00c693f703194fd60c613f483174fcc0c593f203154fc20c513ef83134fba0c493ed03114fb00c413ea830f4fa60c393e8030d4f9c0c30be6030b2f920c28be383092f880c20be103072f800c18bde83052f760c10bdc03032f6c0c08bda03012f620c00bd782ff2f580bf8bd502fd4f500bf13d282fb4f460be93d082f94f3c0be13ce02f74f320bd93cb82f54f2a0bd13c902f34f200bc93c682f14f160bc13c482ef4f0c0bb9bc202ed6f040bb1bbf82eb6efa0ba9bbd82e96ef00ba1bbb02e76ee60b9a3b882e58ede0b923b602e38ed40b8a3b402e18eca0b82bb182dfaec20b7abaf02ddaeb80b72bad02dbaeae0b6b3aa82d9cea60b633a802d7ce9c0b5bba602d5ee920b53ba382d3ee8a0b4c3a102d20e800b4439f02d00e760b3cb9c82ce2e6e0b34b9a02cc2e640b2d39802ca4e5a0b2539582c86e520b1db9382c66e480b1639102c48e400b0e38e82c2ae360b06b8c82c0ae2e0aff38a02bece240af7b8802bcee1a0aefb8582bb0e120ae838382b92e080ae0b8102b72e000ad937e82b54df60ad1b7c82b36dee0aca37a02b18de40ac2b7802afaddc0abb37582adcdd20ab3b7382abedca0aac37102aa0dc00aa4b6f02a82db80a9d36d02a64dae0a95b6a82a48da60a8e36882a2ad9c0a86b6602a0cd940a7f364029eed8c0a78361829d0d820a70b5f829b4d7a0a6935d82996d700a6235b02978d680a5ab590295cd600a533568293ed560a4c35482922d4e0a44b5282904d460a3db50028e8d3c0a36b4e028cad340a2f34c028aed2c0a2834a02892d220a20b4782874d1a0a19b4582858d120a12b438283cd0a0a0bb4102820d000a0433f02802cf809fd33d027e6cf009f633b027cace809ef339027aece009e833682792cd609e133482776cce09da3328275acc609d3b3082740cbe09ccb2e82724cb609c5b2c82708cae09beb2a826ecca609b8328826d2c9e09b1326826b6c9409aa3240269cc8c09a3b2202680c84099cb2002666c7c099631e0264ac74098fb1c02630c6c0988b1a02616c660982318825fac5e097bb16825e0c560975314825c6c4e096eb12825acc46096831082592c3e0961b0e82578c36095b30c8255ec2e0954b0a82546c28094e3090252cc200947b0702512c180941b05024fac10093b303024e0c0a0935301824c8c02092eaff824aebfa0928afd82496bf40922afc0247ebec091cafa02466be40916af88244ebde0910af682436bd6090aaf50241ebd00904af302406bc808feaf1823eebc208f8aef823d8bba08f32ee023c0bb408ed2ec023aabae08e7aea82392ba608e22e90237cba008dc2e702366b9a08d6ae582350b9208d12e40233ab8c08cbae282324b8608c6ae08230eb8008c0adf022eeb7a08b62dd822c4b7408abadc0229ab6e08a12da82270b680897ad98224ab64088e2d882224b60 Kq Kq
private theorem nv5N:Done19 125:=
 nad4 125 44 0xcc8c140331304c0cc0c11832f30420cb8c0f032d30380cb040c832b102e0ca840a832910240ca04080327101a0c98405832510100c8fc030322f0080c87c008320effe0c7fbfe031eeff40c77bfb831cefea0c6fbf9831aefe00c673f70318cfd60c5f3f48316cfcc0c573f20314cfc40c4f3ef8312cfba0c473ed0310cfb00c3f3ea830ecfa60c373e8830ccf9c0c2f3e6030acf920c273e38308cf8a0c1f3e10306cf800c173de8304cf760c0f3dc8302cf6c0c073da0300cf620bff3d782fecf5a0bf73d502fccf500bef3d302facf460be73d082f8cf3c0bdf3ce02f6cf340bd73cb82f4ef2a0bcfbc902f2ef200bc7bc702f0ef160bbfbc482eeef0e0bb7bc202ecef040bb03c002eb0efa0ba83bd82e90ef00ba03bb02e70ee80b983b882e52ede0b90bb682e32ed40b88bb402e12ecc0b80bb182df4ec20b793af82dd4eb80b713ad02db6eb00b69baa82d96ea60b61ba882d76e9c0b5a3a602d58e940b523a382d38e8a0b4aba182d1ae800b42b9f02cfce780b3b39c82cdce6e0b3339a82cbee660b2bb9802c9ee5c0b2439602c80e520b1c39382c62e4a0b14b9102c42e400b0d38f02c24e380b05b8c82c06e2e0afdb8a82be8e260af638802bcae1c0aeeb8602baae120ae738382b8ce0a0adfb8182b6ee000ad837f02b50df80ad0b7d02b32dee0ac937a82b14de60ac1b7882af6ddc0aba37602ad8dd40ab2b7402abadca0aab37182a9cdc20aa3b6f82a7edba0a9c36d02a62db00a94b6b02a44da80a8d36882a26d9e0a8636682a08d960a7eb64829ecd8c0a77362029ced840a70360029b0d7c0a68b5d82994d720a6135b82976d6a0a5a3598295ad620a52b570293cd580a4bb5502920d500a4435302902d480a3d350828e6d3e0a3634e828c8d360a2eb4c828acd2e0a27b4a82890d240a20b4802874d1c0a19b4602856d140a123440283ad0c0a0b3420281ed040a0433f82802cfa09fd33d827e6cf209f633b827cacea09ef339827aece209e833782792cda09e133582776cd209dab338275ccc809d3b3102740cc009ccb2f02724cb809c5b2d0270acb009bf32b026eeca809b8329026d2ca009b1b27026b8c9809aab250269ec9009a432302682c88099d32102668c800996b1f0264ec78099031d02632c700989b1b02618c680983319025fec60097cb17825e4c5a0976315825cac52096fb13825b0c4a096931182596c420962b0f8257ec3a095c30d82564c320955b0c0254ac2c094fb0a02532c24094930802518c1c094330602500c16093cb04824e6c0e0936b02824cec060930b01024b6c00092aaff0249ebf80924afd02486bf2091eafb8246ebea0918af982456be40912af80243ebdc090caf602426bd609072f482410bce09012f2823f8bc808fb2f1023e2bc008f5aef823cabba08f02ed823b4bb408eaaec0239ebac08e52ea82388ba608dfae902372ba008da2e70235cb9a08d4ae582348b9408cf2e40232ab8e08c52e282300b8808baae1022d6b8208b0adf822aeb7e08a72df02288b7a Kq Kq
private theorem nv5O:Done19 126:=
 nad4 126 45 0x336d06a0cd74190334d0600ccf4168332d0560cc6c140330b04c0cbec11832eb0420cb6c0f032cb0380caec0d032a902e0ca640a832890240c9e4080326901a0c96405832490120c8e403032290080c85c0083206ffe0c7dbfe031e6ff40c75bfc031c6fea0c6dbf9831a6fe00c65bf703186fd60c5dbf483166fce0c55bf203144fc40c4d3ef83124fba0c453ed03104fb00c3d3eb030e4fa60c353e8830c4f9c0c2d3e6030a4f940c253e383084f8a0c1d3e103064f800c153df03044f760c0d3dc83024f6c0c053da03004f640bfd3d782fe6f5a0bf5bd582fc6f500bedbd302fa6f460be5bd082f86f3e0bddbce02f66f340bd5bcc02f46f2a0bcdbc982f26f200bc63c702f08f180bbe3c482ee8f0e0bb63c282ec8f040bae3c002eaaefc0ba6bbd82e8aef20b9ebbb02e6aee80b96bb902e4cede0b8f3b682e2ced60b873b402e0cecc0b7fbb202deeec20b77baf82dceeba0b6fbad02db0eb00b683ab02d90ea60b603a882d72e9e0b58ba602d52e940b50ba402d34e8c0b493a182d14e820b41b9f82cf6e780b39b9d02cd8e700b3239a82cb8e660b2ab9882c9ae5e0b22b9602c7ce540b1b39402c5ce4a0b13b9182c3ee420b0bb8f02c20e380b0438d02c02e300afcb8a82be4e260af538882bc4e1e0aedb8602ba6e140ae638402b88e0c0adeb8182b6ae020ad737f82b4cdfa0acfb7d02b2edf00ac837b02b10de80ac0b7882af2dde0ab937682ad4dd60ab1b7402ab6dcc0aaa37202a9adc40aa2b7002a7cdba0a9b36d82a5edb20a9436b82a40daa0a8cb6902a24da00a8536702a06d980a7e365029e8d8e0a76b62829ccd860a6f360829aed7e0a6835e02992d740a60b5c02974d6c0a59b5a02958d640a523578293ad5a0a4b3558291ed520a4435382900d4a0a3cb51828e4d400a35b4f028c8d380a2eb4d028acd300a27b4b0288ed280a2034902872d1e0a1934682856d160a123448283ad0e0a0b3428281ed060a0434082802cfe09fd33e827e6cf609f633c027cacec09ef33a027aece409e8b3802794cdc09e1b3602778cd409dab340275cccc09d3b3202742cc409cd33002726cbc09c632e0270acb409bfb2c026f0cac09b8b2a026d6ca409b2328026bac9c09ab326026a0c9409a4b2402686c8c099e3220266ac840997b2002650c7c099131e02636c74098ab1c0261cc6c098431a02602c64097db18025e8c5e0977316825cec560970b14825b6c4e096a3128259cc46096431082582c3e095db0f0256ac38095730d02550c30095130b02538c28094b3098251ec220944b0782506c1a093eb05824eec120938b04024d6c0c0932b02024bec04092cb00824a6bfe0926afe8248ebf60920afd02476bf0091aafb02460be809152f982448be2090f2f782430bdc0909af60241abd40903af482404bce08fe2f2823eebc808f8af1023d6bc008f32ef823c0bba08edaed823acbb408e82ec02396bae08e2aea82380ba808ddae902366ba208d42e78233cb9a08c9ae602312b9608c02e5022ecb92 Kq Kq
private theorem nv5P:Done19 127:=
 nad4 127 46 0xcedc20833a707c0ce5c1e033870740cddc1b8336506a0cd5419033450600ccd416833250560cc54140330304c0cbcc11832e30420cb4c0f832c30380cacc0d032a302e0ca4c0a832810240c9c4080326101c0c94405832410120c8c403032210080c8440083200ffe0c7c3fe831deff40c73bfc031befea0c6bbf98319efe00c63bf70317efd80c5bbf48315efce0c53bf20313efc40c4bbf00311efba0c43bed830fefb00c3bbeb030defa60c33be8830bef9e0c2bbe60309ef940c23be38307ef8a0c1bbe18305ef800c13bdf0303ef780c0bbdc8301ef6e0c03bda02ffef640bfbbd802fdef5a0bf3bd582fbef500bebbd302f9ef480be43d082f80f3e0bdc3ce82f60f340bd43cc02f40f2a0bcc3c982f20f220bc43c702f02f180bbcbc502ee2f0e0bb4bc282ec2f060bacbc002ea2efc0ba53be02e84ef20b9d3bb82e64eea0b953b902e46ee00b8dbb702e26ed60b85bb482e06ece0b7e3b202de8ec40b763b002dc8eba0b6ebad82daaeb20b66bab02d8aea80b5f3a902d6ce9e0b573a682d4ee960b4fba402d2ee8c0b47ba202d10e820b4039f82cf0e7a0b38b9d82cd2e700b30b9b02cb4e680b2939882c94e5e0b21b9682c76e560b1a39402c58e4c0b1239202c3ae420b0ab8f82c1ce3a0b0338d82bfee300afbb8b02bdee280af438902bc0e1e0aecb8682ba2e160ae538482b84e0c0addb8202b66e040ad638002b48dfa0aceb7d82b2adf20ac737b82b0cde80abfb7902af0de00ab837702ad2dd60ab0b7482ab4dce0aa9b7282a96dc60aa237002a78dbc0a9ab6e02a5cdb40a9336c02a3edaa0a8c36982a20da20a84b6782a04d9a0a7d365029e6d900a76363029cad880a6eb61029acd800a67b5e82990d760a6035c82972d6e0a5935a82956d660a5235882938d5c0a4ab560291cd540a43b5402900d4c0a3cb52028e4d440a35b4f828c6d3a0a2e34d828aad320a2734b8288ed2a0a2034982872d220a1934782856d1a0a123450283ad100a0b3430281ed080a0434102802d0009fd33f027e6cf809f6b3d027cccf009efb3b027b0ce809e8b3902794ce009e1b370277acd809db3350275ecd009d433302742cc809cdb3082728cbe09c6b2e8270ecb609c032c826f2cb009b9b2b026d8ca809b2b29026beca009ac327026a2c9809a5b2502688c90099f3230266ec880998b2102654c80099231f0263ac78098bb1d02620c70098531b02606c6a097eb19825eec620978317825d4c5a0972315825bac52096bb13825a2c4a0965b1202588c44095f31002570c3c095930e02558c340952b0c8253ec2e094cb0a82526c260946b088250ec200940b07024f6c18093ab05024dec120934b03824c6c0a092eb01824aec04092930002498bfc09232fe02480bf6091d2fc8246abee0917afb02452be809122f90243cbe2090c2f782426bda0906af602410bd409012f4823fabce08fbaf2823e4bc808f6af1023cebc208f12ef823babba08ebaee023a2bb408e32ec82378bb008d92eb82350bac Kq Kq
theorem noX7:nac3 123 127:=(nac3.extend (nac3.extend nv5L.seed nv5M.seed) (nac3.extend nv5N.seed (nac3.extend nv5O.seed nv5P.seed)))
end Aster71.Layers
end
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5Q:Done19 128:=
 nad4 128 47 0x340109a0cfc425833e10900cf4423033c10860cebc208339f07e0ce3c1e0337f0740cdbc1b8335f06a0cd34190333d0600ccb4168331d0560cc3414832fd04c0cbb412032db0420cb2c0f832bb0380caac0d0329b02e0ca2c0a8327b0260c9ac080325901c0c92405832390120c8a403032190080c82401031f8ffe0c7a3fe831d8ff40c723fc031b8fea0c6a3f983198fe20c61bf703176fd80c59bf483156fce0c51bf283136fc40c49bf003116fba0c41bed830f6fb20c39beb030d6fa80c31be8830b6f9e0c29be683096f940c21be403076f8a0c19be183056f820c11bdf03038f780c0a3dc83018f6e0c023da82ff8f640bfa3d802fd8f5c0bf23d582fb8f520bea3d302f98f480be23d102f78f3e0bdabce82f5af360bd2bcc02f3af2c0bcabc982f1af220bc2bc782efcf180bbb3c502edcf100bb33c282ebcf060bab3c082e9eefc0ba3bbe02e7eef40b9bbbb82e5eeea0b943b982e40ee00b8c3b702e20ed80b843b482e02ece0b7cbb282de2ec40b74bb002dc4ebc0b6d3ad82da4eb20b653ab82d86ea80b5dba902d66ea00b563a702d48e960b4e3a482d2ae8e0b46ba202d0ae840b3f3a002cece7a0b3739d82ccee720b2fb9b82caee680b2839902c90e600b20b9682c72e560b18b9482c54e4e0b1139202c36e440b09b9002c18e3c0b0238d82bf8e320afab8b82bdae2a0af338902bbce200aebb8702b9ee180ae438482b80e0e0adcb8282b62e060ad538002b46dfc0acdb7e02b28df40ac637b82b0adea0abeb7982aecde20ab7b7782acedd80ab037502ab0dd00aa8b7302a94dc80aa137082a76dbe0a9a36e82a58db60a92b6c82a3cdac0a8b36a02a1eda40a8436802a02d9c0a7cb66029e4d920a75b63829c8d8a0a6e361829aad820a6735f8298ed780a6035d02972d700a58b5b02954d680a51b5902938d600a4ab568291cd560a43b54828fed4e0a3c352828e2d460a35350828c6d3e0a2e34e828aad340a2734c0288ed2c0a2034a02872d240a1934802856d1c0a123460283ad140a0b34402820d0c0a04b4202804d0409fdb40027e8cfa09f6b3d827cccf209efb3b827b2cea09e933982796ce209e23378277ccda09dbb3582760cd209d4b3382746cca09ce3318272acc209c7b2f82710cba09c0b2d826f6cb209ba32b826dacaa09b3b29826c0ca209ad328026a6c9c09a6b260268cc9409a032402672c8c0999b2202658c84099332002640c7c098cb1e02626c74098631c8260cc6e098031a825f4c660979b18825dac5e0973b16825c0c58096d315025a8c50096731302590c48096131102578c42095ab0f8255ec3a0954b0d82546c32094eb0c0252ec2c0948b0a02516c240942b0882500c1e093d306824e8c160937305024d0c100931303024bac0a092bb01824a2c020925aff8248cbfc09202fe02474bf6091aafc8245ebee09152fb02448be8090faf902432be2090a2f78241cbdc0904af602408bd408ff2f4823f2bce08fa2f3023debc808f2af1823b6bc4 Kq Kq
private theorem nv5R:Done19 129:=
 nad4 129 48 0xd12c2d0343b0ae0d0ac2a8341b0a40d02c28033f909a0cfa425833d90900cf2423033b90880cea4208339707e0ce1c1e033770740cd9c1b8335706a0cd1c19033350600cc9417033150560cc1414832f504c0cb9412032d50420cb140f832b30380ca8c0d032930300ca0c0a832730260c98c080325301c0c90c05832330120c88c03832110080c80401031f0ffe0c783fe831d0ff40c703fc031b0fec0c683f983190fe20c603f703170fd80c583f503150fce0c503f283130fc40c483f003110fbc0c403ed830f0fb20c383eb030d0fa80c303e9030b0f9e0c283e683090f940c203e403070f8c0c183e183050f820c103df03030f780c083dd03010f6e0c003da82ff2f660bf8bd802fd2f5c0bf0bd582fb2f520be8bd382f92f480be0bd102f72f400bd93ce82f54f360bd13cc82f34f2c0bc93ca02f14f240bc13c782ef6f1a0bb9bc502ed6f100bb1bc302eb6f060ba9bc082e98efe0ba23be02e78ef40b9a3bc02e5aeea0b92bb982e3aee20b8abb702e1aed80b833b502dfcece0b7b3b282ddeec60b73bb082dbeebc0b6bbae02da0eb40b643ab82d80eaa0b5cba982d62ea00b54ba702d44e980b4d3a482d24e8e0b45ba282d06e860b3dba002ce8e7c0b3639e02cc8e720b2eb9b82caae6a0b2739982c8ce600b1f39702c6ee580b17b9502c50e4e0b1039282c32e460b08b9082c14e3c0b0138e02bf6e340af9b8c02bd8e2a0af238982bbae220aeab8782b9ce180ae338502b7ee100adbb8302b60e060ad438082b42dfe0acd37e82b24df60ac5b7c02b06dec0abe37a02aeade40ab6b7782accdda0aafb7582aaedd20aa837382a92dc80aa0b7102a74dc00a99b6f02a56db80a9236d02a3adae0a8b36a82a1cda60a83b6882a00d9e0a7cb66829e2d940a75364029c6d8c0a6e362029aad840a66b600298cd7c0a5fb5d82970d720a58b5b82954d6a0a51b5982938d620a4ab578291ad5a0a43355028fed500a3c353028e2d480a35351028c6d400a2e34f028aad380a2734d0288ed300a2034b02872d280a19b4882858d1e0a12b468283cd160a0bb4482820d0e0a04b4282804d0609fe340827eacfe09f733e827cecf609f033c827b4cee09e9b3a82798ce609e2b388277ecde09dc33682762cd609d5b3482748cce09ceb328272ecc609c833082714cbe09c1b2e826f8cb609bb32c826decae09b4b2a826c4ca809ae329026aaca009a7b2702692c9809a132502678c90099ab230265ec880994b2102644c80098e31f8262cc7a0987b1d82612c720981b1b825fac6a097bb19825e0c640975318025c8c5c096f316025b0c54096931482598c4e096331282580c46095d31082568c40095730f02550c38095130d02538c32094b30b82520c2a09453098250ac24093fb08024f2c1c0939b06824dcc160934304824c4c10092eb03024aec080928b0182498c0209232ff82482bfc091dafe0246cbf609182fc82456bee09132fb02440be8090daf98242cbe209082f80241abde Kq Kq
private theorem nv5T:Done19 130:=
 nad4 130 49 0x34970cc0d21432034750c20d1942f834550b80d1142d034330ae0d08c2a834130a40d00c28033f309c0cf8425833d10920cf0423033b10880ce84208339107e0cdfc1e0336f0740cd7c1b8334f06a0ccfc198332f0600cc7c170330d0560cbf414832ed04c0cb7412032cd0440caf40f832ad03a0ca740d0328d0300c9ec0a8326b0260c96c088324b01c0c8ec060322b0120c86c038320b0080c7ec01031eb0000c76bfe831caff60c6ebfc031aafec0c66bf98318afe20c5ebf783168fd80c563f503148fce0c4e3f283128fc60c463f003108fbc0c3e3ed830eafb20c36beb830cafa80c2ebe9030aafa00c26be68308af960c1ebe40306af8c0c16be20304af820c0ebdf8302af780c06bdd0300af700bfebda82feaf660bf73d882fccf5c0bef3d602facf540be73d382f8cf4a0bdf3d102f6cf400bd7bcf02f4ef360bcfbcc82f2ef2e0bc7bca02f0ef240bc03c802ef0f1a0bb83c582ed0f120bb03c302eb2f080ba8bc102e92efe0ba0bbe82e72ef60b993bc02e54eec0b913ba02e34ee20b89bb782e16eda0b81bb502df6ed00b7a3b302dd8ec60b723b082dbaebe0b6abae02d9aeb40b633ac02d7ceac0b5b3a982d5eea20b53ba782d3ee980b4c3a502d20e900b443a302d02e860b3cba082ce4e7e0b3539e02cc4e740b2db9c02ca6e6c0b2639982c88e620b1e39782c6ae5a0b16b9502c4ce500b0f39302c2ee480b07b9082c10e3e0b0038e82bf2e360af8b8c02bd4e2c0af138a02bb6e240ae9b8782b98e1a0ae2b8582b7ae120adb38302b5ce080ad3b8102b40e000acc37f02b22df60ac4b7c82b04dee0abdb7a82ae6de60ab637802acaddc0aaeb7602aacdd40aa7b7402a8edcc0aa037182a72dc20a9936f82a54dba0a91b6d82a38db20a8ab6b02a1cda80a83369029feda00a7c367029e2d980a75364829c4d8e0a6db62829a8d860a66b608298cd7e0a5fb5e82970d760a58b5c02954d6c0a51b5a02936d640a4a3580291ad5c0a43356028fed540a3c354028e2d4c0a35352028c6d420a2eb4f828acd3a0a27b4d82890d320a20b4b82874d2a0a19b4982858d220a12b478283ed1a0a0c34582822d120a0534382806d0a09feb41827ecd0209f7b3f827d0cfa09f133d827b6cf209ea33b8279ccea09e3b3982780ce209dd33782766cda09d63358274ccd209cfb3382732cca09c933182718cc209c2b2f826fecba09bc32d826e4cb209b5b2c026cacac09af32a026b0ca409a932802696c9c09a2b260267ec94099c32402664c8e09963228264ac86098fb2082632c7e0989b1e8261ac76098331d02600c70097d31b025e8c680977319025d0c620971317825b8c5a096b315825a0c54096531402588c4c095f31202570c4609593108255ac3e0953b0e82542c38094db0d0252ac30094830b82514c2a0942309824fec24093cb08024e6c1c0937306824d0c160931b04824bac10092c303024a4c0a0926b0182490c0209213000247abfc091c2fe82466bf6 Kq Kq
private theorem nv5U:Done19 131:=
 nad4 131 50 0xd38439834d10e00d2fc37034af0d60d27c348348f0cc0d1fc320346d0c20d1742f8344d0b80d0f42d0342d0b00d06c2a8340b0a60cfec28033eb09c0cf6c25833cb0920cee423033a90880ce64208338907e0cde41e833690740cd5c1c0334706a0ccdc19833270600cc5c17033070560cbdc14832e704e0cb5412032c50440cad40f832a503a0ca540d032850300c9d40b032650260c954088324501c0c8d406032250120c84c038320300a0c7cc01031e30000c74bfe831c2ff60c6cbfc831a2fec0c64bfa03182fe20c5cbf783162fda0c54bf503142fd00c4cbf283122fc60c44bf083102fbc0c3cbee030e2fb20c34beb830c2faa0c2cbe9030a2fa00c24be683084f960c1d3e483064f8c0c153e203044f840c0d3df83024f7a0c053dd03004f700bfd3db02fe4f660bf5bd882fc6f5e0bedbd602fa6f540be5bd402f86f4a0bddbd182f68f420bd63cf02f48f380bce3cc82f28f2e0bc63ca82f0af240bbebc802eeaf1c0bb6bc582ecaf120baf3c382eacf080ba73c102e8cf000b9fbbe82e6eef60b97bbc82e4eeec0b903ba02e30ee40b883b802e10eda0b80bb582df2ed20b78bb302dd4ec80b713b102db4ebe0b69bae82d96eb60b61bac82d78eac0b5a3aa02d58ea40b52ba782d3ae9a0b4aba582d1ce920b433a302cfee880b3bba102cdee7e0b3439e82cc0e760b2cb9c82ca2e6c0b2539a02c84e640b1db9802c66e5a0b1639582c48e520b0eb9382c2ae480b0739102c0ce400affb8f02beee360af838c82bd0e2e0af0b8a82bb2e260ae938802b96e1c0ae1b8602b78e140ada38382b5ae0a0ad338182b3ce020acbb7f82b20df80ac437d02b02df00abd37b02ae4de80ab5b7882ac8dde0aae37682aaadd60aa737482a8edce0a9fb7202a70dc40a98b7002a54dbc0a91b6e02a36db40a8a36c02a1adaa0a83369829feda20a7c367829e0d9a0a74b65829c4d920a6db63029a8d880a66b610298cd800a5fb5f02970d780a58b5d02954d700a51b5b02938d680a4ab588291cd5e0a43b5682900d560a3cb54828e4d4e0a35b52828c8d460a2eb50828acd3e0a27b4e82890d360a2134c82876d2e0a1a34a8285ad260a1334882840d1e0a0cb4682824d160a05b448280ad0e09ff342827eed0609f8340827d4cfe09f1b3e827b8cf609eb33c8279ecee09e4b3a82784ce609ddb388276acde09d733682750cd609d0b3482736cce09ca3328271ccc609c433082702cbe09bdb2f026e8cb809b732d026d0cb009b0b2b026b6ca809aab290269cca009a432782684c9a099e3258266ac920997b2382652c8a0991b218263ac84098bb2002620c7c098531e02608c74097f31c825f0c6e097931a825d8c660973319025c0c60096db17025aac580967b1582592c520961b138257ac4c095c31202564c4409563100254cc3e0950b0e82536c36094b30d02520c30094530b0250ac2a093fb09824f4c24093a308024dec1c0935306824c8c16092fb05024b2c10 Kq Kq
private theorem nv5V:Done19 132:=
 nad4 132 51 0x352b0fe0d46c3e8350b0f40d3ec3c034e90ea0d36439834c90e00d2e437034a70d60d25c34834870cc0d1dc32034670c40d1542f834450ba0d0d42d034250b00d0542a834030a60cfcc28033e309c0cf4c25833c30920cecc23833a10880ce44210338107e0cdc41e833610740cd441c0334106a0ccc4198331f0620cc3c17032ff0580cbbc14832df04e0cb3c12032bf0440cabc100329f03a0ca3c0d8327d0300c9b40b0325d0260c934088323d01e0c8b4060321d0140c83403831fd00a0c7b401831dd0000c733ff031bcff60c6b3fc8319cfec0c633fa0317cfe40c5b3f78315cfda0c533f50313cfd00c4b3f30311cfc60c433f0830fcfbe0c3b3ee030dcfb40c333eb830bcfaa0c2b3e98309cfa00c233e70307cf960c1bbe48305ef8e0c13be20303ef840c0bbe00301ef7a0c03bdd82ffef720bfbbdb02fdef680bf43d882fc0f5e0bec3d682fa0f540be43d402f80f4c0bdcbd182f62f420bd4bcf82f42f380bccbcd02f22f300bc53ca82f04f260bbd3c882ee4f1c0bb5bc602ec6f140badbc382ea6f0a0ba5bc182e88f000b9e3bf02e68ef80b96bbc82e4aeee0b8ebba82e2aee40b873b802e0cedc0b7f3b602deeed20b77bb382dceeca0b703b102db0ec00b683af02d92eb60b60bac82d72eae0b593aa82d54ea40b51ba802d36e9c0b49ba602d18e920b423a382cfae8a0b3aba102cdce800b3339f02cbce780b2bb9c82c9ee6e0b2439a82c80e660b1cb9802c62e5c0b1539602c44e540b0db9382c26e4a0b0639182c0ae420afeb8f82bece380af738d02bcee300aefb8b02bb0e260ae8b8882b92e1e0ae138682b76e160ad9b8402b58e0c0ad2b8202b3ae040acb38002b1edfa0ac3b7d82b00df20abcb7b82ae2dea0ab537982ac6de00aae37702aa8dd80aa6b7502a8cdd00a9fb7302a70dc60a9837082a52dbe0a9136e82a36db60a8a36c82a1adae0a82b6a829fcda40a7bb68029e0d9c0a74b66029c4d940a6db64029a8d8c0a66b620298cd840a5fb5f82970d7a0a58b5d82954d720a51b5b82938d6a0a4ab598291cd620a43b5782900d5a0a3cb55828e4d520a36353828cad4a0a2f351028aed400a2834f02892d380a21b4d02878d300a1ab4b0285cd280a1434902842d200a0d34702826d180a06b450280cd1009ffb43027f2d0809f9341027d8d0009f2b3f827bccfa09ec33d827a2cf209e5b3b82788cea09df3398276ece209d8b3782754cda09d23358273acd209cbb3382722cca09c533202708cc409bf330026eecbc09b8b2e026d6cb409b232c026bccac09ac32a826a4ca609a63288268ac9e099fb2682672c980999b250265ac900993b2302642c88098db218262ac820987b1f82612c7a0981b1d825fac74097bb1c025e2c6c0975b1a825cac660970318825b4c5e096a3170259cc580964b1502586c52095eb1382570c4a09593120255ac440953b1002542c3e094e30e8252cc380948b0d02518c30094330b82502c2a Kq Kq
theorem noX8:nac3 128 132:=(nac3.extend (nac3.extend nv5Q.seed nv5R.seed) (nac3.extend nv5T.seed (nac3.extend nv5U.seed nv5V.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv5W:Done19 133:=
 nad4 133 52 0xd5dc46035651120d55443835451080d4d441035230fe0d44c3e835030f40d3cc3c034e10ea0d34439834c10e00d2c437034a10d80d23c348347f0ce0d1bc320345f0c40d13c2f8343d0ba0d0b42d0341d0b00d0342a833fd0a60cfb428833db09c0cf2c26033bb0920ceac238339b0880ce2c210337b07e0cda41e833590760cd241c0333906c0cca419833190620cc2417032f90580cba415032d704e0cb1c12832b70440ca9c100329703a0ca1c0d832770320c99c0b032570280c91c088323701e0c89c06032170140c81c04031f700a0c79c01831d70000c71bff031b6ff80c69bfc83196fee0c61bfa03176fe40c59bf803156fda0c51bf583136fd00c49bf303116fc80c41bf0830f6fbe0c39bee830d6fb40c31bec030b6faa0c29be983096fa20c21be703076f980c1a3e503058f8e0c123e283038f840c0a3e003018f7c0c023dd82ff8f720bfa3db82fdaf680bf2bd902fbaf600beabd682f9af560be2bd482f7cf4c0bdb3d202f5cf420bd33cf82f3cf3a0bcbbcd02f1ef300bc3bcb02efef260bbc3c882ee0f1e0bb43c682ec0f140bacbc402ea2f0c0ba4bc182e82f020b9d3bf82e64ef80b953bd02e44ef00b8dbba82e26ee60b85bb882e08edc0b7e3b602de8ed40b76bb402dcaeca0b6f3b182dacec20b673af02d8eeb80b5fbad02d6eeb00b583aa82d50ea60b50ba882d32e9e0b493a602d14e940b413a402cf6e8a0b39ba182cd8e820b3239f82cbae780b2ab9d02c9ce700b2339b02c7ee680b1bb9882c60e5e0b1439682c42e560b0cb9402c24e4c0b05b9202c06e440afe38f82be8e3a0af6b8d82bcce320aef38b82baee280ae838902b90e200ae0b8702b74e180ad938482b56e0e0ad238282b38e060acab8082b1cdfe0ac337e02afedf40abc37c02ae2dec0ab4b7a02ac4de40aadb7782aa8dda0aa6b7582a8cdd20a9f37382a6edca0a9837182a52dc00a9136f02a36db80a8a36d02a18db00a82b6b029fcda80a7bb69029e0da00a74b66829c4d960a6db64829a8d8e0a66b628298cd860a5fb6082970d7e0a58b5e82954d760a51b5c82938d6e0a4b35a0291ed640a4435802902d5c0a3d356028e6d540a36354028ccd4c0a2fb52028b0d440a28b5002896d3c0a2234e0287ad340a1b34c02860d2c0a14b4a02844d240a0e3480282ad1c0a0734602810d140a00b44027f6d0c09fa342027dcd0409f3b40827c2cfe09ed33e827a8cf609e6b3c8278ecee09e033a82774ce609d9b388275acde09d3b3682740cd809cd33502728cd009c6b330270ecc809c0b31026f6cc009ba32f826dccba09b432d826c4cb209ae32b826accaa09a7b2a02692ca409a1b280267ac9c099bb2602662c960995b248264ac8e098fb2282632c88098a3210261cc80098431f02604c7a097e31d825ecc720978b1c025d6c6c0972b1a025c0c66096d318825a8c5e0967b1702592c5809623150257cc52095cb1382566c4a095731202550c44 Kq Kq
private theorem nv5X:Done19 134:=
 nad4 134 53 0x35c11300d6c44b035a11260d63c488357f11c0d5bc460355f1120d534438353d1080d4b4410351d0fe0d42c3e834fb0f60d3ac3c034db0ec0d32439834b90e20d2a437034990d80d22434834790ce0d19c32034570c40d11c2f834370ba0d09c2d834150b00d0142b033f50a60cf9428833d509c0cf1426033b50920ce8c238339308a0ce0c21033730800cd8c1e833530760cd0c1c0333306c0cc841a033110620cc0417832f10580cb8415032d104e0cb0412832b10460ca84100329103c0ca040d832710320c9840b032510280c904090322f01e0c87c068320f0140c7fc04031ef00c0c77c01831cf0020c6fbff031aeff80c67bfd0318efee0c5fbfa8316efe40c57bf80314efdc0c503f583130fd20c483f303110fc80c403f1030f0fbe0c383ee830d0fb60c303ec030b0fac0c283e983090fa20c203e783072f980c18be503052f900c10be283032f860c08be083012f7c0c00bde02ff4f720bf93db82fd4f6a0bf13d902fb4f600be93d702f96f560be1bd482f76f4e0bd9bd202f56f440bd23d002f38f3a0bca3cd82f18f320bc2bcb02efaf280bbabc902edaf1e0bb33c682ebcf160bab3c402e9cf0c0ba3bc202e7ef040b9bbbf82e60efa0b943bd82e40ef00b8cbbb02e22ee80b84bb882e04ede0b7d3b682de4ed60b75bb402dc6ecc0b6dbb202da8ec20b663af82d8aeba0b5ebad82d6ceb00b573ab02d4cea80b4fba902d2ee9e0b483a682d10e960b40ba482cf2e8c0b393a202cd4e840b31ba002cb6e7a0b2a39d82c98e720b22b9b82c7ae680b1b39902c5ce600b13b9702c40e580b0c39482c22e4e0b04b9282c04e460afdb9002be6e3c0af638e02bcae340aeeb8c02bace2a0ae7b8982b8ee220ae038782b72e1a0ad8b8582b54e100ad1b8302b38e080aca38102b1ae000ac337f02afedf60abbb7c82ae0dee0ab4b7a82ac4de60aadb7882aa8dde0aa637602a8add40a9f37402a6edcc0a9837202a52dc40a9137002a36dbc0a8a36d82a1adb20a82b6b829fcdaa0a7bb69829e0da20a74b67829c4d9a0a6db65829aad920a673638298ed8a0a6036102972d800a5935f02956d780a5235d0293ad700a4b35b02920d680a44b5902904d600a3db57028e8d580a37355028ced500a30353028b2d480a29b5102898d400a22b4f0287ed380a1c34d02862d300a15b4b02848d280a0f3490282ed200a0834702814d180a01b45027fad1009fb343827e0d0a09f4b41827c6d0209eeb3f827accfa09e833d82792cf209e1b3b8277acea09db33a02760ce409d533802746cdc09ceb360272ecd409c8b3402716cce09c2332826fccc609bc330826e4cbe09b632e826cccb809b032d026b4cb009aa32b0269ccaa09a432982684ca2099e3278266cc9c099832602654c9409923240263ec8e098cb2282626c860986b2102610c80098131f025f8c7a097bb1d825e2c720975b1c025ccc6c097031a025b6c66096ab18825a0c5e Kq Kq
private theorem nv5Y:Done19 135:=
 nad4 135 54 0xd83452835fb1440d7ac50035db13a0d7244d835b91300d6a44b035991260d61c488357711c0d59c46035571140d51c438353510a0d49441035151000d4143e834f30f60d38c3c034d30ec0d30c39834b30e20d28437034910d80d20435034710ce0d18432834510c40d0fc300342f0ba0d07c2d8340f0b00cffc2b033ef0a60cf7428833cd09e0cef426033ad0940ce74238338d08a0cdf4210336d0800cd6c1f0334b0760ccec1c8332b06c0cc6c1a0330b0620cbec17832eb05a0cb6c15032cb0500caec12832ab0460ca64100328903c0c9e40e032690320c9640b832490280c8e409032290200c86406832090160c7e404031e900c0c76402031c90020c6e3ff831a8ff80c663fd03188ff00c5e3fa83168fe60c563f803148fdc0c4e3f60312afd20c46bf38310afca0c3ebf1030eafc00c36bee830cafb60c2ebec830aafac0c26bea0308afa40c1f3e78306cf9a0c173e50304cf900c0f3e30302cf860c073e08300ef7e0bffbde02feef740bf7bdc02fcef6a0befbd982fb0f620be83d702f90f580be03d502f70f4e0bd8bd282f52f460bd0bd002f32f3c0bc93ce02f14f320bc13cb82ef4f2a0bb9bc902ed6f200bb1bc702eb8f160baa3c482e98f0e0ba23c282e7af040b9abc002e5aefc0b933bd82e3cef20b8bbbb82e1eee80b83bb902e00ee00b7c3b702de0ed60b74bb482dc2ece0b6d3b282da4ec40b653b002d86ebc0b5dbad82d68eb20b563ab82d4aeaa0b4eba902d2cea00b473a702d0ee980b3fba482cf0e8e0b383a282cd2e860b30ba082cb4e7c0b2939e02c96e740b21b9c02c78e6a0b1ab9982c5ae620b1339782c3ce5a0b0bb9502c20e500b0439302c02e480afd39102be4e3e0af5b8e82bc8e360aee38c82baae2e0ae738a02b8ce240adfb8802b70e1c0ad8b8602b52e140ad138382b36e0a0aca38182b1ae020ac2b7f82afcdfa0abbb7d82ae0df00ab4b7b02ac4de80aad37902aa6de00aa637702a8add80a9f37502a6edce0a9837282a52dc60a9137082a36dbe0a8a36e82a1adb60a8336c829fedae0a7c36a829e2da40a75368029c6d9c0a6e366029aad940a673640298ed8c0a60b6202974d840a59b6002958d7c0a52b5e0293cd740a4c35c02922d6c0a4535a02906d640a3eb58028ecd5c0a37b56028d0d540a31354028b6d4c0a2a3520289cd440a23b5002882d3c0a1d34e02866d340a16b4c0284cd2c0a1034a02832d240a09b4802818d1c0a03346827fed1609fcb44827e6d0e09f6342827ccd0609f0340827b2cfe09e9b3e8279acf809e333d02780cf009dd33b02768ce809d6b390274ece009d0b3782736cda09cab358271ecd209c433382704ccc09be332026eccc409b8330026d4cbc09b232e826bccb609ac32c826a6cae09a6b2b0268eca809a0b2902676ca2099ab2782660c9a099532582648c94098fb2402632c8c0989b228261cc86098432102604c80097eb1f025eec7a Kq Kq
private theorem nv5Z:Done19 136:=
 nad4 136 55 0x36571620d91c57836371580d894550361514e0d81452835f31440d78c50035d313c0d70c4d835b11320d6844b035911280d604488356f11e0d57c460354f1140d4fc438352f10a0d474410350d1000d3f43e834ed0f60d3743c034cb0ec0d2ec3a034ab0e20d26c378348b0d80d1e435034690ce0d16432834490c40d0e430034290ba0d05c2d834070b20cfdc2b033e70a80cf5c28833c709e0cedc26033a70940ce54240338508a0cdd421833650800cd541f033450760ccd41c8332506e0cc541a033050640cbd417832e305a0cb4c15032c30500cacc13032a30460ca4c108328303c0c9cc0e032630340c94c0b8324302a0c8cc09032230200c84c07032030160c7cc04831e300c0c74c02031c30040c6cbff831a2ffa0c64bfd03182ff00c5cbfb03162fe60c54bf883142fdc0c4d3f603124fd40c453f383104fca0c3d3f1830e4fc00c353ef030c4fb60c2d3ec830a4fae0c25bea03086fa40c1dbe803066f9a0c15be583046f920c0dbe303028f880c063e103008f7e0bfe3de82fe8f760bf63dc02fcaf6c0beebda02faaf620be6bd782f8cf5a0bdf3d502f6cf500bd73d302f4ef460bcfbd082f2ef3e0bc7bce02f10f340bc03cc02ef0f2a0bb83c982ed2f220bb0bc702eb2f180ba93c502e94f100ba13c282e76f060b99bc082e56efc0b923be02e38ef40b8abbc02e1aeea0b82bb982dfcee20b7b3b702ddeed80b73bb502dbeed00b6c3b282da0ec60b64bb082d82ebe0b5d3ae02d64eb40b55bac02d46eac0b4e3a982d28ea20b46ba782d0ae9a0b3f3a502cece900b37ba302ccee880b303a082cb2e7e0b28b9e82c94e760b2139c82c76e6c0b1a39a02c58e640b12b9802c3ae5c0b0b39582c1ee520b03b9382c00e4a0afcb9182be2e400af538f02bc6e380aee38d02ba8e300ae6b8b02b8ce260adfb8882b6ee1e0ad838682b52e160ad138482b36e0e0ac9b8202b18e040ac2b8002afcdfc0abbb7e02ae0df40ab4b7c02ac4dea0aadb7982aa6de20aa637782a8adda0a9f37582a6edd20a9837382a52dca0a9137182a36dc20a8a36f02a1adb80a8336d029fedb00a7cb6b029e4da80a75b69029c8da00a6eb67029acd980a67b6502990d900a6136302976d880a5a3610295ad800a53b5f02940d780a4cb5d02924d700a4635b0290ad680a3f359028f0d600a38b57028d4d580a32355028bad500a2bb53028a0d480a24b5102886d400a1e34f0286cd380a17b4d02852d300a1134b02838d2a0a0b3498281ed220a04b4782804d1a09fe345827ecd1209f7b43827d2d0a09f1b42027bad0409eb340027a0cfc09e533e02788cf409deb3c8276ecee09d8b3a82756ce609d2b388273ece009ccb3702726cd809c6b350270ecd009c0b33826f6cca09bab31826decc209b4b30026c6cbc09af32e026b0cb609a932c82698cae09a3b2a82682ca8099db290266cca0099832782654c9a0992b258263ec94 Kq Kq
private theorem nv50:Done19 137:=
 nad4 137 56 0xda8c5f036911780da045c8367116e0d9845a0364f1640d8fc578362f15a0d874550360d1500d7f452835ed1460d76c50035cb13c0d6ec4d835ab1320d6644b035891280d5e4488356911e0d56446035471140d4dc438352710a0d45c41835071000d3d43f034e50f60d3543c834c50ec0d2d43a034a30e20d24c37834830d80d1cc35034630d00d14c32834410c60d0c430034210bc0d0442d834010b20cfc42b033e10a80cf3c29033bf09e0cebc268339f0940ce3c240337f08a0cdbc218335f0820cd3c1f0333f0780ccbc1c8331d06e0cc341a032fd0640cbb418032dd05a0cb3415832bd0500cab4130329d0480ca34108327d03e0c9b40e0325d0340c9340c0323d02a0c8b4098321d0200c83407031fd0180c7b404831dd00e0c73402031bd0040c6b4000319cffa0c633fd8317cff00c5b3fb0315cfe80c53bf88313efde0c4bbf68311efd40c43bf4030fefca0c3bbf1830defc20c33bef030befb80c2c3ed030a0fae0c243ea83080fa60c1c3e803060f9c0c143e603042f920c0cbe383022f8a0c04be103002f800bfd3de82fe4f760bf53dc82fc4f6c0bed3da02fa6f640be5bd802f86f5a0bddbd582f68f520bd63d302f48f480bcebd102f2af3e0bc6bce82f0af360bbf3cc02eecf2c0bb73ca02ecef220bafbc782eaef1a0ba83c582e90f100ba03c302e72f080b98bc082e54efe0b913be82e34ef60b89bbc02e16eec0b823ba02df8ee40b7a3b782ddaeda0b72bb582dbced20b6b3b302d9eec80b63bb102d80ec00b5c3ae82d62eb60b54bac82d44eae0b4d3aa02d26ea40b45ba802d08e9c0b3e3a582ceae920b373a382ccce8a0b2fba182caee800b2839f02c92e780b20b9d02c74e6e0b19b9a82c56e660b1239882c3ae5e0b0ab9682c1ce540b03b9402bfee4c0afc39202be2e440af538f82bc4e3a0aedb8d82ba8e320ae6b8b82b8ce2a0adf38982b6ee200ad838702b52e180ad138502b36e100ac9b8302b18e080ac2b8082afcdfe0abbb7e82ae0df60ab4b7c82ac4dee0aadb7a82aa8de60aa6b7882a8cdde0a9fb7602a70dd40a98b7402a54dcc0a91b7202a38dc40a8ab7002a1cdbc0a83b6e02a00db40a7cb6c029e6dac0a7636a029cada40a6f368029aed9c0a68b6602994d940a61b6402978d8c0a5b3620295ed840a5436002942d7c0a4db5e02928d740a46b5c0290ed6c0a4035a028f4d640a39b58028d8d5c0a33356028bed540a2cb54028a4d4c0a263520288ad440a1fb5002870d3c0a1934e82858d360a12b4c8283ed2e0a0cb4a82824d260a063488280cd1e09ffb47027f2d1809f9b45027dad1009f3343027c0d0809ed341027a8d0209e733f82790cfa09e133d82778cf209db33c02760cec09d533a02748ce409cf33882730cde09c933682718cd609c333502700cd009bd333026eacc809b7b31826d2cc209b1b2f826bccbc09ac32e026a4cb409a6b2c8268ecae Kq Kq
theorem noY0:nac3 133 137:=(nac3.extend (nac3.extend nv5W.seed nv5X.seed) (nac3.extend nv5Y.seed (nac3.extend nv5Z.seed nv50.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv51:Done19 138:=
 nad4 138 57 0x36ed1960db7464036cd18c0daf461836ab1820da6c5f0368b1780d9e45c8366916e0d9645a036491640d8dc578362715a0d85c55036071500d7d452835e51460d75450035c513c0d6cc4d835a31320d64c4b835831280d5c4490356111e0d54446835411140d4c4440351f10a0d43c41834ff1000d3bc3f034df0f60d3343c834bd0ee0d2b43a0349d0e40d234378347d0da0d1ac350345b0d00d12c328343b0c60d0ac308341b0bc0d02c2e033f90b20cfa42b833d90a80cf2429033b909e0cea426833990960ce24240337908c0cda421833570820cd1c1f033370780cc9c1d0331706e0cc1c1a832f70640cb9c18032d705c0cb1c15832b70520ca9c13032970480ca1c110327703e0c99c0e832570340c91c0c0323702c0c89c09832170220c81c07031f70180c79c05031d700e0c71c02831b70040c69c0003196ffc0c61bfd83176ff20c5a3fb83158fe80c523f903138fde0c4a3f683118fd60c423f4030f8fcc0c3a3f2030dafc20c32bef830bafba0c2abed0309afb00c22beb0307afa60c1b3e88305cf9c0c133e60303cf940c0b3e38301ef8a0c03be182ffef800bfbbdf02fdef780bf43dc82fc0f6e0bec3da82fa0f660be4bd802f82f5c0bdcbd602f64f520bd53d382f44f4a0bcd3d102f26f400bc5bcf02f06f360bbe3cc82ee8f2e0bb63ca82ecaf240baebc802eaaf1c0ba73c582e8cf120b9fbc382e6ef0a0b97bc102e50f000b903bf02e32ef60b88bbc82e12eee0b813ba82df4ee40b79bb802dd6edc0b723b602db8ed20b6abb382d9aeca0b633b182d7cec00b5bbaf02d5eeb80b543ad02d40eb00b4cbaa82d24ea60b453a882d06e9e0b3dba602ce8e940b36ba402ccae8c0b2f3a202cace820b27b9f82c90e7a0b2039d82c72e720b1939b02c56e680b11b9902c38e600b0ab9702c1ae580b0339482bfee4e0afc39282be0e460af4b9082bc4e3e0aedb8e02ba8e340ae638c02b8ae2c0adf38a02b6ee240ad838802b52e1c0ad138582b36e120ac9b8382b18e0a0ac2b8182afce020abbb7f82ae0dfa0ab4b7d82ac4df00aadb7b02aa8de80aa6b7902a8cde00a9fb7702a70dd80a9937502a56dd00a9237302a3adc80a8b37102a1edc00a8436f02a02db80a7db6d029e8db00a76b6b029ccda80a70369029b2da00a6936702996d980a62b650297cd900a5bb6302962d880a5536102946d800a4eb5f0292cd780a4835d02912d700a4135b028f8d680a3ab59028ded600a34357028c4d580a2db55028aad500a27b5302890d4a0a2135182878d420a1ab4f8285ed3a0a14b4d82844d320a0e34b8282cd2c0a07b4a02812d240a01b48027fad1c09fbb46027e2d1609f5344827c8d0e09ef342827b0d0609e934102798d0009e333f02780cf809dd33d82768cf209d733b82752cea09d1b3a0273ace409cbb3802722cdc09c63368270ccd609c0334826f4cd009bab33026decc8 Kq Kq
private theorem nv52:Done19 139:=
 nad4 139 58 0xdce46b837291aa0dc6469037071a00dbdc66836e71960db5464036c518c0dad461836a31820da4c5f036831780d9cc5c8366116e0d9445a036411640d8c4578361f15a0d83c55835ff1500d7bc53035dd1460d73450835bd13c0d6b44e0359b1320d62c4b8357b1280d5ac490355b11e0d52446835391140d4a4440351910c0d42441834f71020d39c3f034d70f80d31c3c834b70ee0d29c3a034950e40d21437834750da0d19435834550d00d11433034350c60d08c30834130bc0d00c2e033f30b40cf8c2b833d30aa0cf0c29033b30a00ce8c26833930960ce04248337108c0cd8422033510820cd041f833310780cc841d033110700cc041a832f10660cb8418032d105c0cb0416032b10520ca8413832910480ca0411032710400c9840e832510360c9040c0323102c0c8840a032110220c80407831f10180c78405031d10100c70402831b10060c6840083192ffc0c60bfe03172ff20c58bfb83152fea0c50bf903132fe00c48bf703112fd60c40bf4830f4fce0c393f2030d4fc40c313f0030b4fba0c293ed83096fb00c21beb03076fa80c19be883056f9e0c123e683038f940c0a3e403018f8c0c023e182ffaf820bfabdf82fdaf780bf2bdd02fbcf700beb3db02f9cf660be3bd882f7ef5e0bdbbd602f5ef540bd43d402f40f4a0bcc3d182f22f420bc4bcf02f02f380bbd3cd02ee4f300bb53ca82ec6f260badbc882ea8f1e0ba63c602e88f140b9ebc402e6af0a0b973c182e4cf020b8fbbf82e2eef80b87bbd02e10ef00b803bb02df2ee60b78bb882dd4ede0b713b682db6ed40b69bb402d98ecc0b62bb202d7aec20b5b3af82d5ceba0b53bad82d3eeb20b4c3ab02d22ea80b44ba902d04ea00b3d3a702ce6e960b363a482cc8e8e0b2eba282cace860b273a002c8ee7c0b2039e02c72e740b18b9c02c54e6a0b11b9982c36e620b0a39782c1ae5a0b0339582bfee520afbb9302be0e480af4b9102bc4e400aedb8f02ba8e380ae638d02b8ae2e0adf38a82b6ee260ad838882b52e1e0ad138682b36e160aca38482b1ae0e0ac338202afee040abc38002ae2dfc0ab537e02ac6df40aae37c02aaadec0aa737a02a8ede40aa037802a72ddc0a99b7602a58dd40a92b7402a3cdcc0a8bb7202a20dc40a8536f82a06dba0a7e36d829eadb20a77b6b829d0daa0a70b69829b6da20a6a3678299ad9c0a63b6602980d940a5cb6402966d8c0a563620294cd840a4fb6002932d7c0a4935e02918d740a42b5c028fed6c0a3c35a028e4d640a35b58028cad5e0a2f356828b0d560a2935482896d4e0a22b528287ed460a1cb5082864d400a1634f0284cd380a1034d02834d300a09b4b0281ad2a0a03b4982802d2209fdb47827ead1a09f7b46027d2d1409f1b44027bad0c09ebb42827a2d0609e5b408278acfe09e033f02774cf809da33d0275ccf009d433b82746cea09ceb398272ece4 Kq Kq
private theorem nv54:Done19 140:=
 nad4 140 59 0x37851c80ddd470837631be0dd4c6e037431b40dcc46c037211aa0dc4469837011a00dbbc67036df1960db3c64836bd18c0dab4620369d1820da345f8367b1780d9ac5d0365b16e0d9245a836391640d8a4580361915a0d81c55835f71500d79c53035d71460d71c50835b513c0d6944e035951340d6144b8357312a0d58c49035531200d50c46835331160d484440351110c0d40441834f11020d3843f034d10f80d2fc3d034af0ee0d27c3a8348f0e40d1fc380346f0da0d17c358344f0d20d0f4330342d0c80d074308340d0be0cff42e033ed0b40cf742b833cd0aa0cef429833ab0a00ce6c270338b0960cdec248336b08e0cd6c220334b0840ccec1f8332b07a0cc6c1d0330b0700cbec1b032eb0660cb6c18832cb05c0caec16032ab0540ca6c138328b04a0c9ec110326b0400c96c0f0324b0360c8ec0c8322b02e0c86c0a0320b0240c7ec07831eb01a0c76c05831cb0100c6f403031ad0060c674008318cffe0c5f3fe0316cff40c573fc0314cfea0c4f3f98312efe20c47bf70310efd80c3fbf5030eefce0c37bf2830cefc40c303f0030b0fbc0c283ed83090fb20c203eb83072fa80c18be903052fa00c10be683032f960c093e483014f8c0c013e202ff4f840bf9be002fd6f7a0bf1bdd82fb8f720bea3db02f98f680be23d902f7af5e0bdabd682f5af560bd33d402f3cf4c0bcb3d202f1ef440bc3bcf82f00f3a0bbc3cd82ee0f300bb4bcb02ec2f280bad3c902ea4f1e0ba53c682e86f160b9dbc482e68f0c0b963c202e4af040b8ebc002e2cefa0b873bd82e0eef20b7fbbb82df0ee80b783b902dd2ee00b70bb702db4ed60b693b482d96ece0b61bb282d78ec60b5abb002d5aebc0b533ae02d3ceb40b4bbab82d20eaa0b443a982d02ea20b3d3a782ce4e9a0b35ba502cc8e900b2e3a302caae880b273a102c8ee7e0b1fb9e82c70e760b18b9c82c54e6e0b1139a82c36e640b0a39802c1ae5c0b0339602bfce540afbb9402be0e4c0af4b9202bc4e420aedb8f82ba8e3a0ae6b8d82b8ce320adf38b82b6ee2a0ad838982b52e220ad138702b36e180aca38502b1ae100ac338302afee080abcb8102ae4e000ab5b7f02ac8df80aaeb7d02aacdf00aa7b7b02a90de80aa0b7902a76de00a9a37682a5add60a9337482a3edce0a8cb7282a24dc60a85b7082a0adbe0a7f36e829eedb60a7836c829d4dae0a71b6a829bada80a6b3690299eda00a64b6702984d980a5e3650296ad900a57b6302950d880a5136102936d800a4ab5f0291cd780a4435d02904d700a3db5b828ead6a0a37359828d0d620a31357828b8d5a0a2ab558289ed540a24b5402886d4c0a1e3520286cd440a1835002854d3e0a1234e8283cd360a0c34c82824d2e0a0634b0280cd280a00349027f4d2009fa347827dcd1a09f4345827c4d1209ee344027aed0c09e8b4202796d0609e2b4082780cfe Kq Kq
private theorem nv55:Done19 141:=
 nad4 141 60 0xdf4478837c11dc0debc760379f1d20de3c738377d1c80ddb4710375d1be0dd2c6e8373b1b40dcac6c037191aa0dc2469836f91a00dba467036d71960db1c64836b718c0da9462036951820da145f836751780d98c5d0365316e0d90c5a836331640d884580361115c0d80455835f11520d77c53035cf1480d6fc50835af13e0d67c4e0358d1340d5f44b8356d12a0d574490354d1200d4ec470352b1160d46c448350b10c0d3ec42034eb1020d3643f834c90f80d2e43d034a90ee0d2643a834890e60d1e438034670dc0d15c35834470d20d0dc33034270c80d05c31034070be0cfdc2e833e70b40cf5c2c033c50aa0ced429833a50a20ce5427033850980cdd4248336508e0cd5422833450840ccd4200332507a0cc541d833050720cbd41b032e50680cb5418832c505e0cad416832a50540ca54140328504a0c9d411832650420c9540f032450380c8d40c8322502e0c8540a832050240c7d408031e701c0c75c05831c70120c6dc03031a70080c65c0103186ffe0c5dbfe83166ff60c563fc03148fec0c4e3fa03128fe20c463f783108fd80c3ebf5030eafd00c36bf2830cafc60c2ebf0830aafbc0c273ee0308cfb40c1f3eb8306cfaa0c17be98304efa00c0fbe70302ef980c083e503010f8e0c003e282ff0f860bf8be002fd2f7c0bf0bde02fb4f720be93db82f94f6a0be1bd902f76f600bd9bd702f58f580bd23d482f38f4e0bcabd282f1af440bc2bd002efcf3c0bbb3ce02edef320bb3bcb82ec0f2a0bac3c982ea0f200ba4bc702e82f180b9d3c502e64f0e0b95bc282e46f060b8e3c082e28efc0b86bbe02e0aef40b7f3bc02deceea0b77bb982dd0ee20b703b782db2ed80b68bb502d94ed00b613b302d76ec80b5a3b082d58ebe0b52bae82d3ceb60b4b3ac82d1eeac0b443aa02d00ea40b3cba802ce4e9c0b35ba602cc6e920b2e3a382caae8a0b26ba182c8ce820b1fb9f82c70e780b18b9d02c52e700b1139b02c36e680b0a39902c1ae600b0339682bfee560afbb9482be0e4e0af4b9282bc4e460aedb9082ba8e3e0ae6b8e82b8ce340adfb8c02b70e2c0ad8b8a02b54e240ad1b8802b38e1c0acab8602b1ce140ac3b8402b00e0c0abd38202ae6e040ab638002acadfc0aaf37d82aaedf20aa837b82a94dea0aa1b7982a78de20a9ab7782a5edda0a9437582a42dd20a8d37382a28dca0a86b7182a0cdc20a8036f829f2dba0a79b6e029d8db40a72b6c029bedac0a6c36a029a4da40a65b680298ad9c0a5f36602970d940a58b6402956d8c0a52b620293cd840a4c36082924d7e0a45b5e8290ad760a3fb5c828f0d6e0a3935a828d8d680a33359028bed600a2cb57028a6d580a26b550288ed520a20b5382876d4a0a1ab518285ed420a14b5002846d3c0a0eb4e0282ed340a08b4c82816d2e0a02b4a827fed2609fcb49027e6d2009f7347027d0d1a Kq Kq
private theorem nv56:Done19 142:=
 nad4 142 61 0x381d1fa0e0347d837fb1f00dfac7b037d91e60df2478837b91dc0dea476037971d20de1c73837771c80dd9471037551be0dd146e837331b40dc8c6c037131aa0dc0469836f11a20db8467036d11980dafc64836af18e0da7c620368f1840d9f45f8366d17a0d9745d0364d1700d8ec5a8362b1660d86c580360b15c0d7e455835e91520d76453035c91480d6e451035a713e0d65c4e835871340d5dc4c0356712a0d55449835451200d4d447035251160d454448350510e0d3cc42034e31040d34c3f834c30fa0d2cc3d034a30f00d24c3a834810e60d1c438834610dc0d14436034410d20d0c433834210c80d04431034010c00cfc42e833e10b60cf3c2c033bf0ac0cebc298339f0a20ce3c278337f0980cdbc250335f08e0cd3c228333f0860ccbc200331f07c0cc3c1d832ff0720cbbc1b832df0680cb3c19032bf05e0cabc168329f0560ca3c140327f04c0c9bc118325f0420c93c0f8323f0380c8c40d032210300c8440a832010260c7c408031e101c0c74406031c10120c6c403831a100a0c64c01031830000c5cbff03162ff60c54bfc83142fee0c4cbfa03124fe40c453f783104fda0c3d3f5830e4fd00c35bf3030c6fc80c2dbf0830a6fbe0c25bee83088fb40c1e3ec03068fac0c163ea0304afa20c0ebe78302af9a0c073e50300cf900bff3e302fecf860bf7be082fcef7e0befbde02fb0f740be83dc02f90f6c0be0bd982f72f620bd93d782f54f580bd13d502f36f500bc9bd302f18f460bc23d082ef8f3e0bbabce82edaf340bb33cc02ebcf2c0babbca02e9ef220ba43c782e80f1a0b9cbc582e62f100b953c302e44f080b8dbc102e26efe0b863be82e08ef60b7ebbc82deaeec0b773ba02dceee40b6fbb802db0edc0b683b582d92ed20b613b382d74eca0b59bb182d58ec00b523af02d3aeb80b4b3ad02d1ceb00b43bab02d00ea60b3cba882ce2e9e0b353a682cc6e960b2e3a482caae8c0b26ba202c8ce840b1fba002c70e7c0b18b9e02c52e740b1139b82c36e6a0b0a39982c1ae620b0339782bfee5a0afc39582be2e520af539382bc6e480aee39102baae400ae738f02b8ee380ae038d02b72e300ad938b02b56e280ad238902b3ae200acb38702b1ee180ac438502b04e100abdb8282ae8e060ab6b8082accdfe0ab037e82ab2df60aa937c82a96dee0aa2b7a82a7cde60a9bb7882a60dde0a9537682a46dd60a8eb7482a2cdce0a87b7302a12dc80a81371029f8dc00a7ab6f029dedb80a7436d029c4db00a6db6b029aada80a6736902990da00a60b6702976d980a5ab658295cd920a5436382944d8a0a4db618292ad820a47b5f82912d7c0a4135e028f8d740a3b35c028e0d6c0a3535a028c8d660a2f358828aed5e0a28b5682896d560a22b550287ed500a1cb5302866d480a1735182850d420a1134f82838d3a0a0b34e02820d34 Kq Kq
theorem noY1:nac3 138 142:=(nac3.extend (nac3.extend nv51.seed nv52.seed) (nac3.extend nv54.seed (nac3.extend nv55.seed nv56.seed)))
end Aster71.Layers
end
end
section
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv57:Done19 143:=
 nad4 143 62 0xe1a485038592100e11c82838372060e09480038151fc0e0147d837f31f20df8c7b037d31e80df0478837b11de0de84760378f1d40ddfc738376f1ca0dd7c710374d1c00dcf46e8372d1b60dc6c6c0370b1ac0dbec69836eb1a20db6467036c91980dae464836a718e0da5c62036871840d9dc5f8366517a0d9545d036451700d8d45b036251660d84c588360315c0d7cc56035e31520d74c53835c11480d6c451035a113e0d6444e835811340d5bc4c0355f12c0d53c498353f1220d4bc470351f1180d43444834fd10e0d3b442034dd1040d33440034bd0fa0d2b43d8349b0f00d22c3b0347b0e60d1ac388345b0de0d12c360343b0d40d0ac338341b0ca0d02c31033fb0c00cfac2f033d90b60cf242c833b90ac0cea42a033990a40ce24278337909a0cda425033590900cd2422833390860cca4208331907c0cc241e032f90720cba41b832d906a0cb2419032b90600caa417032990560ca24148327904c0c9ac120325b0440c92c0f8323b03a0c8ac0d8321b0300c82c0b031fb0260c7ac08831db01e0c73406031bd0140c6b4040319d00a0c634018317d0020c5b3ff0315eff80c53bfd0313efee0c4bbfa8311efe60c443f803100fdc0c3c3f6030e0fd20c343f3830c2fca0c2cbf1030a2fc00c24bef03084fb60c1d3ec83064fae0c153ea03046fa40c0dbe803026f9a0c063e583008f920bfe3e302feaf880bf6be102fcaf800bef3de82facf760be73dc82f8ef6c0bdfbda02f70f640bd83d802f50f5a0bd0bd582f32f520bc93d382f14f480bc13d102ef6f400bb9bcf02ed8f360bb23cc82ebaf2e0baabca82e9cf240ba33c802e7ef1c0b9bbc602e60f120b94bc382e42f0a0b8d3c182e24f000b85bbf02e06ef80b7e3bd02deaef00b76bba82dccee60b6f3b882daeede0b683b682d90ed40b60bb402d74ecc0b59bb202d56ec40b523b002d3aeba0b4abad82d1ceb20b43bab82d00eaa0b3c3a982ce2ea00b353a702cc6e980b2e3a502caae900b26ba302c8ce880b1fba082c70e7e0b18b9e82c54e760b11b9c82c38e6e0b0ab9a82c1ae660b0339882bfee5c0afc39602be2e540af539402bc6e4c0aee39202baae440ae7b9002b90e3c0ae0b8e02b74e340ad9b8c02b58e2c0ad2b8a02b3ce220acbb8782b22e1a0ac538582b06e120abe38382aece0a0ab7b8182ad0e020ab0b7f82ab6dfa0aaa37d82a9adf20aa3b7b82a80dea0a9cb7982a66de20a9637802a4addc0a8fb7602a30dd40a8937402a16dcc0a82b72029fcdc40a7c370029e2dbc0a75b6e029cadb40a6f36c029b0dac0a68b6a82996da60a62b688297cd9e0a5c36682964d960a563648294ad900a4fb6302932d880a49b610291ad800a43b5f02900d7a0a3d35d828e8d720a3735b828d0d6a0a3135a028b8d640a2b358028a0d5c0a253568288ad560a1fb5482872d50 Kq Kq
private theorem nv58:Done19 144:=
 nad4 144 63 0x38b522e0e2948a038932240e20c878387121a0e18485038512100e0fc828382f2060e07c800380d1fc0dff47d837ed1f20df6c7b037cb1e80deec78837a91de0de6476037891d40dde473837671ca0dd5c71037471c00dcd46e837251b60dc546c837051ac0dbcc6a036e31a20db4c67836c11980dac465036a118e0da44628367f1840d9bc600365f17a0d93c5d8363f1700d8b45b0361d1660d83458835fd15c0d7b456035db1540d72c53835bb14a0d6ac510359b1400d6244e835791360d5a44c0355912c0d52449835391220d49c47835171180d41c45034f710e0d39c42834d71040d31c40034b70fc0d2943d834950f20d2143b034750e80d19438834550de0d11436834350d40d09434034150ca0d01431833f50c00cf942f033d30b80cf0c2c833b30ae0ce8c2a033930a40ce0c280337309a0cd8c25833530900cd0c23033330880cc8c208331307e0cc0c1e032f30740cb8c1c032d506a0cb1419832b50620ca9417032950580ca14148327504e0c99412832550440c914100323503c0c8940d832150320c81c0b031f70280c79c09031d701e0c71c06831b70160c69c040319900c0c62402031790020c5a3ff83158ffa0c52bfd0313aff00c4abfb0311afe60c42bf8830fcfde0c3b3f6030dcfd40c333f4030befca0c2bbf18309efc20c23bef03080fb80c1c3ed03060fae0c14bea83042fa60c0cbe883024f9c0c053e603004f940bfdbe382fe6f8a0bf5be182fc8f820bee3df02fa8f780be6bdd02f8af6e0bdf3da82f6cf660bd73d882f4ef5c0bcfbd602f30f540bc83d402f12f4a0bc0bd182ef4f420bb93cf82ed6f380bb1bcd02eb8f300baa3cb02e9af260ba2bc882e7cf1e0b9b3c682e5ef140b943c402e40f0c0b8cbc202e22f040b853bf82e06efa0b7dbbd82de8ef20b76bbb82dcaee80b6f3b902daeee00b67bb702d90ed80b60bb502d72ece0b593b282d56ec60b523b082d38ebe0b4abae82d1ceb40b43bac02d00eac0b3c3aa02ce2ea40b353a802cc6e9c0b2e3a582caae920b273a382c8ee8a0b1fba182c70e820b18b9f82c54e7a0b11b9d82c38e700b0ab9b02c1ce680b03b9902c00e600afcb9702be4e580af5b9502bc8e500aeeb9302baee480ae839102b92e400ae138f02b76e380ada38c82b5ae2e0ad3b8a82b40e260accb8882b24e1e0ac638682b0ae160abf38482aeee0e0ab8b8282ad4e060ab1b8082abadfe0aab37e82a9edf60aa4b7d02a84df00a9e37b02a6ade80a97b7902a50de00a9137702a36dd80a8ab7502a1cdd00a8437302a02dc80a7db71029eadc20a7736f829d0dba0a7136d829b6db20a6ab6b8299edaa0a64b6982984da40a5e3680296cd9c0a5836602954d940a51b648293ad8e0a4bb6282922d860a45b608290ad800a3fb5f028f2d780a39b5d028dad720a33b5b828c4d6a Kq Kq
private theorem nv59:Done19 145:=
 nad4 145 64 0xe40492038f12420e37c8f838cf2380e2fc8d038ad22e0e2748a8388b2240e1ec880386b21a0e16485838492100e0e483038272060e05c80838071fc0dfd47e037e51f20df547b837c31e80decc79037a31de0de4c76837811d40ddc474037611ca0dd3c718373f1c00dcbc6f0371f1b60dc346c836fd1ac0dbb46a036dd1a20db2c67836bb1980daac650369b18e0da2462836791860d9a4600365917c0d91c5d836371720d89c5b036171680d81c58835f515e0d79456035d51540d71453835b514a0d68c51835931400d60c4f035731360d58c4c8355312c0d50c4a035311220d484478351111a0d40445034f11100d38442834d11060d30440034af0fc0d27c3e0348f0f20d1fc3b8346f0e80d17c390344f0de0d0fc368342f0d60d07c340340f0cc0cffc31833ef0c20cf7c2f833cf0b80cefc2d033af0ae0ce7c2a8338f0a60cdfc280336f09c0cd7c258334f0920ccfc238332f0880cc7c210330f07e0cbfc1e832ef0760cb7c1c032cf06c0cafc19832af0620ca7c178328f0580c9fc150326f0500c97c12832510460c904108323103c0c8840e032110320c8040b831f102a0c78409031d30200c70c07031b30160c68c048319300e0c61402031750040c5940003154ffa0c513fd83136ff20c49bfb03116fe80c41bf9030f8fde0c3a3f6830d8fd60c323f4030bafcc0c2abf20309afc20c233ef8307cfba0c1b3ed8305cfb00c13beb0303efa80c0bbe883020f9e0c043e683002f960bfcbe402fe2f8c0bf53e202fc4f820bedbdf82fa6f7a0be5bdd82f88f700bde3db02f6af680bd6bd902f4cf5e0bcf3d682f2ef560bc7bd482f10f4c0bc03d202ef2f440bb8bd002ed4f3a0bb13cd82eb6f320ba9bcb82e98f2a0ba23c902e7af200b9b3c702e5cf180b93bc482e3ef0e0b8c3c282e22f060b84bc082e04efc0b7dbbe02de6ef40b763bc02dcaeec0b6f3ba02dacee20b67bb782d90eda0b603b582d72ed20b593b382d56ec80b523b102d38ec00b4abaf02d1ceb80b43bad02d00eb00b3cbaa82ce4ea60b353a882cc6e9e0b2e3a682caae960b273a482c8ee8e0b203a282c72e840b193a002c56e7c0b1239e02c3ae740b0b39c02c1ee6c0b0439a02c02e640afd39802be6e5c0af639602bcce540aefb9402bb0e4c0ae8b9182b94e420ae1b8f82b7ae3a0adb38d82b5ee320ad438b82b44e2a0acdb8982b28e220ac738782b0ee1a0ac038582af4e120ab9b8382ad8e0c0ab338202abee040aacb8002aa4dfc0aa5b7e02a8adf40a9f37c02a70dec0a9937a02a56de40a92b7802a3cddc0a8c37602a24dd60a85b7482a0adce0a7f372829f0dc60a79370829d8dbe0a72b6f029bedb80a6cb6d029a6db00a66b6b0298eda80a6036982974da20a5a3678295cd9a0a5436582944d940a4e3640292cd8c0a4836202914d86 Kq Kq
theorem noY2:nac3 143 145:=(nac3.extend nv57.seed (nac3.extend nv58.seed nv59.seed))
end Aster71.Layers
end
end
end
section
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
def large(H:Poly E):=3∈H.vars∧nai8 H.totalDegree (idx H)
def huge(I:Finset (Poly E)):= ∃H∈I,large H
structure Branch(base:MidConcrete k f j) (I:Finset (Poly E)) (wide:Bool):Prop
  extends Bundle k f.labels j I,Short f.labels j need I,Ground base wide
namespace Branch
variable(p:Branch base I wide)
include p
theorem full(hh:H∈I):
  Incidence f j H H.totalDegree (idx H) (hits19 f.labels j H):=by
 have hf:=p.toShort.floor p.toBundle hh
 exact⟨⟨(p.atoms H hh).1,rfl,rfl⟩,filter_subset _ _,card_pos.mp (by omega),
  fun _ h=>(mem_filter.mp h).2⟩
theorem data(hh:H∈I)(hi:3∈H.vars):
  Active k H H.totalDegree (idx H):=p.toBundle.active hh hi
theorem plain(hh:H∈I)(hi:3∉H.vars):
  (hits19 f.labels j H).card≤unit19*naG0 H.totalDegree (idx H) ∧
  (hits19 f.labels j H).card≤unit19*(1763*idx H):=by
 obtain⟨_,hu,hb⟩:=p.atoms H hh
 obtain⟨ha,hw⟩:=p.cap hh
 have h:=p.full hh
 exact⟨h.nd54 base hb (by decide) hu hi ha hw,
  h.nu7k base hb (by decide) hu hi ha hw⟩
theorem moving(hg:huge I) (H)(hh:H∈I):3∈H.vars:=by
 by_contra hx
 obtain⟨G,hG,hi,hp⟩:=hg
 have hn:G≠H:=fun he=>hx (he ▸ hi)
 have hc:({G,H}:Finset (Poly E))⊆I:=by
  intro x hx
  simp only[mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl<;>assumption
 have hd:=(limits hc).1.trans p.degree
 have hw:=(limits hc).2.1.trans p.order
 simp only[dimB,dimU,sum_pair hn] at hd hw
 have h₀:=hp.large (idx_le _)
 have h₁:=hp.line (p.data hG hi).low (idx_le _)
 have h₂:=OEdge.nd55 (b:=H.totalDegree) (p.atoms H hh).2.1 (p.cap hh).2 (by omega) (by omega)
 exact(p.toShort.floor p.toBundle hh).not_ge
  ((p.plain hh hx).1.trans (Nat.mul_le_mul_left _ h₂))
theorem usable(hh:H∈I)(hi:3∈H.vars):usable19 H f.labels j wide:=
 fun _ _ _ _ ht=>(p.data hh hi).chart p.toGround (Subset.refl _) ht
theorem pay(hh:H∈I)(hi:3∈H.vars)
  (hc:Paid19 H.totalDegree (idx H) n wide):
  (hits19 f.labels j H).card<unit19*n:=by
 obtain⟨_,_,_,_,_,ht,hc⟩:=hc
 have hm:=p.data hh hi
 have hv:=p.full hh
 exact hc.count base.supply hm.toTypeCap hm.derivative hm.openPt hv.inside hv.vanishes
  (hm.chart p.toGround hv.inside ht)
theorem domain(hh:H∈I):idx H≤H.totalDegree+81:=by
 have ht:=(limits (singleton_subset_iff.mpr hh)).2.2.trans p.defect
 simp only[slack,sum_singleton] at ht
 omega
theorem major(allRows:nac3 3 145)(hh:H∈I)(hl:large H):
  (hits19 f.labels j H).card<unit19*na8p H.totalDegree (idx H) ∧
   na8p H.totalDegree (idx H)≤naj2 H.totalDegree (idx H) ∧
   na8p H.totalDegree (idx H)≤need {H}:=by
 have h:=p.data hh hl.1
 obtain⟨h₁,h₂,h₃⟩:=allRows _ h.low h.hu _ h.ha h.index_le (p.domain hh) hl.2
 exact⟨p.pay hh hl.1 (h₃ wide),h₁,by simpa[need,dimB,dimU,slack] using h₂⟩
theorem one(allRows:nac3 3 145)(hg:huge I):2≤I.card:=by
 obtain⟨H,hh,hl⟩:=hg
 obtain⟨h₀,_,h₁⟩:=p.major allRows hh hl
 have h₂:=(card_pos.mpr ⟨H,hh⟩)
 by_contra! hx
 obtain⟨A,he⟩:=card_eq_one.mp (show I.card=1 by omega)
 subst I
 have hv:=p.large
 simp only[mem_singleton] at hh
 subst H
 rw[hit_one] at hv
 exact h₀.not_ge ((Nat.mul_le_mul_left _ h₁).trans hv)
end Branch
end Aster71.Orchard
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
variable{w₁ w₂ M:Poly E→ℚ}
def together(A:Finset (Poly E))(p q:Poly E→ℚ)(H:Poly E):=
 if H∈A then p H else q H
theorem together_sum(A C:Finset (Poly E))(p q:Poly E→ℚ):
  (∑H∈C,together A p q H)=(∑H∈C ∩ A,p H) + ∑H∈C \ A,q H:=by
 have hu:C ∩ A ∪ C \ A=C:=by ext;simp
 have hd:Disjoint (C ∩ A) (C \ A):=by
  exact disjoint_left.mpr fun _ h h'=>(mem_sdiff.mp h').2 (mem_inter.mp h).2
 conv_lhs=>rw[←hu,sum_union hd]
 exact congrArg₂ (· + ·)
  (sum_congr rfl fun H h=>if_pos (mem_inter.mp h).2)
  (sum_congr rfl fun H h=>if_neg (mem_sdiff.mp h).2)
theorem combined(hA:I₀⊆I)
  (h₁:Shared19 I₀ (region T j I₀) j w₁)
  (h₂:Shared19 (I \ I₀) (region T j I \ region T j I₀) j w₂):
  Distributed T j I (together I₀ w₁ w₂):=by
 refine⟨?_,?_,?_⟩
 · rw[together_sum,inter_eq_right.mpr hA,h₁.total,h₂.total,←Nat.cast_add,
    card_sdiff_of_subset (region_sub hA),Nat.add_sub_of_le (card_le_card (region_sub hA))]
 · intro H hH
   unfold together
   split
   · exact(h₁.bounds H ‹_›).1
   exact(h₂.bounds H (mem_sdiff.mpr ⟨hH,‹_›⟩)).1
 intro C hc
 rw[together_sum]
 have h₃:C ∩ I₀⊆I₀:=inter_subset_right
 have h₄:C \ I₀⊆I \ I₀:=sdiff_subset_sdiff hc (Subset.refl _)
 refine le_trans (add_le_add (h₁.part _ h₃) (h₂.part _ h₄)) ?_
 let P:=region (region T j I₀) j (C ∩ I₀)
 let Q:=region (region T j I \ region T j I₀) j (C \ I₀)
 have hp:P⊆region T j I₀:=region_le
 have hq:Q⊆region T j I \ region T j I₀:=region_le
 have hd:Disjoint P Q:=
  disjoint_left.mpr (fun _ hx hx'=>(mem_sdiff.mp (hq hx')).2 (hp hx))
 have h₅:P ∪ Q⊆region T j C:=union_subset
  ((region_sub_left region_le).trans (region_sub inter_subset_left))
  ((region_sub_left (sdiff_subset.trans region_le)).trans (region_sub sdiff_subset))
 have hh:=card_le_card h₅
 rw[card_union_of_disjoint hd] at hh
 exact_mod_cast hh
namespace Branch
variable(p:Branch base I wide)
include p
theorem one_charge(hg:huge I)
  (h:∀M,Distributed f.labels j I M→nen3 wide I M):False:=by
 have hn:I.Nonempty:=by obtain⟨H,hh,_⟩:=hg;exact⟨H,hh⟩
 exact base.supply.nfh9 (Subset.refl _) region_le
  (p.group (Subset.refl _) hn (p.moving hg)) (fun H hh=>p.usable hh (p.moving hg H hh))
  (fun _ hx=>(mem_filter.mp hx).2) (fun m hm=>h m (distribute hm))
end Branch
end Aster71.Orchard
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv6t:Done19 33:=
 nad4 33 49 0x18ea7b006371eb018ce7a806309e9018b47a006299e70189a79806231e50187e790061c1e30186278806151e101848780060e9df0182c77806079dd0181077006011db017f676805fa1d9017da76005f39d7017c075805ec9d5017a475005e61d30178874605df1d1098547d125f71f4497507d125b61f44964c7d125741f4495547d125331f4494507d124f21f44934c7d124b31f4492447d124721f4491487d124301f4490447d123f11f448f487d123af1f448e407d123701f448d407d1232e1f448c387d122ee1f448b3c7d122af1f448a307d1226c1f4489347d1222d1f4488347d121ed1f4487347d121ad1f4486307d1216c1f4485307d1212c1f4484307d120ec1f44832c7d120ab1f44822c7d1206a1f4481287d120291f4480247d11feb1f447f287d11faa1f447e247d11f691f447d287d11f291f447c247d11eea1f447b247d11ea91f447a287d11e691f4479207d11e291f4478247d11dea1f4477247d11daa1f4476247d11d691f4475207d11d291f4474207d11ce91f4473287d11ca81f4472247d11c6a1f4471287d11c291f4470247d11bea1f446f287d11baa1f446e247d11b6a1f446d287d11b2a1f446c287d11aea1f446b287d11aab1f446a307d11a6c1f4469307d11a2c1f4468307d119ed1f4467347d119ad1f4466387d1196e1f4465347d1192e1f4464387d118ef1f44633c7d118af1f4462407d118701f4461447d118311f4460487d117f11f445f487d117b21f445e4c7d117731f445d507d117341f445c547d116f51f445b587d116b61f445a5c7d116771f4459607d116381f4458647d115f91f4457687d115bb1f44566c7d1157c1f4455747d1153e1f4454787d114ff1f4453807d114c01f4452847d114811f4451887d114431f4450907d114041f444f947d113c61f444e9c7d113881f444da47d1134a1f444ca87d1130b1f444bb07d112cd1f444ab87d1128f1f4449c07d112511f4448c87d112131f4447d07d111d51f4446d87d111971f4445e07d1115a1f4444ec7d1111c1f4443f47d110de1f4443007d110a11f4442087d110631f4441147d110261f4440207d10fe91f443f287d10fac1f443e347d10f6f1f443d407d10f321f443c507d10ef51f443b5c7d10eb91f443a687d10e7c1f4439787d10e401f4438887d10e041f4437987d10dc81f4436a87d10d8c1f4435b87d10d501f4434cc7d10d151f4433dc7d10cda1f4432f07d10c9f1f4432087d10c641f44311c7d10c2a1f4430347d10c051f542ff47d50bf41f542fb07d50be41f542f707d50bd31f542f2c7d50bc31f542eec7d50bb31f542eac7d50ba31f542e707d50b941f542e307d50b851f542df47d50b751f542db87d50b671f542d807d50b581f542d447d50b4a1f542d0c7d50b3d1f542cd87d50b2f1f542ca47d50b221f542c707d50b161f542c407d50b0a1f5416307a905891ea416187a905841ea416087a905811ea416007a905811ea416047ab05801eac2b487d5 Kq Kq
private theorem nv6u:Done19 34:=
 nad4 34 42 0x6511f3819367ca064a1f18191c7c206439ef819007ba063c9ed818e47b206359eb018ca7aa062f1e9018ac7a006281e70189279806211e501876790061a1e30185c78806131e101840780060c9df0182477806059dd0180a77005ff1db017ee76805f81d9017d276027051f449b947d126c21f449a887d1267f1f44997c7d1263f1f4498707d125fc1f4497647d125b91f4496647d125751f4495547d125351f4494487d124f11f4493447d124b11f4492347d1246d1f4491307d1242c1f4490207d123e81f448f1c7d123a61f448e187d123621f448d047d123211f448c007d122df1f448af87d1229d1f4489f07d1225b1f4488e87d122191f4487e07d121d71f4486d87d121941f4485cc7d121521f4484c47d1210f1f4483b87d120cd1f4482b47d1208c1f4481ac7d120491f4480a07d120081f447f9c7d11fc51f447e987d11f841f447d887d11f431f447c847d11eff1f447b7c7d11ebe1f447a787d11e7c1f4479707d11e3a1f4478687d11df81f4477607d11db61f4476587d11d761f4475507d11d331f44744c7d11cf21f4473407d11cb01f44723c7d11c6f1f4471387d11c2c1f4470307d11beb1f446f287d11ba91f446e247d11b681f446d1c7d11b281f446c1c7d11ae61f446b147d11aa41f446a107d11a631f4469087d11a221f4468047d119e01f4467007d1199f1f4465fc7d1195e1f4464f47d1191d1f4463f07d118dc1f4462ec7d1189b1f4461e87d1185a1f4460e47d118191f445fe07d117d81f445edc7d117971f445dd87d117561f445cd87d117151f445bd47d116d51f445ad07d116941f4459cc7d116531f4458cc7d116121f4457c87d115d21f4456c87d115921f4455c47d115511f4454c47d115111f4453c07d114d01f4452c07d114901f4451bc7d114501f4450c07d1140f1f444fbc7d113cf1f444ebc7d1138f1f444dbc7d1134f1f444cbc7d1130f1f444bbc7d112cf1f444abc7d1128f1f4449c07d112501f4448c07d112101f4447c07d111d01f4446c47d111911f4445c47d111511f4444c87d111121f4443cc7d110d31f4442cc7d110941f4441d07d110551f4440d47d110161f443fd87d10fd71f443ee07d10f981f443de47d10f5a1f443cec7d10f1b1f443bf07d10edd1f443af87d10e9f1f443a007d10e611f4439087d10e231f4438107d10de61f44371c7d10da81f4436287d10d6b1f4435307d10d2e1f4434407d10cf11f44334c7d10cb51f44325c7d10c791f44316c7d10c3d1f4430d47d50c2c1f54308c7d50c1b1f5430487d50c0a1f5430047d50bf91f542fc07d50be81f542f7c7d50bd71f542f3c7d50bc71f542efc7d50bb61f542ebc7d50ba71f542e7c7d50b971f542e3c7d50b881f542e007d50b781f542dc47d50b6a1f542d887d50b5b1f542d507d50b4d1f542d187d50b3f1f542ce47d50b321f542cb07d50b251f542c7c7d50b191f542c4c7d50b0d1f542c207d50b021f542bf47d50af71f542bc87d50aed1f542ba47d50ae41f542b807d50adc1f542b607d50ad41f542b407d5 Kq Kq
private theorem nv6v:Done19 35:=
 nad4 35 34 0x6681fb019907e806609f8819767e0065a1f6819587d606531f48193e7ce064c1f2819227c606451f0819067be063e1ee818ea7b606379ec818ce7ae06301ea018b47a406291e80189879c06229e60187c794061b9e40186078c06149e201846784060d9e00182a77c27f51f449f547d127b01f449e407d1276c1f449d2c7d1272a1f449c187d126e51f449b047d126a01f4499fc7d1265b1f4498e47d126181f4497d07d125d31f4496c87d125901f4495b07d1254b1f4494a47d125081f44938c7d124c21f4492807d1247f1f4491747d124391f44905c7d123f51f448f507d123b21f448e407d1236e1f448d307d1232a1f448c207d122e61f448b107d122a21f448a007d1225e1f4488f07d1221a1f4487e07d121d51f4486cc7d121911f4485c47d1214e1f4484b07d1210a1f44839c7d120c71f4482947d120821f4481887d1203f1f4480707d11ffc1f447f647d11fb71f447e587d11f731f447d487d11f301f447c3c7d11eec1f447b2c7d11ea81f447a1c7d11e641f44790c7d11e221f4477fc7d11dde1f4476f47d11d9b1f4475e07d11d571f4474d87d11d141f4473cc7d11cd01f4472b87d11c8c1f4471ac7d11c491f44709c7d11c061f446f907d11bc41f446e887d11b801f446d787d11b3c1f446c707d11afa1f446b607d11ab71f446a547d11a731f4469487d11a301f44683c7d119ed1f4467307d119ab1f4466207d119671f4465187d119251f44640c7d118e11f4463007d1189f1f4461f47d1185c1f4460ec7d118191f445fe07d117d71f445ed47d117941f445dc87d117521f445cc07d1170f1f445bb47d116cc1f445aac7d1168a1f4459a47d116481f44589c7d116051f4457907d115c31f4456887d115811f4455807d1153e1f4454787d114fc1f44536c7d114ba1f4452647d114781f44515c7d114361f4450547d113f41f444f4c7d113b31f444e487d113711f444d407d1132f1f444c387d112ed1f444b347d112ac1f444a2c7d1126a1f4449287d112291f4448207d111e81f44471c7d111a61f4446187d111651f4445147d111241f4444107d110e31f44430c7d110a31f4442087d110621f4441047d110211f4440047d10fe11f443f047d10fa11f443e007d10f601f443d007d10f201f443c007d10ee01f443b047d10ea11f443a047d10e611f4439087d10e221f4438087d10de31f4437107d10da41f4436147d10d661f44351c7d10d271f4434207d10cea1f44332c7d10cac1f4432347d10c6f1f4431987d50c5d1f5431507d50c4b1f5431087d50c391f5430c07d50c271f54307c7d50c161f5430347d50c051f542ff07d50bf41f542fac7d50be31f542f687d50bd21f542f287d50bc21f542ee87d50bb21f542ea87d50ba21f542e687d50b921f542e2c7d50b831f542df07d50b741f542db47d50b661f542d787d50b571f542d447d50b4a1f542d0c7d50b3c1f542cd87d50b301f542ca47d50b231f542c747d50b171f542c487d50b0c1f542c1c7d50b021f542bf47d50af81f542bcc7d50aef1f542bac7d50ae71f542b8c7d50adf1f542b707d50ad91f542b587d50ad41f542b487d5 Kq Kq
private theorem nv6w:Done19 36:=
 nad4 36 26 0x67ea02019ea8040677200019d07fc06701fe019b27f406699fc019967ec06621fa0197c7e4065b1f78195e7da06549f5819427d2064d9f3819287ca06461f18190c7c2063f1ef818f07ba06389ed018d47b206319eb018b87a8062a9e90189c7a006239e70188079828e61f44a3147d128a01f44a1f87d128591f44a0e07d128161f449fc47d127cf1f449ea87d127881f449d987d127411f449c7c7d126fd1f449b607d126b51f449a4c7d126711f4499307d126291f44981c7d125e51f4496fc7d1259d1f4495ec7d125581f4494d87d125101f4493b87d124cb1f4492a07d124861f44918c7d124401f4490747d123fa1f448f5c7d123b51f448e487d1236f1f448d307d123291f448c187d122e21f448afc7d1229c1f4489e47d122561f4488d47d122121f4487b87d121cb1f4486a07d121861f44858c7d121401f4484787d120fb1f44835c7d120b61f4482487d1206f1f4481347d120291f4480207d11fe41f447f087d11f9f1f447df47d11f591f447cdc7d11f131f447bc47d11ecf1f447aac7d11e891f44799c7d11e451f4478847d11dfe1f4477707d11dba1f44765c7d11d731f4475447d11d2e1f4474307d11ce91f44731c7d11ca41f4472047d11c601f4470f47d11c1b1f446fe07d11bd51f446ecc7d11b911f446db87d11b4c1f446ca47d11b061f446b907d11ac11f446a7c7d11a7c1f4469687d11a381f4468547d119f31f4467447d119af1f4466307d1196a1f44651c7d119251f44640c7d118e11f4462f87d1189c1f4461e87d118581f4460d47d118131f445fc47d117cf1f445eb07d1178a1f445da07d117461f445c907d117021f445b807d116be1f445a707d1167a1f44595c7d116351f44584c7d115f11f44573c7d115ad1f44562c7d115691f44551c7d115251f44540c7d114e11f4452fc7d1149e1f4451f07d1145a1f4450e07d114161f444fd07d113d31f444ec47d1138f1f444db47d1134c1f444ca87d113081f444b9c7d112c51f444a8c7d112821f4449807d1123f1f4448747d111fc1f4447687d111b91f4446607d111761f4445547d111331f4444487d110f11f4443407d110ae1f4442347d1106c1f44412c7d1102a1f4440247d10fe81f443f1c7d10fa61f443e147d10f641f443d107d10f231f443c087d10ee11f443b047d10ea01f443a007d10e5f1f4438fc7d10e1f1f4437fc7d10dde1f4436f87d10d9e1f4435f87d10d5e1f4434fc7d10d1f1f4433fc7d10ce01f4433007d10ca11f4432607d50c8e1f5432147d50c7c1f5431cc7d50c6a1f5431807d50c571f5431387d50c451f5430f07d50c341f5430ac7d50c221f5430647d50c101f5430207d50bff1f542fdc7d50bee1f542f987d50bdd1f542f547d50bcd1f542f147d50bbd1f542ed47d50bad1f542e947d50b9d1f542e587d50b8e1f542e187d50b7f1f542de07d50b701f542da47d50b621f542d6c7d50b551f542d387d50b471f542d047d50b3b1f542cd47d50b2f1f542ca47d50b231f542c747d50b181f542c4c7d50b0e1f542c247d50b041f542c007d50afb1f542bdc7d50af41f542bc07d50aed1f542ba87d50ae71f542b947d50ae21f542b847d50adf1f542b787d50add1f542b747d5 Kq Kq
private theorem nv6x:Done19 37:=
 nad4 37 18 0x69520981a46822068da0781a2a81a0686a0581a0c8100680203019f08080678a01019d480006719ff019b87f8066a9fd0199c7f006639fb019807e6065c1f8819647de06559f6819487d6064e1f48192c7ce06471f2819107c606401f0018f47bc06391ee018d87b429d91f44a6d87d129901f44a5b87d129481f44a4947d129031f44a3747d128ba1f44a2507d128711f44a1387d128281f44a0147d127e21f449ef07d127991f449dd87d127531f449cb07d127091f449b987d126c31f449a707d126791f4499587d126321f44983c7d125e81f4497147d125a11f4495f87d1255a1f4494d87d125131f4493bc7d124cb1f44929c7d124831f4491807d1243c1f4490607d123f41f448f407d123ac1f448e207d123641f448d007d1231c1f448be87d122d51f448ac47d1228d1f4489a47d122471f4488887d121fe1f4487707d121b71f44864c7d121701f4485307d121271f4484147d120e01f4482f87d120991f4481d87d120521f4480bc7d1200a1f447f9c7d11fc31f447e807d11f7d1f447d607d11f351f447c487d11eee1f447b287d11ea61f447a0c7d11e601f4478f07d11e181f4477d07d11dd11f4476b47d11d8a1f4475987d11d431f44747c7d11cfd1f4473647d11cb61f4472487d11c6e1f4471307d11c281f4470107d11be11f446ef87d11b9a1f446ddc7d11b531f446cc07d11b0c1f446ba87d11ac71f446a8c7d11a801f4469747d11a391f4468547d119f21f44673c7d119ac1f4466247d119661f4465087d1191f1f4463f07d118d91f4462d87d118921f4461bc7d1184c1f4460a47d118061f445f8c7d117c01f445e747d1177a1f445d5c7d117341f445c447d116ee1f445b2c7d116a81f445a147d116621f4458fc7d1161c1f4457e47d115d61f4456cc7d115911f4455b87d1154b1f4454a07d115051f44538c7d114c01f4452747d1147a1f4451607d114351f4450487d113f01f444f347d113aa1f444e207d113651f444d0c7d113201f444bf87d112db1f444ae47d112961f4449d07d112521f4448bc7d1120d1f4447ac7d111c81f4446987d111841f4445887d111401f4444787d110fc1f4443647d110b81f4442587d110741f4441487d110301f4440387d10fec1f443f2c7d10fa91f443e1c7d10f661f443d107d10f231f443c047d10ee01f443afc7d10e9e1f4439f07d10e5b1f4438e87d10e191f4437e47d10dd81f4436dc7d10d961f4435d87d10d551f4434d47d10d151f4433d47d10cd51f44332c7d50cc11f5432e07d50cae1f5432947d50c9c1f5432487d50c891f5432007d50c761f5431b47d50c641f54316c7d50c521f5431247d50c401f5430dc7d50c2e1f5430947d50c1c1f5430507d50c0b1f54300c7d50bfa1f542fc87d50be91f542f847d50bd91f542f407d50bc81f542f007d50bb81f542ec47d50ba91f542e847d50b9a1f542e487d50b8b1f542e0c7d50b7c1f542dd47d50b6e1f542d9c7d50b611f542d687d50b531f542d347d50b471f542d047d50b3b1f542cd47d50b301f542ca87d50b251f542c807d50b1b1f542c587d50b121f542c387d50b0a1f542c187d50b031f542bfc7d50afc1f542be87d50af71f542bd87d50af41f542bcc7d50af21f542bc47d50af11f542bc87d50af21f542bd07d50af61f542be07d5 Kq Kq
theorem noY7:nac3 33 37:=(nac3.extend (nac3.extend nv6t.seed nv6u.seed) (nac3.extend nv6v.seed (nac3.extend nv6w.seed nv6x.seed)))
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv6y:Done19 38:=
 nad4 38 13 0x1aae84406a821001a9083c06a120e01a748320699a0b81a5882a0692a0981a3c822068ba0781a2081a068420501a04810067d203019e88080676201019ca800066f1ff019ae7f606681fc819927ee06611fa819747e6065a1f8819587de06529f68193c7d6064b9f40ab307d12aa91f44aa087d12a5e1f44a8dc7d12a141f44a7c07d129c91f44a6947d1297f1f44a56c7d129371f44a4407d128ec1f44a3207d128a11f44a1f47d128591f44a0d47d1280e1f449fa87d127c51f449e847d1277a1f449d587d127311f449c347d126e91f449b087d1269d1f4499e47d126541f4498bc7d1260b1f4497987d125c11f4496747d125781f44954c7d1252e1f4494287d124e51f4493007d1249b1f4491d87d124511f4490b07d124071f448f887d123bf1f448e687d123751f448d407d1232a1f448c1c7d122e21f448af47d122991f4489d07d1224f1f4488ac7d122061f4487847d121bd1f4486607d121741f44853c7d1212b1f4484147d120e21f4482f07d120981f4481cc7d1204f1f4480ac7d120051f447f847d11fbd1f447e647d11f731f447d3c7d11f2b1f447c1c7d11ee21f447af47d11e981f4479d07d11e4f1f4478ac7d11e071f4477887d11dbe1f4476687d11d761f4475447d11d2d1f4474207d11ce41f4473007d11c9b1f4471dc7d11c531f4470b87d11c0a1f446f947d11bc21f446e747d11b791f446d547d11b301f446c307d11ae81f446b107d11a9f1f4469ec7d11a571f4468cc7d11a0f1f4467ac7d119c71f4466887d1197e1f44656c7d119361f4464487d118ee1f4463287d118a61f4462087d1185e1f4460e87d118161f445fc87d117ce1f445ea87d117871f445d8c7d1173f1f445c6c7d116f71f445b4c7d116af1f445a2c7d116681f4459107d116201f4457f07d115d91f4456d47d115911f4455b47d1154a1f4454987d115021f44537c7d114bb1f4452607d114741f4451407d1142d1f4450247d113e61f444f0c7d1139f1f444df07d113581f444cd47d113121f444bb87d112cb1f444aa07d112851f4449887d1123e1f44486c7d111f81f4447547d111b21f44463c7d1116c1f4445247d111261f4444107d110e11f4442f87d1109b1f4441e47d110561f4440cc7d110111f443fb87d10fcc1f443ea87d10f871f443d947d10f431f443c847d10eff1f443b747d10ebb1f443a647d10e771f4439547d10e341f4438487d10df11f44373c7d10dae1f4436347d10d6c1f44352c7d10d2a1f4434247d10cff1f5433d47d50cec1f5433887d50cd81f54333c7d50cc51f5432ec7d50cb21f5432a07d50c9f1f5432587d50c8c1f54320c7d50c7a1f5431c07d50c671f5431787d50c551f5431307d50c431f5430e87d50c311f5430a47d50c201f54305c7d50c0f1f5430187d50bfe1f542fd47d50bed1f542f947d50bdd1f542f507d50bcc1f542f147d50bbd1f542ed47d50bad1f542e987d50b9e1f542e5c7d50b901f542e247d50b821f542dec7d50b741f542db47d50b671f542d847d50b5a1f542d507d50b4e1f542d247d50b431f542cf87d50b391f542cd07d50b2f1f542ca87d50b261f542c887d50b1e1f542c687d50b171f542c507d50b111f542c3c7d50b0c1f542c2c7d50b091f542c207d50b081f542c1c7d50b081f542c207d50b0a1f542c307d50b0e1f542c447d50b151f542c647d5 Kq Kq
private theorem nv6z:Done19 39:=
 nad4 39 13 0x1b0886206bea1701aec85806b7a1501ad085006b021301ab284806a921101a9683e06a220e81a78836069aa0c81a5c82e0693a0a81a40826068ca0801a2281c068520601a06814067e204019ea80c0677202019cc80206701ff819b07fa06689fd819947f206619fb8af007d12b9c1f44add07d12b501f44aca07d12b031f44ab7c7d12ab71f44aa487d12a6a1f44a9187d12a211f44a7e47d129d41f44a6bc7d129871f44a5887d1293d1f44a4607d128f01f44a32c7d128a61f44a2047d128591f44a0cc7d1280e1f449fa47d127c31f449e6c7d127761f449d407d1272b1f449c147d126e01f449ae87d126951f4499bc7d126491f4498907d125fe1f4497607d125b21f4496307d125671f4495047d1251b1f4493d47d124cf1f4492a47d124851f44917c7d124391f44904c7d123ed1f448f247d123a21f448df07d123581f448cc87d1230c1f448b9c7d122c11f448a6c7d122761f4489407d1222b1f4488147d121e01f4486e87d121951f4485b87d1214a1f44848c7d120fe1f4483647d120b31f4482387d120691f4481107d1201d1f447fe07d11fd31f447eb87d11f881f447d887d11f3d1f447c5c7d11ef21f447b347d11ea71f447a087d11e5c1f4478e07d11e131f4477b47d11dc81f4476887d11d7e1f4475607d11d321f4474387d11ce81f4473087d11c9e1f4471e07d11c531f4470b87d11c091f446f907d11bbe1f446e647d11b741f446d3c7d11b2a1f446c147d11ae01f446aec7d11a961f4469c47d11a4b1f4468987d11a011f4467747d119b81f4466487d1196d1f4465247d119231f4463fc7d118da1f4462d47d118901f4461ac7d118461f4460847d117fd1f445f607d117b31f445e387d117691f445d147d117201f445bec7d116d61f445ac87d1168d1f4459a07d116441f44587c7d115fa1f4457587d115b11f4456347d115681f4455107d1151f1f4453ec7d114d61f4452c87d1148e1f4451a47d114451f4450807d113fc1f444f607d113b41f444e3c7d1136b1f444d1c7d113231f444bfc7d112db1f444adc7d112931f4449bc7d1124b1f44489c7d112031f44477c7d111bb1f4446607d111741f4445407d1112d1f4444247d110e61f4443087d1109f1f4441ec7d110581f4440d47d110111f443fb87d10fcb1f443ea07d10f851f443d887d10f3f1f443c747d10efa1f443b5c7d10eb51f443a487d10e701f4439347d10e2b1f4438247d10de71f4437147d10da31f4436087d10d601f4434f87d10d341f5434a87d50d211f54345c7d50d0d1f54340c7d50cf91f5433bc7d50ce61f5433707d50cd21f5433247d50cbf1f5432d47d50cac1f5432887d50c991f5432407d50c861f5431f47d50c741f5431ac7d50c621f5431647d50c501f54311c7d50c3e1f5430d47d50c2c1f5430907d50c1b1f54304c7d50c0a1f5430087d50bf91f542fc47d50be91f542f847d50bd91f542f447d50bca1f542f087d50bba1f542ecc7d50bab1f542e907d50b9d1f542e587d50b8f1f542e247d50b821f542dec7d50b751f542dbc7d50b691f542d8c7d50b5d1f542d607d50b531f542d387d50b491f542d107d50b401f542cec7d50b371f542cd07d50b301f542cb47d50b2a1f542ca07d50b251f542c8c7d50b221f542c847d50b201f542c807d50b201f542c847d50b221f542c907d50b261f542ca47d5 Kq Kq
private theorem nv6B:Done19 40:=
 nad4 40 14 0x6d922001b5487a06d1a1d81b3887206caa1b81b1a86a06c321981afe86006bc21701ae285806b4a1501ac485006ada1301aa684606a6a1081a8a83e069f20e81a6e8360697a0c01a5082c0690a0a01a34824068920801a1881c0682206019fa812067b203819de80a2cb51f44b2407d12c671f44b1087d12c191f44afd07d12bce1f44ae947d12b801f44ad5c7d12b311f44ac2c7d12ae31f44aaf47d12a971f44a9b87d12a481f44a8887d129fc1f44a74c7d129ad1f44a61c7d129611f44a4e07d129121f44a3ac7d128c51f44a27c7d128761f44a1407d128291f44a00c7d127dc1f449ed87d1278f1f449da47d127421f449c6c7d126f51f449b387d126a71f449a007d1265a1f4498cc7d1260c1f4497947d125be1f44965c7d125711f4495307d125251f4493f87d124d71f4492c07d1248b1f44918c7d1243c1f44905c7d123f01f448f247d123a31f448df07d123551f448cc07d123081f448b8c7d122bb1f448a587d1226e1f4489247d122211f4487f07d121d41f4486b87d121881f4485847d1213b1f4484547d120ef1f4483207d120a21f4481ec7d120551f4480bc7d120081f447f847d11fbb1f447e547d11f6f1f447d207d11f221f447bf07d11ed61f447ac07d11e891f44798c7d11e3d1f44785c7d11df11f4477287d11da51f4475f87d11d571f4474c87d11d0b1f4473947d11cbf1f4472647d11c731f4471347d11c271f4470047d11bdb1f446ed07d11b8f1f446da47d11b431f446c747d11af71f446b447d11aab1f446a147d11a5f1f4468e47d11a131f4467b47d119c71f4466847d1197c1f4465587d119301f4464287d118e41f4462f87d118991f4461cc7d1184d1f4460a07d118021f445f707d117b71f445e447d1176b1f445d187d117201f445be87d116d51f445abc7d1168a1f4459907d1163f1f4458647d115f41f44573c7d115a91f4456107d1155e1f4454e47d115141f4453bc7d114c91f4452907d1147f1f4451687d114351f44503c7d113ea1f444f147d113a01f444dec7d113561f444cc47d1130d1f444ba07d112c31f444a787d112791f4449547d112301f44482c7d111e71f4447087d1119e1f4445e47d111551f4444c47d1110c1f4443a07d110c41f4442807d1107c1f4441607d110341f4440407d10fec1f443f207d10fa41f443e047d10f5d1f443ce87d10f161f443bcc7d10ed01f443ab47d10e8a1f44399c7d10e441f4438847d10dfe1f4437707d10db91f44365c7d10d751f4435ac7d50d611f5435587d50d4c1f5435087d50d381f5434b87d50d241f5434687d50d101f5434187d50cfd1f5433cc7d50ce91f54337c7d50cd61f5433307d50cc21f5432e47d50caf1f5432987d50c9d1f54324c7d50c8a1f5432047d50c781f5431bc7d50c661f5431747d50c541f54312c7d50c421f5430e47d50c311f5430a07d50c201f54305c7d50c0f1f54301c7d50bff1f542fdc7d50bef1f542f9c7d50bdf1f542f5c7d50bd01f542f207d50bc11f542ee87d50bb31f542eb07d50ba51f542e787d50b971f542e447d50b8b1f542e147d50b7f1f542de47d50b731f542db87d50b691f542d907d50b5f1f542d6c7d50b561f542d487d50b4e1f542d2c7d50b481f542d147d50b421f542d007d50b3e1f542cf07d50b3b1f542cec7d50b3a1f542ce87d50b3b1f542cf07d5 Kq Kq
private theorem nv6C:Done19 41:=
 nad4 41 14 0x6efa2701bb089806e822501b9489006e122301b7488606da22081b5887e06d2a1e81b3c87606cb21c81b1e86c06c421a01b0086406bca1801ae485c06b521581ac685206ae21381aaa84a06a6a1181a8c842069fa0f01a70838069820d01a52830069120b01a3682832bb1fe4ca447f932631fe4c8e07f9320a1fe4c77c7f931b51fe4c6187f9315c1fe4c4b87f931031fe4c3607f930aa1fe4c1fc7f930531fe4c0947f92ffa1fe4bf3c7f92fa41fe4bdd87f92f4a1fe4bc7c7f92ef41fe4bb147f92e9a1fe4b9bc7f92e431fe4b85c7f92de91fe4b6f87f92d921fe4b5987f92d3b1fe4b43c7f92ce31fe4b2dc7f92c8c1fe4b1807f92c341fe4b0207f92bdc1fe4aec07f92b841fe4ad607f92b2c1fe4ac007f92ad41fe4aaa07f92a7c1fe4a9487f92a261fe4a7e87f929cd1fe4a6847f929771fe4a52c7f9291e1fe4a3d07f928c81fe4a26c7f928711fe4a1107f928181fe49fb47f927c11fe49e587f9276a1fe49cfc7f927121fe49b9c7f926bb1fe49a407f926641fe498e47f9260d1fe497847f925b61fe4962c7f925601fe494cc7f925081fe493747f924b11fe492187f924591fe490b87f924031fe48f5c7f923ac1fe48e007f923551fe48ca87f922ff1fe48b507f922a81fe489f47f922511fe488987f921fb1fe4873c7f921a51fe485e47f9214d1fe4848c7f920f71fe483307f920a11fe481d87f9204b1fe4807c7f91ff41fe47f247f91f9e1fe47dcc7f91f481fe47c747f91ef21fe47b1c7f91e9c1fe479c47f91e461fe4786c7f91df01fe477147f91d9a1fe475bc7f91d451fe474647f91cef1fe473107f91c991fe471bc7f91c441fe470647f91bee1fe46f107f91b991fe46db87f91b441fe46c647f91aee1fe46b107f91a991fe469bc7f91a441fe468687f919ef1fe467147f9199a1fe465c07f919461fe464707f918f11fe4631c7f9189d1fe461cc7f918481fe460787f917f41fe45f287f917a01fe45dd87f9174c1fe45c887f916f81fe45b3c7f916a51fe459ec7f916511fe458a07f915fe1fe457507f915ab1fe456047f915581fe454b87f915051fe453707f914b21fe452247f914601fe450dc7f9140e1fe44f947f913bc1fe44e4c7f9136a1fe44d087f913191fe44bc07f912c81fe44a7c7f912771fe4493c7f912271fe447f87f911d61fe446bc7f911871fe4457c7f911371fe444407f910e81fe443047f9109a1fe441cc7f9104c1fe440947f90ffe1fe43f607f90fb81fe43e9c7f90f961fe43e247fd0f7d1ff43dc07fd0f641ff43d5c7fd0f4b1ff43cfc7fd0f331ff43c987fd0f1a1ff43c387fd0f021ff43bd87fd0eea1ff43b7c7fd0ed31ff43b1c7fd0ebb1ff43ac07fd0ea41ff43a647fd0e8d1ff43a087fd0e771ff439ac7fd0e601ff439547fd0e4a1ff438fc7fd0e341ff438a87fd0e1f1ff438547fd0e0a1ff438007fd0df61ff437ac7fd0de11ff437607fd0dce1ff437107fd0dbb1ff436c47fd0da81ff4367c7fd0d961ff436347fd0d841ff435f07fd0d741ff435ac7fd0d641ff435707fd0d541ff435347fd0d461ff434fc7fd0d381ff434c87fd0d2c1ff434987fd0d201ff4346c7fd0d161ff434487fd0d0d1ff434287fd0d061ff4340c7fd0d011ff433f87fd0cfd1ff433f07fd0cfb1ff433ec7fd0cfc1ff433f47fd0cff1ff434087fd0d061ff437187ff Kq Kq
private theorem nv6D:Done19 42:=
 nad4 42 14 0x706a2e81c0a8b606ff22c81bee8ae06f7a2a01bd08a406f0a2801bb289c06e922601b9689406e1a2381b7888a06daa2181b5a88206d321f81b3c87806cba1d01b2087006c421b01b0286606bd21881ae685e06b5a1681ac885606ae21401aaa84c06a721201a8c84433c61fe4ce687f9336b1fe4cd007f933111fe4cb947f932b91fe4ca287f9325e1fe4c8bc7f932031fe4c75c7f931a81fe4c5f07f931501fe4c4807f930f41fe4c3207f9309c1fe4c1b47f930401fe4c0507f92fe71fe4bee07f92f8c1fe4bd7c7f92f331fe4bc187f92ed71fe4baa87f92e7e1fe4b9447f92e241fe4b7e07f92dcb1fe4b6787f92d711fe4b5107f92d171fe4b3a87f92cbe1fe4b2447f92c641fe4b0dc7f92c091fe4af707f92baf1fe4ae087f92b551fe4aca87f92afd1fe4ab407f92aa21fe4a9d47f92a4a1fe4a8747f929ef1fe4a7107f929971fe4a5a47f9293e1fe4a4407f928e31fe4a2dc7f9288a1fe4a1787f928301fe4a0147f927d71fe49eac7f9277e1fe49d487f927241fe49be07f926cc1fe49a7c7f926721fe499187f9261a1fe497b47f925c01fe496507f925681fe494ec7f9250e1fe493887f924b51fe492247f9245c1fe490c07f924041fe48f5c7f923ac1fe48dfc7f923531fe48c987f922f91fe48b387f922a11fe489d47f922491fe488707f921f01fe487107f921971fe485b07f9213f1fe4844c7f920e71fe482ec7f9208f1fe4818c7f920371fe480287f91fde1fe47ec87f91f861fe47d687f91f2e1fe47c087f91ed61fe47aa87f91e7f1fe4794c7f91e271fe477ec7f91dcf1fe4768c7f91d781fe4752c7f91d201fe473d07f91cc81fe472747f91c711fe471147f91c1a1fe46fb87f91bc31fe46e5c7f91b6b1fe46d007f91b141fe46ba47f91abd1fe46a487f91a671fe468ec7f91a101fe467947f919b91fe466387f919631fe464e07f9190c1fe463847f918b61fe4622c7f918601fe460d47f9180a1fe45f7c7f917b41fe45e287f9175f1fe45cd07f917091fe45b7c7f916b41fe45a247f9165f1fe458d07f9160a1fe4577c7f915b51fe4562c7f915601fe454d87f9150c1fe453887f914b81fe452387f914641fe450e87f914101fe44f9c7f913bd1fe44e507f9136a1fe44d047f913171fe44bb87f912c51fe44a707f912731fe449287f912211fe447e07f911cf1fe4469c7f9117e1fe445587f9112e1fe444187f910de1fe442d87f9108e1fe4419c7f9103f1fe440607f90ff81fe43f987f90fd41fe43f207fd0fbb1ff43eb87fd0fa21ff43e547fd0f891ff43df07fd0f701ff43d8c7fd0f571ff43d2c7fd0f3e1ff43cc87fd0f261ff43c687fd0f0e1ff43c087fd0ef61ff43ba87fd0edf1ff43b4c7fd0ec71ff43af07fd0eb01ff43a947fd0e991ff43a387fd0e831ff439e07fd0e6d1ff439887fd0e571ff439307fd0e411ff438dc7fd0e2c1ff438887fd0e171ff438347fd0e031ff437e47fd0def1ff437987fd0ddc1ff4374c7fd0dc91ff437007fd0db71ff436b87fd0da61ff436747fd0d951ff436347fd0d851ff435f47fd0d761ff435b87fd0d671ff435807fd0d5a1ff435507fd0d4d1ff435207fd0d421ff434f47fd0d381ff434d07fd0d301ff434b07fd0d291ff434987fd0d231ff434847fd0d201ff4347c7fd0d1f1ff4347c7fd0d201ff434887fd0d241ff4349c7fd Kq Kq
theorem noY8:nac3 38 42:=(nac3.extend (nac3.extend nv6y.seed nv6z.seed) (nac3.extend nv6B.seed (nac3.extend nv6C.seed nv6D.seed)))
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv6E:Done19 43:=
 nad4 43 15 0x1c768d80719a3501c568d0071223301c3a8c6070aa3081c1c8be0703a2e81bfe8b406fc22c01be08ac06f4a2a01bc48a406ed22781ba689a06e5a2581b8689206de22381b6a88806d722101b4c88006cfa1f01b2e87606c821c81b1086e06c0a1a81af486606b9a180d3447f934a51fe4d1d47f934481fe4d0607f933eb1fe4cef87f9338e1fe4cd847f933311fe4cc107f932d71fe4ca9c7f9327a1fe4c9347f9321c1fe4c7bc7f931c21fe4c6547f931641fe4c4dc7f9310a1fe4c3707f930ac1fe4c1fc7f930511fe4c08c7f92ff61fe4bf187f92f981fe4bda87f92f3d1fe4bc3c7f92ee11fe4bacc7f92e851fe4b95c7f92e2a1fe4b7f07f92dce1fe4b6807f92d721fe4b5107f92d161fe4b3a07f92cb91fe4b22c7f92c5d1fe4b0bc7f92c031fe4af547f92ba61fe4ade07f92b4a1fe4ac787f92aef1fe4ab047f92a941fe4a9987f92a381fe4a82c7f929dd1fe4a6b87f929821fe4a54c7f929261fe4a3e07f928cb1fe4a2747f928701fe4a1047f928141fe49f987f927b91fe49e2c7f9275d1fe49cc07f927031fe49b547f926a71fe499e87f9264c1fe4987c7f925f21fe4970c7f925961fe495a07f9253b1fe494347f924e01fe492cc7f924851fe491647f9242b1fe48ff87f923d01fe48e887f923761fe48d207f9231b1fe48bb87f922c01fe48a4c7f922661fe488e07f9220c1fe487787f921b11fe486107f921571fe484a87f920fd1fe483407f920a21fe481d47f920481fe4806c7f91fee1fe47f047f91f941fe47d9c7f91f3a1fe47c387f91ee11fe47ad07f91e871fe479687f91e2d1fe478047f91dd41fe4769c7f91d7b1fe475387f91d211fe473d07f91cc81fe4726c7f91c6f1fe471087f91c151fe46fa47f91bbc1fe46e407f91b641fe46cdc7f91b0b1fe46b787f91ab21fe46a187f91a591fe468b47f91a011fe467547f919a91fe465f47f919511fe464907f918f91fe463347f918a11fe461d47f918491fe460747f917f11fe45f187f9179a1fe45db87f917431fe45c5c7f916ec1fe45b007f916951fe459a87f9163e1fe4584c7f915e81fe456f47f915921fe4559c7f9153c1fe454447f914e61fe452ec7f914901fe451987f9143b1fe450447f913e61fe44ef07f913921fe44d9c7f9133d1fe44c4c7f912e91fe44b007f912961fe449b07f912431fe448647f911f01fe4471c7f9119d1fe445d07f9114b1fe4448c7f910fa1fe443447f910a91fe442047f910591fe440e07f910261fe440507f910071ff43fe87fd0fed1ff43f807fd0fd41ff43f1c7fd0fba1ff43eb87fd0fa11ff43e547fd0f881ff43df07fd0f6f1ff43d8c7fd0f571ff43d287fd0f3e1ff43cc87fd0f261ff43c687fd0f0e1ff43c087fd0ef71ff43bac7fd0edf1ff43b507fd0ec81ff43af47fd0eb11ff43a987fd0e9b1ff43a407fd0e851ff439e87fd0e6f1ff439907fd0e591ff4393c7fd0e441ff438e87fd0e301ff438987fd0e1c1ff438487fd0e081ff437fc7fd0df51ff437b07fd0de31ff437687fd0dd11ff437207fd0dc01ff436dc7fd0daf1ff4369c7fd0da01ff436607fd0d911ff436287fd0d831ff435f47fd0d761ff435c07fd0d6b1ff435947fd0d601ff435707fd0d571ff4354c7fd0d501ff435347fd0d4a1ff435207fd0d461ff435147fd0d441ff435107fd0d451ff435187fd Kq Kq
private theorem nv6F:Done19 44:=
 nad4 44 15 0x1cd08f60730a3c81cb28ee072923a81c948e40721a3801c788dc071a23601c588d20712a3381c3a8ca070b23181c1e8c00703a2f01c008b806fc22d01be08ae06f4a2a81bc28a606ed22881ba689c06e5a2601b8889406de22401b6a88c06d722181b4c88206cfa1f8d7787f935b01fe4d5fc7f935511fe4d4807f934f21fe4d3147f934931fe4d1947f934341fe4d0187f933d81fe4ce9c7f933791fe4cd2c7f933191fe4cbac7f932bd1fe4ca387f9325d1fe4c8bc7f932001fe4c7487f931a11fe4c5c87f931431fe4c4547f930e61fe4c2d47f930861fe4c1607f930291fe4bfe87f92fcb1fe4be707f92f6d1fe4bcf87f92f101fe4bb847f92eb21fe4ba0c7f92e541fe4b8907f92df51fe4b7187f92d971fe4b5a07f92d391fe4b4287f92cdc1fe4b2b47f92c7e1fe4b13c7f92c201fe4afc87f92bc31fe4ae4c7f92b661fe4acd87f92b071fe4ab647f92aaa1fe4a9ec7f92a4d1fe4a8747f929f01fe4a7007f929921fe4a58c7f929351fe4a4147f928d71fe4a2a07f9287a1fe4a12c7f9281c1fe49fb87f927bf1fe49e447f927621fe49ccc7f927051fe49b5c7f926a81fe499e47f9264a1fe498707f925ee1fe496fc7f925911fe495887f925341fe494187f924d81fe492a47f9247b1fe491307f9241e1fe48fc07f923c11fe48e507f923651fe48cd87f923091fe48b687f922ac1fe489f87f922501fe488887f921f31fe487147f921971fe485a47f9213b1fe484347f920df1fe482c47f920831fe481547f920271fe47fe47f91fcb1fe47e747f91f6f1fe47d047f91f131fe47b987f91eb81fe47a287f91e5c1fe478bc7f91e011fe4774c7f91da61fe475e07f91d4b1fe474747f91cf01fe473087f91c941fe4719c7f91c391fe470307f91bdf1fe46ec47f91b841fe46d5c7f91b2a1fe46bf07f91acf1fe46a887f91a751fe469207f91a1b1fe467b47f919c01fe4664c7f919671fe464e87f9190d1fe463807f918b31fe4621c7f9185a1fe460b47f918011fe45f507f917a81fe45dec7f9174f1fe45c887f916f61fe45b287f9169e1fe459c87f916461fe458687f915ee1fe457087f915961fe455a87f9153e1fe4544c7f914e71fe452f07f914901fe451947f9143a1fe4503c7f913e31fe44ee07f9138e1fe44d8c7f913381fe44c347f912e31fe44ae07f9128e1fe449907f912391fe4483c7f911e61fe446f07f911921fe445a07f9113f1fe444587f910ed1fe443107f9109b1fe441e47f910671fe441507f910471ff440e87fd102d1ff440807fd10131ff440187fd0ff91ff43fb47fd0fe01ff43f4c7fd0fc71ff43ee87fd0fad1ff43e847fd0f941ff43e207fd0f7c1ff43dbc7fd0f631ff43d5c7fd0f4b1ff43cfc7fd0f331ff43c9c7fd0f1b1ff43c3c7fd0f031ff43be07fd0eec1ff43b847fd0ed51ff43b287fd0ebe1ff43acc7fd0ea81ff43a747fd0e921ff43a207fd0e7d1ff439c87fd0e681ff439747fd0e531ff439247fd0e3f1ff438d47fd0e2b1ff438887fd0e181ff4383c7fd0e061ff437f47fd0df41ff437ac7fd0de31ff4376c7fd0dd31ff4372c7fd0dc31ff436f07fd0db51ff436b87fd0da71ff436807fd0d9a1ff436507fd0d8f1ff436287fd0d851ff436007fd0d7c1ff435e07fd0d751ff435c87fd0d701ff435b87fd0d6c1ff435b07fd0d6b1ff435b07fd Kq Kq
private theorem nv6G:Done19 45:=
 nad4 45 15 0x1d2c914074724401d0e90c074024201cf0902073823f81cd28fa0730a3d01cb28f0072923b01c968e80721a3881c788de071a23681c5a8d60712a3401c3a8cc070b23201c1c8c40703a2f81bfe8ba06fc22d81be08b206f4a2b01bc28a806ed22901ba48a006e5a268f8bc8213dfb2084f7088213d8d2084f5548213d202084f3ac8213cb22084f1f48213c452084f0408213bda2084ee888213b6d2084ecdc8213aff2084eb288213a942084e97c8213a262084e7c482139bb2084e614821394d2084e45c82138e12084e2b082138762084e0f482138082084df48821379c2084dd9882137302084dbe882136c42084da3882136582084d88882135eb2084d6d4821357f2084d52482135132084d37482134a62084d1c0821343a2084d01082133cf2084ce6482133632084ccb082132f62084cb04821328b2084c95082132202084c7a482131b32084c5f882131482084c44482130dc2084c29882130712084c0e882130052084bf3c8212f9a2084bd8c8212f2e2084bbe08212ec32084ba348212e572084b8888212dec2084b6dc8212d812084b52c8212d162084b3848212cab2084b1d48212c3f2084b0288212bd42084ae7c8212b6a2084acd08212aff2084ab288212a952084a97c8212a2a2084a7d082129c02084a62882129552084a48082128ea2084a2d482128802084a12c821281620849f8082127ac20849ddc821274120849c3482126d820849a8c821266e208498e482126042084973c821259a208495948212531208493f082124c72084924c821245e208490a482123f420848f00821238b20848d5c821232220848bb882122ba20848a1482122512084887082121e8208486d082121802084852c82121172084838c82120af208481ec82120472084804c8211fdf20847eac8211f7720847d0c8211f0f20847b708211ea8208479d08211e41208478348211dd9208476988211d73208474fc8211d0c208473608211ca5208471c88211c3f208470308211bd920846e988211b7320846d008211b0e20846b6c8211aa8208469d88211a432084684482119df208466b0821197a2084652082119162084639082118b220846200821184f2084607482117ec20845ee8821178920845d60821172720845bd882116c520845a508211664208458cc82116032084574882115a2208456288211574208455788211547208454c4821151b2084541482114ef2084536482114c3208452b882114982084520c821146d208451608211447209450d8825142520945050825140320944fc882513e120944f4482513c020944ebc825139f20944e38825137e20944db8825135e20944d34825133d20944cb4825131d20944c3882512fe20944bb882512df20944b3c82512c020944ac482512a220944a4c8251284209449d4825126720944960825124a209448f0825122e2094488082512122094481482511f7209447a882511dd2094474082511c4209446dc82511ab2094467c825119320944620825117d209445c4825116720944570825115220944520825113f209444d8825112d20944490825111c20944454825110d2094441c8251100209443ec82510f5209443c482510ed209443a48251102209c43ec82710f6209c43c082710ec209c439c82710e4209c438082710de209c437082710db209c4368827 Kq Kq
private theorem nv6H:Done19 46:=
 nad4 46 16 0x76224c81d7892e075aa4a81d5a926075324801d3c91c074b24601d1e9120743a4381d0090a073c24181ce09000734a3f01cc28f8072d23d01ca48ee072523a81c868e6071da3801c688dc071623601c4a8d4070ea3381c2a8ca070723181c0c8c206ff22f01bee8b83f582084fc888213ee82084fac88213e782084f9088213e0c2084f74c8213d9c2084f58c8213d2c2084f3d88213cbc2084f2188213c4f2084f0588213bdf2084eea48213b722084ece08213b022084eb2c8213a942084e96c8213a242084e7b482139b62084e5fc82139462084e43c82138d72084e28082138692084e0c882137fb2084df10821378d2084dd58821371e2084db9c82136b02084d9e082136412084d82882135d32084d66c82135642084d4b082134f52084d2fc82134882084d14482134192084cf8882133ac2084cdd0821333d2084cc1c82132cf2084ca6082132622084c8a882131f32084c6f482131852084c53c82131182084c38482130aa2084c1d0821303c2084c0188212fce2084be608212f622084bca88212ef42084baf48212e872084b93c8212e192084b7888212dac2084b5d48212d3e2084b41c8212cd12084b2688212c642084b0b48212bf72084af008212b8a2084ad508212b1d2084ab9c8212ab02084a9e88212a442084a83482129d72084a684821296a2084a4d082128fe2084a32082128912084a170821282620849fbc82127b920849e0c821274d20849c5c82126e120849aac8212675208498fc821260920849750821259e208495a08212532208493f482124c720849244821245b2084909882123f020848eec821238520848d40821231a20848b9482122af208489e882122452084883c82121da208486948212170208484e8821210520848340821209b20848198821203120847ff48211fc820847e4c8211f5e20847ca48211ef520847b008211e8b2084795c8211e22208477b88211dba208476148211d51208474748211ce9208472d48211c80208471348211c1920846f948211bb120846df48211b4a20846c588211ae320846abc8211a7c208469208211a152084678882119af208465f082119492084645c82118e4208462c4821187f20846130821181a20845fa082117b620845e10821175220845c8082116ee20845af4821168c208459688211629208457e082115e02084572482115b22084566c8211585208455b8821155720845504821152b2084545082114fe208453a082114d2208452f482114a7208452588251484209451cc8251462209451448251440209450bc825141e2094503482513fc20944fac82513db20944f2882513b920944ea4825139920944e20825137820944da0825135820944d20825133820944ca4825131920944c2482512fa20944bac82512db20944b3082512bd20944abc82512a020944a448251283209449d4825126620944964825124b209448f482512302094488882512152094482082511fb209447bc82511e32094475c82511cb209446fc82511b4209446a4825119e2094464c8251189209445fc8251175209445b082511632094456c82511532094452c8251144209444f48251137209444c4825112b2094449c8251123209444fc8271138209c44c8827112c209c44988271121209c44748271119209c44548271112209c4440827 Kq Kq
private theorem nv6I:Done19 47:=
 nad4 47 16 0x77925401dd494c077125201db69440769a4f81d9693a076224d81d78930075a24b01d5a9280752a4881d3a91e074b24681d1c9160743a4401cfe90c073ba4201ce0902073423f81cc28fa072ca3d81ca28f00724a3b01c848e8071d23881c668de0715a3681c468d6408120850124821400f2084ff608213f9d2084fd988213f2e2084fbd08213ebc2084fa088213e4a2084f8488213dd82084f6808213d682084f4b88213cf62084f2f88213c862084f1308213c142084ef708213ba42084eda48213b312084ebe48213ac12084ea248213a4f2084e85882139de2084e698821396e2084e4d882138fd2084e314821388d2084e150821381c2084df8c82137ab2084ddcc821373a2084dc0882136c92084da4482136582084d88082135e72084d6c482135782084d4fc82135072084d33882134972084d17c82134262084cfbc82133b62084cdf882133472084cc3882132d52084ca7882132652084c8b882131f52084c6f882131852084c53882131152084c37882130a52084c1b882130362084bff88212fc62084be3c8212f572084bc7c8212ee72084babc8212e782084b9008212e082084b7408212d982084b5848212d292084b3c88212cba2084b2088212c4b2084b0508212bdc2084ae908212b6d2084acd88212afe2084ab1c8212a902084a9608212a202084a7a482129b22084a5ec82129432084a43082128d52084a27882128672084a0c082127f920849f04821278a20849d4c821271c20849b9482126ae208499dc82126402084982482125d3208496708212565208494b882124f820849304821248a20849150821241d20848f9c82123b020848de4821234320848c3482122d620848a80821226a208488cc82121fd2084871c82121912084856c8212125208483bc82120b92084820c821204d2084805c8211fe120847eb08211f7620847d008211f0b20847b548211ea0208479a88211e35208477fc8211dca208476548211d60208474ac8211cf6208473048211c8c2084715c8211c2220846fb88211bb920846e148211b5020846c708211ae720846acc8211a7f2084692c8211a172084678c82119af208465f082119482084645082118e1208462b8821187b2084611c821181420845f8882117af20845df0821174a20845c5c82116e520845acc82116812084593c82116362084587c8211607208457c082115d92084570882115ab20845650821157d208455988211550208454e482115232084543482114f72084539482514d42094530882514b12094527c825148e209451f4825146c2094516c825144a209450e482514282094505c825140620944fd882513e520944f5482513c420944ed082513a420944e4c825138320944dcc825136420944d50825134420944cd4825132520944c58825130720944be082512e920944b6882512cb20944af482512ae20944a80825129220944a108251276209449a4825125b209449388251241209448d082512282094486c825120f2094480c82511f7209447b082511e12094475882511cb2094470482511b7209446b482511a42094466c8251192209446288251182209445ec8251174209445b882511682094458c825115e209445f88271177209c45c08271169209c458c827115d209c45608271153209c453c827114c209c4524827 Kq Kq
theorem noY9:nac3 43 47:=(nac3.extend (nac3.extend nv6E.seed nv6F.seed) (nac3.extend nv6G.seed (nac3.extend nv6H.seed nv6I.seed)))
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv6i:Done19 23:=
 nad4 23 93 0x156e69005589a30155468805529a18153c682054c19f8152467a054619d8150a672054019c014f266c053999a014da6640533998014c265c052d996814a865605271948149064e052119281478646051b19101460640051518f01446638050f18d0142e630050898b873e87d11ce41f44732c7d11cb41f44726c7d11c851f4471b87d11c551f4470f87d11c251f4470387d11bf81f446f787d11bc71f446ec47d11b971f446e007d11b6a1f446d4c7d11b391f446c887d11b0b1f446bd07d11ada1f446b0c7d11aac1f446a547d11a7e1f4469907d11a4d1f4468d87d11a1f1f44681c7d119f01f4467647d119c11f4466a87d119931f4465ec7d119641f4465307d119341f4464747d119051f4463b87d118d61f4462f87d118a61f44623c7d118791f4461847d118491f4460c87d1181a1f4460107d117ec1f442cf46190b3318642c9c6190b1c18642c446190b0618642be86190af018642b946190ada18642b3c6190ac418642ae46190aae18642a8c6190a9818642a306190a82186429dc6190a6c186429846190a56186429306190a40186428d46190a2a186428806190a151864282461909fe186427cc61909e81864277861909d31864272061909bd186426cc61909a818642674619099218642618619097c186425c4619096618642570619095118642514619093b186424c061909251864246861909101864241461908fa186423bc61908e51864236861908cf1864231061908b9186422bc61908a418642264619088f186422106190879186421bc619086418642164619084e186421106190839186420bc619082418642064619080f1864201061907f918641fbc61907e418641f6861907cf18641f1461907ba18641ec061907a518641e68619079018641e14619077b18641dc0619076618641d6c619075118641d1c619073c18641cc8619072718641c74619071218641c2061906fe18641bcc61906e918641b7861906d418641b2861906c018641ad861906ab18641a84619069718641a346190683186419e0619066e18641990619065a186419406190645186418ec61906311864189c619061d1864184c6190609186417fc61905f5186417ac61905e11864175c61905cd1864170c61905b9186416c061905a618641670619059218641620619057f186415d4619056b186415846190557186415386190544186414ec61905311864149c619051e18641450619050b1864140461904f8186413b861904e51864136c61904d218641324619 Kq Kq
private theorem nv6j:Done19 24:=
 nad4 24 90 0x5721ab015ba6aa056b1a9815a26a205651a78158869a055f1a58157069205589a38155868c05529a20153c684054c9a00152467c054699e0150c674053f99c014f466e053999a814da6660533998814c265e052d196814aa6580527195014906500521193014786481dde1f44771c7d11dac1f4476587d11d7b1f4475907d11d4d1f4474c87d11d1b1f4474047d11ce91f4473487d11cb81f4472807d11c891f4471b87d11c571f4470fc7d11c271f4470347d11bf51f446f747d11bc61f446eac7d11b931f446dec7d11b631f446d2c7d11b311f446c647d11b011f446ba47d11ad01f446ae07d11aa01f446a207d11a701f44695c7d11a3f1f44689c7d11a0e1f4467d87d119de1f4467147d119ad1f4466507d1197b1f44658c7d1194a1f4464d07d1191b1f44640c7d118ea1f4463447d118bb1f4462887d118891f4461c87d118591f4461007d1182a1f4460447d117f81f445f847d117c81f445ec47d117971f445e007d117671f445d407d117371f445c7c7d117061f445bbc7d116d71f445af87d116a71f445a3c7d116781f4459787d116461f4458bc7d116171f4457fc7d115e61f4457387d115b61f4456787d115861f4455b87d115561f4454f87d115281f4454407d114f81f44537c7d114c71f4452c07d114981f4452007d114691f4451447d114381f4450847d114091f444fc87d113d91f444f087d113ab1f444e487d1137b1f444d907d1134c1f444cd07d1131c1f444c147d112ed1f444b587d112be1f444a987d1128f1f4449dc7d112601f4449247d112311f4448647d112021f4447a87d111d41f4446f07d111a51f4446387d111761f44457c7d111471f4444c07d111191f4444087d110eb1f44434c7d110bc1f4442947d1108d1f4441dc7d1105f1f4441207d110311f44406c7d110031f443fb07d10fd61f443efc7d10fa81f443e447d10f7a1f443d8c7d10f4c1f443cd87d10f1f1f443c207d10ef11f443b6c7d10ec41f443ab87d10e971f443a047d10e6a1f4439507d10e3d1f44389c7d10e101f4437e87d10de41f4437387d10db81f4436847d10d8b1f4435d47d10d5f1f4435247d10d331f4434747d10d081f4433c87d10cdc1f4433187d10cb11f44326c7d10c851f4431c07d10c5b1f4431147d10c301f4430687d105d61904173064105c1190416d864105ab1904168064105961904162c6410580190415d8641056b1904158064105561904152c6410540190414d8641052b190414846410516190414306410501190413d864104ec19041384641 Kq Kq
private theorem nv6k:Done19 25:=
 nad4 25 87 0x16206ca05849b1816066c2057e9af815ee6ba05781ad815d46b405721ac015ba6ac056b9aa015a26a405651a80158869c055f1a60157069405589a40155668c05529a28153c686054c9a08152467e054619e8150a676054019d014f2670053999b014d8668053399907b0c7d11eab1f447a407d11e781f4479747d11e451f4478b47d11e111f4477e47d11dde1f4477187d11dae1f4476487d11d7a1f4475887d11d461f4474b87d11d161f4473f47d11ce21f4473247d11cb11f4472607d11c7c1f4471907d11c4b1f4470c87d11c1a1f446ff87d11be51f446f307d11bb31f446e687d11b811f446da07d11b4f1f446cd87d11b1d1f446c107d11aeb1f446b487d11ab81f446a7c7d11a861f4469b47d11a531f4468e87d11a201f44681c7d119f01f4467587d119bd1f44668c7d119891f4465c87d119581f4464fc7d119271f4464387d118f41f4463707d118c21f4462a07d118911f4461dc7d1185f1f4461147d1182d1f44604c7d117fb1f445f847d117c91f445ebc7d117961f445df87d117641f445d307d117331f445c6c7d117011f445ba07d116d01f445adc7d1169e1f445a107d1166b1f44594c7d1163a1f4458847d116081f4457bc7d115d71f4456fc7d115a61f4456347d115741f44556c7d115441f4454ac7d115111f4453e87d114e01f44531c7d114af1f4452587d1147e1f4451947d1144d1f4450d47d1141b1f44500c7d113eb1f444f4c7d113b91f444e847d113891f444dc07d113581f444cfc7d113271f444c387d112f61f444b787d112c61f444ab47d112941f4449f47d112641f4449307d112331f4448707d112041f4447ac7d111d31f4446ec7d111a31f44462c7d111731f44456c7d111421f4444a87d111121f4443e87d110e21f4443287d110b21f4442687d110831f4441a87d110521f4440ec7d110231f44402c7d10ff31f443f707d10fc41f443eb07d10f951f443df47d10f651f443d347d10f361f443c787d10f071f443bbc7d10ed81f443b007d10ea91f443a487d10e7b1f44398c7d10e4c1f4438d47d10e1e1f4438187d10def1f4437607d10dc11f4436a87d10d931f4435f07d10d651f4435387d10d381f4434847d10d0a1f4433cc7d10cdd1f4433187d10caf1f4432647d10c821f4431b07d10c561f4430fc7d10c291f44304c7d10bfd1f442f9c7d10bd01f442eec7d10ba51f442e3c7d10b791f442d8c7d10b4e1f442ce07d10b231f442c347d10af81f442b8c7d10ace1f442ae47d1054719a414ec669053019a41490669051919a41434669050119a413d8669 Kq Kq
private theorem nv6l:Done19 26:=
 nad4 26 83 0x16786e6059b1b88165e6de05949b6816466d6058e1b48162c6d005881b3016126c805819b1015fa6c0057b1af015e06b805749ad015c86b2056e9ab815ac6aa05681a9815946a205621a78157a69a055b9a58156069205559a38154868a054f1a20152e68405489a007ea47d11f901f447dd07d11f5c1f447cfc7d11f271f447c387d11ef21f447b647d11ebd1f447a907d11e8b1f4479b87d11e551f4478f07d11e201f44781c7d11ded1f4477507d11db81f4476787d11d851f4475b07d11d4f1f4474d87d11d1c1f44740c7d11ce91f4473307d11cb31f4472647d11c7f1f4471987d11c4c1f4470c87d11c181f446ff87d11be41f446f287d11bb01f446e587d11b7c1f446d887d11b481f446cb47d11b131f446be47d11adf1f446b107d11aac1f446a487d11a781f4469747d11a431f4468ac7d11a101f4467d47d119dd1f4467087d119a81f44663c7d119751f4465687d119411f44649c7d1190e1f4463cc7d118da1f4462fc7d118a61f4462307d118731f4461607d1183f1f4460947d1180a1f445fc47d117d81f445efc7d117a41f445e287d117711f445d607d1173e1f445c8c7d117091f445bc07d116d61f445af47d116a31f445a247d1166f1f44595c7d1163d1f4458907d1160a1f4457c07d115d71f4456f47d115a31f44562c7d115711f44555c7d1153e1f4454907d1150b1f4453c47d114d81f4452fc7d114a51f4452307d114731f4451647d1143f1f4450987d1140d1f444fcc7d113da1f444f047d113a71f444e387d113751f444d707d113431f444ca47d113101f444bdc7d112de1f444b147d112ab1f444a4c7d1127a1f4449807d112471f4448b87d112161f4447f47d111e41f44472c7d111b21f4446647d1117f1f4445987d1114e1f4444d47d1111b1f44440c7d110eb1f4443447d110b91f4442807d110871f4441bc7d110561f4440f47d110241f4440307d10ff31f443f6c7d10fc21f443ea47d10f911f443de47d10f601f443d207d10f2f1f443c5c7d10eff1f443b987d10ece1f443ad87d10e9e1f443a187d10e6d1f4439547d10e3d1f4438947d10e0d1f4437d47d10ddd1f4437147d10dad1f4436547d10d7d1f4435947d10d4e1f4434d87d10d1f1f44341c7d10cef1f4433607d10cc01f4432a47d10c911f4431e87d10c631f44312c7d10c341f4430747d10c061f442fbc7d10bd81f442f047d10baa1f442e4c7d10b7c1f442d947d10b4f1f442ce07d10b221f442c2c7d10af51f442b7c7d10ada1f542b587d50ad11f542b347d505521a44151469105391a4414b0691051f1a44144c69105061a4413e8691 Kq Kq
private theorem nv6m:Done19 27:=
 nad4 27 80 0x5b49c0816c46fe05ae1be816ac6f805a79bd016906f005a19bb016786e8059a9b90165e6e005941b7016446d8058e1b50162a6d005879b3816106ca05811b1815f86c2057a9af815de6ba05741ad815c46b2056e1ab815ac6aa05679a9815926a405611a80157869c20901f4481dc7d1205a1f4481047d120231f4480287d11ff01f447f4c7d11fb91f447e707d11f831f447da47d11f4c1f447cc87d11f181f447be87d11ee01f447b187d11eac1f447a3c7d11e751f4479687d11e401f44788c7d11e091f4477b87d11dd41f4476e47d11d9c1f4476047d11d671f4475307d11d321f44745c7d11cfc1f4473847d11cc71f4472b07d11c911f4471d87d11c5b1f4471007d11c251f4470287d11bef1f446f507d11bb91f446e787d11b831f446da87d11b4f1f446ccc7d11b181f446bf47d11ae41f446b207d11aad1f446a507d11a781f4469747d11a431f4468a07d11a0c1f4467cc7d119d71f4466f87d119a21f4466207d1196d1f44654c7d119371f4464747d119011f44639c7d118cd1f4462c87d118981f4461f47d118631f44611c7d1182d1f44604c7d117f91f445f787d117c21f445ea07d1178d1f445dcc7d117581f445cf87d117231f445c247d116f01f445b547d116ba1f445a807d116851f4459ac7d116511f4458d87d1161c1f4458047d115e61f4457347d115b21f4456607d1157d1f44558c7d115491f4454b87d115141f4453ec7d114e11f4453147d114ab1f4452447d114771f4451747d114431f4450a07d1140e1f444fd07d113db1f444f007d113a61f444e307d113721f444d607d1133e1f444c907d1130a1f444bc07d112d61f444af07d112a21f444a207d1126f1f4449547d1123b1f4448847d112071f4447b47d111d31f4446e87d1119f1f4446147d1116c1f44454c7d111381f44447c7d111051f4443b07d110d21f4442e47d1109f1f4442147d1106b1f4441487d110391f44407c7d110061f443fb07d10fd31f443ee87d10fa01f443e1c7d10f6d1f443d547d10f3b1f443c887d10f081f443bbc7d10ed61f443af47d10ea41f443a2c7d10e721f4439647d10e401f44389c7d10e0e1f4437d47d10ddc1f4437107d10dab1f4436487d10d791f4435847d10d481f4434bc7d10d171f4433f87d10ce61f4433347d10cb51f4432707d10c841f4431b07d10c531f4430ec7d10c231f44302c7d10bf31f442f6c7d10bc31f442eac7d10b931f442df07d10b641f442d347d10b351f442c787d10b061f442c047d50afc1f542bdc7d50af11f542bb47d50ae81f542b8c7d50ade1f54155c6b9054a1ae414f06b9052f1ae414846b905141ae414186b9 Kq Kq
theorem noY4:nac3 23 27:=(nac3.extend (nac3.extend nv6i.seed nv6j.seed) (nac3.extend nv6k.seed (nac3.extend nv6l.seed nv6m.seed)))
end Aster71.Layers
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
private theorem nv6n:Done19 28:=
 nad4 28 76 0x5cb1c80171e71c05c41c60170471405bd9c4016ea70c05b79c2016d070405b09c0016b66fc05aa1be0169c6f405a41bc816826ee059d9ba816686e605969b88164e6de05901b6816346d6058a1b48161c6ce05839b2816026c6057d1b0815e86be05769ae815ce6b821791f44857c7d121411f44849c7d121091f4483b87d120d41f4482d87d1209b1f4481f47d120631f4481207d1202a1f44803c7d11ff41f447f587d11fbb1f447e807d11f851f447d9c7d11f4c1f447cc47d11f161f447be07d11edc1f447b047d11ea61f447a2c7d11e6c1f4479447d11e351f4478687d11dfe1f44778c7d11dc71f4476b07d11d901f4475d07d11d591f4474f47d11d211f4474147d11ce91f4473387d11cb21f4472587d11c7a1f4471787d11c421f4470a07d11c0c1f446fc07d11bd41f446ee07d11b9e1f446e047d11b651f446d2c7d11b2f1f446c487d11af81f446b707d11abf1f446a947d11a881f4469b87d11a511f4468dc7d11a1a1f4468007d119e31f4467207d119ac1f4466447d119761f4465647d1193e1f44648c7d119081f4463b07d118d11f4462d47d1189a1f4461fc7d118621f44611c7d1182c1f4460407d117f51f445f647d117be1f445e8c7d117891f445db47d117511f445cd87d1171a1f445c007d116e41f445b247d116ae1f445a487d116771f4459707d116401f4458987d1160a1f4457bc7d115d41f4456e07d1159e1f44560c7d115681f4455307d115311f4454587d114fb1f4453807d114c51f4452a87d1148f1f4451cc7d114591f4450f87d114231f44501c7d113ed1f444f487d113b71f444e707d113811f444d9c7d1134b1f444cc47d113161f444bec7d112e11f444b187d112ab1f444a407d112751f44496c7d112401f4448947d1120a1f4447bc7d111d51f4446ec7d111a01f4446147d1116b1f4445407d111361f44446c7d111011f4443987d110cb1f4442c47d110971f4441f47d110621f4441207d1102d1f44404c7d10ff91f443f787d10fc41f443ea87d10f901f443dd87d10f5b1f443d047d10f271f443c347d10ef31f443b647d10ebf1f443a947d10e8b1f4439c47d10e571f4438f47d10e241f4438287d10df01f4437587d10dbd1f44368c7d10d891f4435c07d10d561f4434f07d10d231f4434287d10cf01f44335c7d10cbd1f4432907d10c8b1f4431c87d10c581f4430fc7d10c261f4430347d10bf41f442f6c7d10bc21f442ea87d10b911f442de07d10b601f442d1c7d10b2f1f442ca47d50b231f542c747d50b171f542c487d50b0c1f542c1c7d50b011f542bf07d50af71f542bc87d505661b8415606e105491b8414ec6e1052d1b84147c6e105101b8414086e1 Kq Kq
private theorem nv6o:Done19 29:=
 nad4 29 71 0x178473c05dd9ce0176a73405d79cc0175072c05d09ca0173672605ca1c88171a71c05c39c68170071605bd1c4816e870e05b69c2816ce70605b01c0816b26fe05a99be816986f605a31bc8167e6ee059c9ba816646e605961b88164a6de058f9b6816306d605891b50898c7d122481f4488a47d1220e1f4487bc7d121d41f4486e07d1219a1f4485f87d1215f1f4485107d121281f4484247d120ee1f4483487d120b31f44825c7d1207b1f44817c7d120401f4480907d120081f447fb07d11fcd1f447ec47d11f951f447de47d11f5d1f447cf87d11f211f447c147d11ee91f447b307d11eb01f447a507d11e771f4479687d11e3e1f4478847d11e051f4477a07d11dcb1f4476bc7d11d921f4475d47d11d581f4474ec7d11d1f1f4474087d11ce71f4473287d11cad1f4472407d11c731f4471607d11c3b1f4470787d11c031f446f987d11bc91f446eb87d11b901f446dcc7d11b581f446ce87d11b1f1f446c087d11ae61f446b247d11aad1f446a407d11a741f44695c7d11a3b1f44687c7d11a021f4467987d119ca1f4466b87d119901f4465d07d119581f4464f07d119201f44640c7d118e61f4463287d118ae1f4462487d118761f4461647d1183d1f4460887d118061f445fa47d117cd1f445ec07d117951f445de07d1175c1f445d047d117241f445c1c7d116ec1f445b3c7d116b41f445a5c7d1167b1f4459807d116431f44589c7d1160b1f4457c07d115d31f4456dc7d1159b1f4455fc7d115631f44551c7d1152b1f44543c7d114f31f4453607d114bc1f4452807d114841f4451a07d1144c1f4450c47d114151f444fe47d113de1f444f047d113a61f444e287d1136f1f444d4c7d113371f444c707d113001f444b907d112c81f444ab07d112911f4449d47d1125a1f4448f87d112231f44481c7d111ec1f4447407d111b51f4446687d1117e1f44458c7d111471f4444b07d111101f4443d47d110da1f4442f87d110a31f4442207d1106d1f4441447d110361f44406c7d110001f443f947d10fca1f443eb87d10f931f443de07d10f5d1f443d087d10f271f443c347d10ef11f443b5c7d10ebc1f443a847d10e861f4439ac7d10e501f4438d87d10e1b1f4438007d10de61f44372c7d10db01f4436587d10d7b1f4435847d10d461f4434b07d10d121f4433dc7d10cdd1f44330c7d10ca81f4432387d10c741f4431687d10c401f4430987d10c0c1f442fc87d10bd91f442efc7d10ba51f442e307d10b721f442d647d10b521f542d307d50b451f542cfc7d50b391f542cc87d50b2c1f542c987d50b201f542c687d50b141f542c387d50b091f542c0c7d50afe1f54159070905551c24151870905371c2414a070905191c24142870904fc1c2413b4709 Kq Kq
private theorem nv6q:Done19 30:=
 nad4 30 66 0x5f79d6817d075605f09d4817b674e05ea1d28179a74605e39d08178073e05dc9ce8176673605d61cc8174c72e05cf9ca8173272605c91c88171671e05c29c6816fc71605bb9c4816e270e05b51c2816c870605ae9c0816ae6fe05a81be816946f605a19bc8167a6ee234e1f448cc87d123121f448bd87d122d61f448ae87d1229e1f4489f87d122621f4489087d122261f4488247d121ea1f4487347d121b01f4486447d121741f44855c7d1213b1f44846c7d120fe1f4483847d120c41f4482907d120871f4481a87d1204d1f4480c07d120101f447fcc7d11fd61f447ee07d11f9b1f447df87d11f611f447d0c7d11f261f447c207d11eeb1f447b347d11eb01f447a487d11e751f44795c7d11e391f4478707d11dfe1f4477807d11dc21f44769c7d11d891f4475ac7d11d4d1f4474bc7d11d141f4473d87d11cd81f4472f07d11c9e1f4472007d11c641f4471147d11c271f44702c7d11bed1f446f447d11bb21f446e587d11b781f446d6c7d11b3d1f446c847d11b021f446b987d11ac91f446aa87d11a8e1f4469c47d11a541f4468d87d11a191f4467f07d119df1f4467087d119a31f4466187d119691f4465307d1192f1f4464487d118f51f4463607d118bc1f4462787d118811f4461907d118461f4460a87d1180d1f445fbc7d117d31f445ed87d117981f445df07d1175e1f445d087d117241f445c207d116eb1f445b387d116b11f445a507d116781f4459687d1163d1f4458807d116041f44579c7d115ca1f4456b47d115901f4455cc7d115571f4454e87d1151d1f4454007d114e41f44531c7d114ab1f4452347d114711f4451547d114371f44506c7d113fe1f444f887d113c51f444ea47d1138c1f444dc07d113531f444cd87d1131a1f444bf47d112e11f444b107d112a81f444a307d1126f1f4449487d112361f4448687d111fd1f4447847d111c51f4446a07d1118c1f4445c07d111531f4444dc7d1111b1f4443fc7d110e31f4443187d110aa1f4442387d110721f4441587d1103a1f4440787d110021f443f987d10fca1f443eb87d10f921f443dd87d10f5a1f443cf87d10f221f443c187d10eeb1f443b3c7d10eb31f443a5c7d10e7c1f4439807d10e441f4438a47d10e0d1f4437c87d10dd61f4436ec7d10d9f1f4436107d10d681f4435347d10d321f44345c7d10cfb1f4433807d10cc51f4432a87d10c8f1f4431d07d10c591f4430f87d10c231f4430247d10bee1f442f4c7d10bb91f442e787d10b841f442df47d50b761f542dbc7d50b681f542d847d50b5a1f542d507d50b4d1f542d187d50b401f542ce47d50b331f542cb07d50b261f542c807d50b1a1f542c4c7d50b0d1f5415b8731055e1cc4153c731053f1cc414c073105211cc4144873105031cc413d073104e51cc4135c731 Kq Kq
private theorem nv6r:Done19 31:=
 nad4 31 61 0x1838776060a9dc8181c76e06041da8180276605fd1d8817e875e05f69d6817cc75605f01d4817b274e05e91d28179674605e21d08177c73e05db9ce8176073605d51cc8174672e05ce9ca8172c72605c81c88171271e05c11c6816f671605ba9c4816dc70e05b41c2890e87d1241d1f448ff47d123e01f448efc7d123a21f448e147d123641f448d1c7d123261f448c247d122ec1f448b2c7d122ae1f448a407d1226f1f4489487d122341f44885c7d121f61f4487607d121ba1f4486747d1217c1f4485787d121401f4484887d121041f44838c7d120c51f44829c7d120891f4481ac7d1204d1f4480b87d120101f447fc87d11fd31f447ed47d11f971f447de07d11f5a1f447cec7d11f1d1f447bf87d11ee01f447b047d11ea21f447a107d11e671f4479247d11e2a1f44782c7d11dec1f4477407d11db11f4476487d11d751f4475587d11d371f4474687d11cfb1f4473707d11cbf1f4472807d11c831f4471907d11c471f44709c7d11c0a1f446fac7d11bce1f446eb87d11b911f446dcc7d11b541f446cd87d11b191f446bec7d11adc1f446af87d11aa01f446a087d11a641f4469147d11a271f4468247d119eb1f4467347d119af1f4466447d119731f4465587d119381f4464687d118fb1f4463747d118c01f4462887d118841f4461987d118481f4460a87d1180c1f445fb87d117d11f445ec87d117951f445ddc7d117591f445cec7d1171e1f445c007d116e11f445b107d116a61f445a207d1166b1f4459347d1162f1f4458447d115f41f44575c7d115b91f44566c7d1157d1f4455807d115421f4454907d115061f4453a47d114cc1f4452b87d114901f4451cc7d114561f4450e07d1141b1f444ff47d113e01f444f087d113a41f444e1c7d1136a1f444d307d1132e1f444c447d112f41f444b587d112b91f444a707d1127f1f4449887d112441f44489c7d1120a1f4447b07d111cf1f4446c87d111951f4445dc7d1115a1f4444f47d111201f44440c7d110e61f4443247d110ac1f44423c7d110721f4441547d110381f44406c7d10ffe1f443f887d10fc51f443ea07d10f8b1f443db87d10f511f443cd47d10f181f443bec7d10edf1f443b087d10ea51f443a247d10e6c1f4439407d10e331f44385c7d10dfb1f4437787d10dc21f4436947d10d891f4435b47d10d511f4434d47d10d191f4433f47d10ce11f4433147d10ca91f4432347d10c711f4431547d10c3a1f4430787d10c031f442f9c7d10bcc1f442ec47d10ba91f542e847d50b9a1f542e4c7d50b8b1f542e107d50b7d1f542dd47d50b6e1f542d9c7d50b601f542d647d50b521f542d2c7d50b441f542cf47d50b371f542cc07d50b2a1f542c8c7d50b1d1f542c5c7d50b101f54155c75905481d6414e075905281d641464759050e1d64142475905041d6413fc75904fb1d6413dc759 Kq Kq
private theorem nv6s:Done19 32:=
 nad4 32 55 0x189279406211e40187678c061a1e20185a78406131e00184077c060c9de0182477406061dc0180a76c05ff1d9817f076405f89d8017d475c05f19d6017b875205eb1d40179e74a05e49d20178274205dd9d00176873a05d71ce0174e73205d01cc0173272a05c99c98949c7d125091f4493a07d124ca1f4492a47d1248b1f4491b47d1244b1f4490b47d1240b1f448fb47d123cf1f448eb47d1238f1f448dc47d1234f1f448cc47d123121f448bd07d122d21f448acc7d122951f4489d87d122541f4488d87d122171f4487e07d121d91f4486dc7d121981f4485e47d1215a1f4484ec7d1211c1f4483f47d120de1f4482fc7d120a01f4482007d120611f4481087d120221f44800c7d11fe41f447f107d11fa51f447e147d11f661f447d187d11f291f447c247d11ee91f447b287d11eaa1f447a347d11e6d1f4479347d11e2f1f44783c7d11df01f4477487d11db21f4476487d11d741f4475507d11d361f4474587d11cf81f4473607d11cba1f4472647d11c7b1f44716c7d11c3d1f4470787d11bfe1f446f7c7d11bc11f446e887d11b821f446d8c7d11b451f446c987d11b071f446b9c7d11ac81f446aa47d11a8a1f4469ac7d11a4c1f4468b47d11a0e1f4467c47d119d21f4466cc7d119931f4465d07d119561f4464dc7d119181f4463e87d118db1f4462ec7d1189d1f4461f87d118601f4461007d118221f4460107d117e41f445f187d117a71f445e247d117691f445d2c7d1172c1f445c387d116ef1f445b407d116b21f445a4c7d116741f4459587d116371f4458647d115fa1f4457707d115bd1f44567c7d115801f4455887d115431f4454907d115061f4453a07d114c91f4452ac7d1148d1f4451b87d114501f4450c47d114131f444fd07d113d61f444ee07d113991f444dec7d1135d1f444cf87d113201f444c087d112e41f444b187d112a81f444a247d1126b1f4449347d1122f1f4448447d111f31f4447507d111b71f4446647d1117b1f4445747d1113f1f4444847d111031f4443947d110c71f4442a47d1108b1f4441b47d1104f1f4440c87d110141f443fd87d10fd81f443eec7d10f9d1f443dfc7d10f621f443d107d10f271f443c247d10eeb1f443b387d10eb11f443a4c7d10e761f4439607d10e3b1f4438787d10e001f44378c7d10dc61f4436a47d10d8c1f4435bc7d10d521f4434d47d10d181f4433ec7d10cde1f4433087d10ca51f4432207d10c6c1f44313c7d10c331f44305c7d10bfb1f442f787d10bd61f542f387d50bc61f542efc7d50bb71f542ebc7d50ba71f542e7c7d50b981f542e407d50b891f542e047d50b7a1f542dc87d50b6b1f542d907d50b5d1f542d547d50b4e1f542d1c7d50b411f542ce87d50b331f542cb07d50b261f542c807d50b191f542c4c7d5055b1e04155878105511e04153078105471e04150c781053f1e0414ec78105381e0414d478105331e0414c4781 Kq Kq
theorem noY5:nac3 28 32:=(nac3.extend (nac3.extend nv6n.seed nv6o.seed) (nac3.extend nv6q.seed (nac3.extend nv6r.seed nv6s.seed)))
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
theorem scalar_embed(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Function.Injective
   (MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)):=
 MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial k) E)
variable[CharP k primeK]
local notation "jets" => fieldJet E ρ f
theorem to_bundle(h:Minimal19 ρ f F₀ E)(a:Pack19 f jets F₀ W):
  Bundle k f.labels jets (W.image toE):=by
 have hi:Set.InjOn toE (W:Set (Form k)):=(scalar_embed E).injOn
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · rw[dimB,sum_image hi]
   simpa only[base_degree,nbE8] using a.degree.trans h.low
 · rw[dimU,sum_image hi]
   simpa only[base_index,nbM0] using a.order.trans h.thin
 · rw[slack,sum_image hi]
   simpa only[base_degree,base_index] using a.gap h.toLaunch19
 · intro U hu V hv ne
   obtain⟨H,hH,rfl⟩:=mem_image.mp hu
   obtain⟨G,hG,rfl⟩:=mem_image.mp hv
   exact a.disjoint H hH G hG (fun he=>ne (congrArg _ he))
 · intro U hu
   obtain⟨H,hH,rfl⟩:=mem_image.mp hu
   exact⟨((a.atom H hH).typeCap (E:=E)).prime,
    (base_index (E:=E) H).symm ▸ (a.atom H hH).positive,h.box (a.atom H hH)⟩
 intro U hu
 obtain⟨H,hH,rfl⟩:=mem_image.mp hu
 exact h.accessible (a.atom _ hH)
theorem cover_count(h:Launch19 ρ f F₀ E)(a:Pack19 f jets F₀ W):
  f.labels.card≤335+(region f.labels jets (W.image toE)).card:=by
 let D:=region f.labels jets (W.image toE)
 have hd:D⊆f.labels:=region_le
 let S:=f.labels \ D
 have he:S⊆f.labels:=sdiff_subset
 have hz (G) (hg:G∈W):locus jets S G= ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain⟨hx,hh⟩:=mem_filter.mp hx
  exact(mem_sdiff.mp hx).2 (mem_region.mpr
   ⟨he hx,_,mem_image_of_mem _ hg,hh⟩)
 have hf:locus jets S F₀=S:=
  filter_true_of_mem (fun z hz=>h.vanishes z (he hz))
 have hc:=a.coverage S he
 rw[hf,sum_eq_zero (fun G hg=>by rw[hz G hg,card_empty]),add_zero] at hc
 have hn:S.card=f.labels.card-D.card:=card_sdiff_of_subset hd
 exact Nat.sub_le_iff_le_add.mp (hn ▸ hc.trans h.low)
theorem obtainFactors(fit:Contact.Fits f 132178)(base:MidConcrete k f jets):
  ∃(F₀:Form k) (W:Finset (Form k)),Minimal19 ρ f F₀ E ∧
   Pack19 f jets F₀ W∧Bundle k f.labels jets (W.image toE) ∧
   f.labels.card≤335+(region f.labels jets (W.image toE)).card:=by
 obtain⟨G,hg⟩:=noW8 (E:=E) ρ f fit
 obtain⟨F₀,h⟩:=hg.minimize
 obtain⟨W,a⟩:=h.pack base
 exact⟨_,_,h,a,to_bundle h a,cover_count h.toLaunch19 a⟩
end Aster71.Orchard
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
open Koala73.Slices Koala73.Slices.Orbit
local notation "jets" => fieldJet E ρ f
structure Live(E:Type) [Field E] [Infinite E] [CharP E primeK] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ρ:K →+* k)(f:Family)(F₀:Form k)
  (base:MidConcrete k f (fieldJet E ρ f))(I:Finset (Poly E))(wide:Bool):
  Prop extends Branch base I wide where
 count:f.labels.card=264940000000000000
 chord:∃B V G a w,Chord f.r f.g f.labels B V G a w ∧
  a+924≤B.natDegree∧B.natDegree+a≤1107
 fits:Contact.Fits f 132178
 seed:Minimal19 ρ f F₀ E
 origin:∀H∈I, ∃H₀:Form k,Atom F₀ H₀ ∧
  MvPolynomial.map (algebraMap (Polynomial k) E) H₀=H
theorem atLeast(I:Finset (Poly E)):need I≤264939:=Nat.sub_le ..
variable[Infinite k][CharP k primeK]
theorem obtainLive(base:MidConcrete k f jets)
  (hc:f.labels.card=264940000000000000)
  (ha:∃B V G a w,Chord f.r f.g f.labels B V G a w ∧
   a+924≤B.natDegree∧B.natDegree+a≤1107)
  (fit:Contact.Fits f 132178):
  ∃F₀ I wide,Live E ρ f F₀ base I wide:=by
 obtain⟨R,S,hR,hs,hb,hr⟩:=obtainFactors fit base
 obtain⟨wide,hg⟩:=ground fit base
 have hm:unit19*need (S.image toE)≤(region f.labels jets (S.image toE)).card:=by
  have:=atLeast (S.image toE)
  unfold unit19
  omega
 obtain⟨C,hC,h⟩:=findShort hm
 refine⟨R,C,wide,⟨⟨hb.restrict hC,h,hg⟩,hc,ha,fit,hR,?_⟩⟩
 intro H hh
 obtain⟨U,hU,rfl⟩:=mem_image.mp (hC hh)
 exact⟨U,hs.atom _ hU,rfl⟩
def nbA9:Prop:=
 ∀{k E:Type} [Field k] [Field E] [Infinite k] [Infinite E] [IsAlgClosed k]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP k primeK][CharP E primeK]{ρ:K →+* k}{f:Family}{F₀:Form k}
  {base:MidConcrete k f (fieldJet E ρ f)}{I:Finset (Poly E)}{wide:Bool},
  Live E ρ f F₀ base I wide→False
theorem lastMiddle19(done:nbA9)
  {r:IRSProfile.Index→K}{g:Decoders}{t:Finset K}{B V:Polynomial K}
  {F:Decoders}{a:ℕ}{w:K}(ch:Chord r g t B V F a w)
  (hc:264940000000000000=t.card)
  (hm:∀z∈t,178286≤(marks r (g z)).card)
  (lo:a+924≤B.natDegree)(hi:B.natDegree+a≤1107):False:=by
 let k₁:=AlgebraicClosure K
 let E₁:=FractionRing (Polynomial k₁)
 let inc:=algebraMap K k₁
 let _:CharP k₁ primeK:=charP_of_injective_ringHom inc.injective primeK
 let _:CharP E₁ primeK:=charP_of_injective_ringHom (lifted E₁ (F:=k₁)).injective primeK
 let _:Infinite E₁:=Infinite.of_injective (algebraMap (Polynomial k₁) E₁)
  (IsFractionRing.injective ..)
 have hdeg (z) (hz:z∈t):(g z).natDegree≤132178:=(ch.degree z hz).trans (by omega)
 let f:Family:=⟨r,g,t,by omega,hm,fun {z} hz=>hdeg z hz,ch.inj⟩
 have fit:Contact.Fits f 132178:=hdeg
 obtain⟨u⟩:=Entry.realized (E:=E₁) inc f (fun {z} hz=>hdeg z hz)
 obtain⟨_,_,_,p⟩:=obtainLive u hc.symm ⟨B,V,F,a,w,ch,lo,hi⟩ fit
 exact done p
end Aster71.Orchard
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
theorem nb6P:nac3 3 145:=
 (nac3.extend (nac3.extend (nac3.extend (nac3.extend noY6 (nac3.extend noZ7 noX9)) (nac3.extend (nac3.extend noY3 noY4) (nac3.extend noY5 noY7))) (nac3.extend (nac3.extend noY8 (nac3.extend noY9 noZ0)) (nac3.extend (nac3.extend noZ1 noZ2) (nac3.extend noZ3 noZ4)))) (nac3.extend (nac3.extend (nac3.extend noZ5 (nac3.extend noZ6 noZ8)) (nac3.extend (nac3.extend noZ9 no0a) (nac3.extend no0b noX3))) (nac3.extend (nac3.extend (nac3.extend noX4 noX5) (nac3.extend noX6 noX7)) (nac3.extend (nac3.extend noX8 noY0) (nac3.extend noY1 noY2)))))
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable {E F : Type} [Field E] [Infinite E] [CharP E primeK] [Field F]
    {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    {f : Family} {b : f.MidBasis} {κ₀ : K →+* k} {ι : K →+* E}
    {d : Derivation ℤ E E} {T : Finset K} {j : K → J → E} {G : Ideal (Poly E)}
    {B : Box J} {r : MidRate} {n s v l m h : ℕ} {U V R H A : Poly E}
    {φ : Poly E →+* F} {δ : Derivation ℤ F F} {M : Motion E J}
local notation "ν" => algebraMap (Polynomial k) E

open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable {T₀ : Finset K} {P : Polynomial (Poly E)} {a u L q g z : ℕ}

open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable {ρ : K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)

open Tests Raw
variable {wide : Bool} {base : MidConcrete k f j}
    {I C₀ I₀ I₁ : Finset (Poly E)} {S : Finset K}
    {F₀ H₀ : Form k} {W : Finset (Form k)}

local notation "jets" => fieldJet E ρ f
variable {env : MidConcrete k f (fieldJet E ρ f)}
    [CharP k primeK]

def SmallProof (a u n : ℕ) :=
  tiny19 a u n ∨ nae1 a u n ∨ (∀ wide, Paid19 a u n wide)

theorem natural_proof {ε : ℕ} (hh : nba1 a u n s ε)
    (ha : a ≤ 251) (hu : 3 ≤ u) : SmallProof a u n := by
  refine Or.inr (Or.inr ?_)
  intro wide
  refine ⟨s,vRate u,fee19 a u,118023,ε,.inl ⟨rfl,hh.2.1,hh.1,?_,?_⟩,hh.2.2⟩
  · unfold vRate
    omega
  unfold fee19
  split
  · exact Or.inr ⟨ha,rfl,Or.inl (by assumption)⟩
  exact Or.inl rfl

theorem Active.fullbox (h : Active k H a u) : PolyBox k 1100000000 H := by
  intro i
  obtain ⟨x,hx,hc⟩ := h.hp i
  exact ⟨_,hx.trans (by decide),hc⟩

theorem nv5i {a u : ℕ} (hb : 0 < a) (hu : 0 < u) :
    nai8 a u ↔ nae3 540 235 a u 0 0 0 ≤ 187475410 :=
  ⟨fun h => le_of_not_gt (fun he => nai8.failed hb hu he h),nai8.checked hb hu⟩

namespace Live
variable (p : Live E ρ f F₀ env I wide)
include p

theorem minor (hh : H ∈ I) (hi : 3 ∈ H.vars)
    (hc : ¬ nai8 H.totalDegree (idx H)) (hs : SmallProof H.totalDegree (idx H) n) :
    (hits19 f.labels jets H).card ≤ unit19*n := by
  have h := p.data hh hi
  have ha := (nai8.small hc h.low h.index_le).1
  have hf : Full f jets H H.totalDegree (idx H) (hits19 f.labels jets H) :=
    ⟨p.full hh,hi,by omega⟩
  rcases hs with ht|hb|hp
  · exact hf.tiny19 env h.hp (by decide) ht
  · obtain ⟨G,hG,rfl⟩ := p.origin H hh
    rw [base_degree,base_index] at hf hb
    exact hb hG hf env h.fullbox p.fits rfl rfl
  exact (p.pay hh hi (hp wide)).le

theorem main (hh : H ∈ I) (hl : large H) :
    (hits19 f.labels jets H).card < unit19 * na8p H.totalDegree (idx H) ∧
    na8p H.totalDegree (idx H) ≤ naj2 H.totalDegree (idx H) ∧
    na8p H.totalDegree (idx H) ≤ need {H} := p.major nb6P hh hl

theorem two (hg : huge I) : 2 ≤ I.card := p.one nb6P hg

theorem support (hs : ¬huge I) (hh : H ∈ I) (hi : 3 ∈ H.vars) :
    H.totalDegree ≤ 130 ∧ idx H ≤ 37 :=
  nai8.small (fun h => hs ⟨H,hh,hi,h⟩) (p.data hh hi).low (idx_le _)
end Live

namespace Branch
variable {M : Poly E → ℚ} (p : Branch base I wide)
include p

theorem weight (d₀ : Distributed f.labels j I M) (hh : H ∈ I) :
    (unit19:ℚ) ≤ M H := by
  have hx := (p.atoms H hh).2.1
  have h₀ : 1 ≤ floorFee H.totalDegree (idx H) := by unfold floorFee;omega
  have h₁ := d₀.floor p.toShort p.toBundle hh
  have h₂ : (1:ℚ) ≤ floorFee H.totalDegree (idx H) := by exact_mod_cast h₀
  exact le_trans (le_mul_of_one_le_right (by positivity) h₂) h₁.le

theorem prices (d₀ : Distributed f.labels j I M) (hh : H ∈ I) (hl : large H) :
    M H ≤ ((unit19 * naj2 H.totalDegree (idx H):ℕ):ℚ) := by
  have ha := p.major nb6P hh hl
  exact (d₀.single hh).trans (Nat.cast_le.mpr (ha.1.le.trans (Nat.mul_le_mul_left _ ha.2.1)))

theorem mass (d₀ : Distributed f.labels j I M) :
    (unit19:ℚ)*need I ≤ ∑ H ∈ I,M H := by
  rw [d₀.total]
  exact_mod_cast p.large
end Branch

end Aster71.Orchard
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Layers Contact Tests
/-- Shapes assigned to a separate bound on a single factor, indexed by (b,u). -/
def nw7z:ℕ→ℕ
 | 4=>524032
 | 5=>4194240
 | 6=>16777212
 | 7=>134217720
 | 8=>1073741816
 | 9=>4294967288
 | 10=>17179869168
 | 11=>137438953456
 | 12=>549755813872
 | 13=>2199023255520
 | 14=>8796093022176
 | 15=>8796093021952
 | 16=>274877894656
 | 17=>8589672448
 | 18=>8388608
 | _=>0
def na6y(b u:ℕ):Prop:=(nw7z u >>> b)%2=1
instance {b u:ℕ}:Decidable (na6y b u):=by
 unfold na6y
 infer_instance
namespace Claim19
inductive Entry where
 | absent
 | small
 | natural (n s ε:ℕ)
 | direct (xs:List Biv.Step)
 | separate
def Entry.check(b u:ℕ):Entry→Bool
 | .absent=>decide (3*b<u∨nae3 540 235 b u 0 0 0≤187475410)
 | .small=>decide (tiny19 b u (nag0 b u))
 | .natural n s ε=>decide (n≤nag0 b u∧nba1 b u n s ε)
 | .direct xs=>High19.cert b u (nag0 b u) xs
 | .separate=>decide (na6y b u)
variable{b u i j k:ℕ}
def Decision(b u:ℕ):Prop:=
 (∃q≤nag0 b u,SmallProof b u q)∨na6y b u
theorem Entry.sound{x:Entry}(hx:Entry.check b u x)
  (hu:3≤u)(hbu:u≤3*b)(hb:b≤130)(hn:¬ nai8 b u):
  Decision b u:=by
 cases x with
 | absent=>
  rw[check,decide_eq_true_eq] at hx
  exact(hn ((nv5i (by omega) (by omega)).mpr (hx.resolve_left (by omega)))).elim
 | small=>
  rw[check,decide_eq_true_eq] at hx
  exact Or.inl ⟨_,le_rfl,Or.inl hx⟩
 | natural n s ε=>
  rw[check,decide_eq_true_eq] at hx
  exact Or.inl ⟨n,hx.1,natural_proof hx.2 (by omega) hu⟩
 | direct xs=>
  rw[check] at hx
  refine Or.inl ⟨_,le_rfl,Or.inr (Or.inl ?_)⟩
  intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit he hi
  subst b u
  exact High19.cert.count hx ha hf g hp fit
 | separate=>
  rw[check,decide_eq_true_eq] at hx
  exact Or.inr hx
def Interval(u i j:ℕ):Prop:=
 ∀{b:ℕ},i≤b→ b<j→3≤u→u≤3*b→ b≤130 →
  ¬ nai8 b u→Decision b u
theorem Interval.join(a:Interval u i j)(c:Interval u j k):Interval u i k:=by
 intro b h₁ h₂
 by_cases h:b<j
 · exact a h₁ h
 exact c (le_of_not_gt h) h₂
def audit(u:ℕ):ℕ→ℕ→ List Entry→Bool
 | i,j,[]=>decide (j≤ i)
 | i,j,x::xs=>Entry.check i u x && audit u (i+1) j xs
theorem verify{xs:List Entry}(h:audit u i j xs):Interval u i j:=by
 induction xs generalizing i with
 | nil=>
  rw[audit,decide_eq_true_eq] at h
  intro b h₁ h₂
  omega
 | cons x xs ih=>
  rw[audit,Bool.and_eq_true] at h
  intro b h₁ h₂
  by_cases he:b=i
  · subst b
    exact Entry.sound h.1
  exact ih h.2 (by omega) h₂
end Claim19
end Aster71.Orchard
end
end
end
