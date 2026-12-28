import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
theorem normal_cap {m s k r b a:ℕ} (x y:K[X]) (hr:r<=1)
  (i:Jsr m s)
  (a8:ugP m s x y (k,r,b,a) i≠0) :
  localWeight i.1<=2*b+r+k:=by
  by_contra! bad
  refine a8 ?_
  unfold ugP
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_
  have hv':v<=b:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q j:ℕ) (h:q+j<=r+k):ufB m s q j u v i=0:=by
    by_contra hh
    have:=kHb m s q j u v i hh
    omega
  split_ifs with h
  ·rw[z 0 k (by omega)]
   simp
  ·rw[z 0 k (by omega),z 0 (k+1) (by omega),z 1 k (by omega)]
   simp
theorem bP {m s w WF:ℕ} (hw:0<w) (x y:K[X])
    (f:Jsx w WF 1->K[X]) (bound:∀i,f i≠0->uck.grade i.1<=5)
    (v:ℕ×ℕ×ℕ×ℕ) (i:Jsr m s) (a8:uhA x y f v i≠0) :
    localWeight i.1<=5+localWeight v:=by
  obtain ⟨q,j,a,b⟩:=v
  simp only [localWeight]
  by_contra! bad
  refine a8 ?_
  unfold uhA
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with ⟨⟨k,r,c,t⟩,he⟩
  by_cases zero:f ⟨(k,r,c,t),he⟩=0
  ·simp [zero]
  have bd:=bound _ zero
  simp only [uck.grade] at bd
  have hr:=((uew w WF 1 hw k r c t).mp he).1
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_
  have hv':v<=c:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q' j':ℕ) (h:q'+j'<=r+k+j+q) :
      ufB m s q' j' (u+a) (v+b) i=0:=by
    by_contra hh
    have h0:=kHb m s q' j' (u+a) (v+b) i hh
    unfold localWeight at h0
    omega
  split_ifs with h
  ·rw[z q (k+j) (by omega)]
   simp
  ·rw[z q (k+j) (by omega),z q (k+1+j) (by omega),z (q+1) (k+j) (by omega)]
   simp
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (YN4 K):=AddMonoidAlgebra.commRing
theorem K3X {m s r J T:ℕ} (u:Jsr m s->K[X])
    (cap:∀ i,u i≠0->i.1.2.1<=r/\localWeight i.1<=J/\(u i).natDegree<=T) :
    Series (multiplier u) r J T:=by
  intro t
  unfold multiplier
  rw [finsetSum_coeff]
  apply (in_box _ _ _ _).mp
  intro a b l ho
  rw [YNz]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h:u i=0
  · simp only [h,JQF,map_zero,zero_mul,coeff_zero,YNF]
  obtain ⟨hj,hw,ht⟩:=cap i h
  unfold localWeight at hw
  apply (in_box _ _ _ _).mpr _ a b l ho
  unfold udE
  have step:=(ukd.const (u i)).mul
    ((((ordinate.pow i.1.1).mul (linearSlope.pow i.1.2.1)).mul
     (spatial.pow i.1.2.2.1)).mul (uA0J.pow i.1.2.2.2))
  exact (step t).mono (by simp;omega) (by simp;omega) (by simp;omega)
theorem transfer {s r J T m:ℕ} {g p:LP} (hg:Series g s J T) (hp:Series p r J T)
  (hc:JsG (g-p) m) (i:ℕ) (hi:i+J<m):Bounds (g.coeff i) (r+2*i) J T:=by
 suffices eq:g.coeff i=p.coeff i by rw[eq];exact hp i
 ext b a l
 by_cases hb:b<=J
 ·have hz:=hc i b (by omega)
  unfold JQK at hz
  rw [coeff_sub,coeff_sub,sub_eq_zero] at hz
  rw [hz]
 ·have z {Q:YN4 K} {k:ℕ} (hq:Bounds Q k J T):c3 Q a b l=0:=by
   by_contra hn
   exact hb (by simpa using hq.ordinate a b l hn)
  exact (z (hg i)).trans (z (hp i)).symm
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
private theorem a7 {Al:Type*} [CommRing Al] (P:Polynomial Al[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem slope_iff (p:YN4 K) (k:ℕ) :
  WtLE 1 0 0 k p ↔ (Bivariate.swap p).natDegree<=k:=by
 constructor
 ·intro h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext b l
  rw[a7,coeff_zero,coeff_zero]
  by_contra hn
  have hi':i<=k:=by simpa using h i b l hn
  omega
 ·intro h i b l hn
  have hh:(Bivariate.swap p).coeff i≠0:=by
   intro he
   apply hn
   unfold c3
   rw[←a7 p i b,he,coeff_zero,coeff_zero]
  simpa using (le_natDegree_of_ne_zero hh).trans h
theorem bQ {f g:YN4 K} {k:ℕ} (hf:f≠0)
  (h:WtLE 1 0 0 k (f*g)):WtLE 1 0 0 k g:=by
 rw [slope_iff,map_mul] at h
 rw [slope_iff]
 by_cases hg:g=0
 ·simp [hg]
 have swap_ne (p:YN4 K) (hp:p≠0):Bivariate.swap p≠0:=by
  intro he
  apply hp
  apply Polynomial.ext
  intro b
  rw [coeff_zero]
  apply Polynomial.ext
  intro i
  rw [←a7 p i b,he,coeff_zero,coeff_zero,coeff_zero]
 rw [natDegree_mul (swap_ne _ hf) (swap_ne _ hg)] at h
 omega
theorem K40 {f v:LP} {k:ℕ} (hf:f.coeff 0≠0)
    (hf':∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (i:ℕ) (hp:∀j,j<=i->WtLE 1 0 0 (k+2*j) ((f*v).coeff j)) :
    WtLE 1 0 0 (k+2*i) (v.coeff i):=by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply bQ hf
    have H:=hp i le_rfl
    rw [coeff_mul,←Finset.add_sum_erase _ _ (show (0,i)∈Finset.antidiagonal i from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add i))] at H
    intro a b l hn
    by_contra h
    apply hn
    have ez:=not_not.mp (mt (H a b l) h)
    rw[YNw,YNz] at ez
    rw [Finset.sum_eq_zero,add_zero] at ez
    · exact ez
    · rintro ⟨j,t⟩ hj
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hj
      have eq:j+t=i:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      cases j with
      | zero => simp [←eq] at ne
      | succ j =>
        have r:=((hf' j).mul (ih t (by omega) (fun u hu=>hp u (by omega)))).mono
          (show 2*(j+1)+(k+2*t)<=k+2*i by omega)
        exact not_not.mp (mt (r a b l) h)
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
def depth (e:ℕ×ℕ×ℕ×ℕ):ℕ :=e.1+e.2.2.1+e.2.2.2
def chosen (m r J:ℕ) (e:ℕ×ℕ×ℕ×ℕ):Prop:=
 (depth e < m\/r < e.2.1)/\localWeight e<=J
theorem K41 {m s M r J:ℕ} (hr:1<=r)
    (c:Jsr m s->K[X])
    (hc:∀ i,c i≠0->chosen M r J i.1)
    (hvan:JsG (multiplier c) M)
    (hs:∀ i,i<=J->WtLE 1 0 0 (r+2*i) ((multiplier c).coeff i)) :
    ∀ e,c e=0:=by
 let A:=Polynomial K
 classical
 by_contra hnot
 push Not at hnot
 let nz:=Finset.univ.filter fun e:Jsr m s=> c e≠0
 have al:nz.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let degE (e:Jsr m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain ⟨e0,a9,aj⟩:=Finset.exists_min_image nz degE al
 have a8:c e0≠0:=(Finset.mem_filter.mp a9).2
 let p0:=e0.1.2.2.1+e0.1.2.2.2
 let q0:=e0.1.1
 have ai:(JQK (multiplier c) p0 q0).coeff (e0.1.2.1+2*e0.1.2.2.2)=0:=by
  by_cases hz:p0+q0<M
  · rw[hvan _ _ hz,coeff_zero]
  obtain ⟨hj,hw⟩:r<e0.1.2.1/\localWeight e0.1<=J:=
   ⟨(hc e0 a8).1.resolve_left (by unfold depth;dsimp[p0,q0] at hz;omega),(hc e0 a8).2⟩
  have ha:e0.1.2.1<2\/e0.1.2.2.1=0:=((ujg m s _ _ _ _).mp e0.2).2.2
  unfold localWeight at hw
  have hp:p0<=J:=by dsimp[p0];omega
  apply Polynomial.ext
  intro l
  rw[coeff_zero]
  by_contra hn
  have hi:=hs p0 hp (e0.1.2.1+2*e0.1.2.2.2) q0 l hn
  dsimp[p0] at hi
  omega
 unfold multiplier at ai
 have hmul: ∀ (a:A) (H:JsD A),
   JQK (JQF a*H) p0 q0=C a*JQK H p0 q0:=by
  intro a H;unfold JQF JQK;simp[coeff_C_mul]
 unfold JQK at ai
 rw[udi,udi,udi] at ai
 have ab:(∑ e:Jsr m s,(((JQF (c e)*udE e.1).coeff p0).coeff q0).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  ·have h:=hmul (c e0) (udE e0.1)
   change (JQK (JQF (c e0)*udE e0.1) p0 q0).coeff _=c e0
   have ak:=JXY (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 q0
    (by dsimp[p0,q0];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,ak]
   simp[p0,q0,coeff_C_mul,coeff_X_pow]
  ·intro e _ hne
   by_cases hce:c e=0
   ·simp[hce,JQF]
   ·have am:degE e0<=degE e:=aj e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hce⟩)
    change (JQK (JQF (c e)*udE e.1) p0 q0).coeff _=0
    have ak:=JXY (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 q0
     (by dsimp[p0,q0,degE] at am ⊢;omega)
    rw[hmul,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,ak]
    split_ifs with hpq
    ·rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     ·exfalso;exact hne (yIR hpq.1.symm hpq.2.symm hR.symm)
     ·ring
    ·simp
  ·intro h;exact absurd (Finset.mem_univ _) h
 rw[ab] at ai
 exact a8 ai
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
noncomputable local instance:CommRing (JsD (Polynomial K)):=AddMonoidAlgebra.commRing
def normal {w W WF d m s k:ℕ} (x:K) (y:K[X])
  (f:Jsx w WF d->K[X]) (g:Jsx w W s->K[X])
  (v:Jsr (m-k) (s-d)->K[X]) (i:Jsr m s):K[X]:=
 (∑ e,g e*ugP m s (C x) y e.1 i) -
 (∑ j,v j*uhA (C x) y f j.1 i)
private theorem combine {m s:ℕ} (a b:LP) (c d:Jsr m s->K[X])
  (ha:JsG (a-multiplier c) m) (hb:JsG (b-multiplier d) m) :
  JsG ((a-b)-multiplier (fun i => c i-d i)) m:=by
 have he:multiplier (fun i => c i-d i)=multiplier c-multiplier d:=by
  unfold multiplier
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i=>JQF (c i)*udE i.1) (g:=fun i=>JQF (d i)*udE i.1))
  apply Finset.sum_congr rfl
  intro i _
  unfold JQF
  rw [map_sub,map_sub,map_sub,sub_mul]
 rw [he,sub_sub_sub_comm (α:=JsD (Polynomial K))]
 exact uxQ ha hb
theorem bV [CharP K 2] {wY W W_F d m s k:ℕ}
  (hwY:0<wY) (hd:d<=s) (x:K) (y:K[X])
  (f_coord:Jsx wY W_F d->K[X]) (g:Jsx wY W s->K[X])
  (v:Jsr (m-k) (s-d)->K[X]):
  JsG ((localized x y g - localized x y f_coord*multiplier v) -
    multiplier (normal (m:=m) (k:=k) x y f_coord g v)) m:=by
 classical
 have h1:JsG ((∑ e:Jsx wY W s,JQF (g e)*udF (C x) y e.1) -
   ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) *
    udE idx.1) m:=by
  have a8:(∑ e:Jsx wY W s,JQF (g e)*udF (C x) y e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) *
     udE idx.1 =
    ∑ e:Jsx wY W s,JQF (g e) *
     (udF (C x) y e.1 -
      ∑ idx:Jsr m s,JQF (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[JQF,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have ab: ∀ a b c:JsD (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=JsD (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial K))])
   rw[ab];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[a8];apply upx;intro e _
  have a9:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 a9.1 a9.2.1)
 have h2:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
   (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) -
   ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
    v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) m:=by
  have a8:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
    (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
     v b*uhA (C x) y f_coord b.1 idx)*udE idx.1 =
    ∑ b:Jsr (m-k) (s-d),JQF (v b) *
     ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:Jsr m s,JQF (uhA (C x) y f_coord b.1 idx)*udE idx.1):=by
   have aj:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
     (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) =
     ∑ b:Jsr (m-k) (s-d),
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
      (JQF (v b)*udE b.1):=Finset.mul_sum _ _ _
   have ai:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
      v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) =
     ∑ b:Jsr (m-k) (s-d),∑ idx:Jsr m s,
      JQF (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1:=by
    trans ∑ idx:Jsr m s,∑ b:Jsr (m-k) (s-d),
      JQF (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1
    ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
    ·exact Finset.sum_comm
   rw[aj,ai,← Finset.sum_sub_distrib (G:=JsD (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have ab: ∀ a b' c:JsD (Polynomial K),a*(b' - c)=a*b' - a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=JsD (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial K))])
   rw[ab]
   refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold JQF;simp only[map_mul,mul_assoc]
  rw[a8];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (JXS (by omega) hd (C x) y f_coord b.1 hb)
 exact combine _ _ (fun idx => ∑ e,g e*ugP m s (C x) y e.1 idx)
   (fun idx => ∑ j,v j*uhA (C x) y f_coord j.1 idx) h1 h2
theorem K3Z {m s M:ℕ} (u:Jsr m s->K[X])
  (cap:∀i,u i≠0->M<=depth i.1):JsG (multiplier u) M:=by
 apply upx
 intro i _
 by_cases hz:u i=0
 ·simp only[hz,JQF,map_zero,zero_mul]
  intro a b h
  simp[JQK]
 have hh:=cap i hz
 rcases i with ⟨⟨q,j,a,b⟩,hi⟩
 change M<=q+a+b at hh
 have hm:JsG (udE (A:=K[X]) (q,j,a,b)) M:=by
  intro p q' hp
  rw [JXY _ _ _ _ _ _ (by omega),if_neg (by omega)]
 exact u1J (by omega) (ulc (unY _) hm)
theorem bW {w W WF m s k J:ℕ}
  (hw:0<w) (hJ:5<=J) (x:K) (y:K[X])
  (f:Jsx w WF 1->K[X]) (g:Jsx w W s->K[X])
  (v:Jsr (m-k) (s-1)->K[X])
  (hf:∀e,f e≠0->uck.grade e.1<=5)
  (hg:∀e,g e≠0->uck.grade e.1<=J)
  (hv:∀i,v i≠0->localWeight i.1<=J-5)
  (i:Jsr m s) (a8:normal (k:=k) x y f g v i≠0) :
  localWeight i.1<=J:=by
 by_contra bad
 refine a8 ?_
 apply sub_eq_zero.mpr
 refine Eq.trans (Finset.sum_eq_zero (fun e _ => ?_)) (Finset.sum_eq_zero (fun j _ => ?_)).symm
 ·rcases e with ⟨⟨a,b,c,d⟩,he⟩
  by_cases z:g ⟨(a,b,c,d),he⟩=0
  ·rw[z,zero_mul]
  apply mul_eq_zero_of_right
  by_contra hh
  have hb:=((uew w W s hw a b c d).mp he).1
  exact bad ((normal_cap _ _ (show b<=1 by omega) i hh).trans (hg _ z))
 ·by_cases z:v j=0
  ·rw [z,zero_mul]
  apply mul_eq_zero_of_right
  by_contra hh
  have h:=bP hw _ _ f hf j.1 i hh
  have h2:=hv _ z
  omega
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => JsD (Polynomial K)
open ucK
theorem K42 [CharP K 2] {w W WF m s k J M r q H T:ℕ}
  (hw:0<w) (hs:1<=s) (hJ:5<=J) (ht:H<=T) (hM:M<=m)
  (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (f:Jsx w WF 1->K[X]) (g:Jsx w W s->K[X])
  (v:Jsr (m-k) (s-1)->K[X])
  (bf:∀e,f e≠0->uck.grade e.1<=5)
  (bg:∀e,g e≠0->uck.grade e.1<=J)
  (bv:∀i,v i≠0->localWeight i.1<=J-5)
  (hf:mixed q (∑ e,cC (f e)*ucS e.1)<=H)
  (hg:∀e,Fits (g e) (q*uck.grade e.1) T)
  (hv:∀i,Fits (v i) (q*localWeight i.1) (T-H))
  (tested:∀i:Jsr m s,chosen M r J i.1-> ∀n,n+q*localWeight i.1<=T →
   (normal (k:=k) x y f g v i).coeff n=0) :
  JsG (localized x y g - localized x y f*multiplier v) M/\
   ∀i,i+J<m->Bounds ((localized x y g - localized x y f*multiplier v).coeff i)
    (r+2*i) J T:=by
 let u:=normal (k:=k) (m:=m) x y f g v
 have cut (i:Jsr m s) (hn:u i≠0) :
   M<=depth i.1/\i.1.2.1<=r/\localWeight i.1<=J/\(u i).natDegree<=T:=by
  have hw':=bW hw hJ x y f g v bf bg bv i hn
  have hi:(u i).natDegree+q*localWeight i.1<=T:=
   kHe hw x y hy ht f g v hf hg hv i hn
  have bad:¬chosen M r J i.1:=by
   intro hh
   have hz:(u i).coeff (u i).natDegree=0:=tested i hh _ hi
   rw [coeff_natDegree] at hz
   exact leadingCoeff_ne_zero.mpr hn hz
  unfold chosen at bad
  exact ⟨by omega,by omega,hw',by omega⟩
 have hc:=bV (k:=k) (m:=m) hw hs x y f g v
 constructor
 ·have h1:=u1J hM hc
  have h2:=K3Z (M:=M) u (fun i h => (cut i h).1)
  have h:=uwI h1 h2
  unfold u at h
  rwa [sub_add_cancel] at h
 intro i hi
 have hu:=K3X (r:=r) (J:=J) (T:=T) u (fun j h => (cut j h).2)
 have hg':Series (localized x y g) s J T:=by
  apply ukd.sum x y q hy hw
  ·intro j hn
   have h:=hg j hn
   exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
  ·intro j hn
   exact (Nat.le_add_right _ _).trans (bg j hn)
 have hf':Series (localized x y f) 1 5 H:=by
  apply ukd.sum x y q hy hw
  ·intro j hn
   have h:=kGY hw f hf j hn
   exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
  ·intro j hn
   exact (Nat.le_add_right _ _).trans (bf j hn)
 have hv':Series (multiplier v) (s-1) (J-5) (T-H):=by
  apply K3X
  intro j hn
  have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
  have h:=hv j hn
  exact ⟨by omega,bv j hn,by omega⟩
 refine transfer (s:=s) ?_ hu hc i hi
 intro j
 rw[coeff_sub]
 exact (hg' j).sub ((hf'.mul hv' j).mono (by omega) (by omega) (by omega))
end
end ProximityPrize.SubmissionBinaryLower.uia
