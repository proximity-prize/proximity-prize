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
local notation "LP" => AHu (Polynomial K)
theorem Oe5 {m s k r b a:ℕ} (x y:K[X]) (hr:r<=1)
  (i:AAY m s)
  (UA:ugP m s x y (k,r,b,a) i≠0):
  A1d i.1<=2*b+r+k:=by
  by_contra! KG
  refine UA ?_
  unfold ugP
  refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v hv=>?_
  have hv':v<=b:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q j:ℕ) (h:q+j<=r+k):ufB m s q j u v i=0:=by
    by_contra hh
    have:=JrJ m s q j u v i hh
    omega
  split_ifs with h
  .rw[z 0 k (by omega)]
   simp
  .rw[z 0 k (by omega),z 0 (k+1) (by omega),z 1 k (by omega)]
   simp
theorem Sfb {m s w WF:ℕ} (hw:0<w) (x y:K[X])
    (f:UK w WF 1->K[X]) (bound:∀i,f i≠0 ->uck.ABY i.1<=5)
    (v:ℕ×ℕ×ℕ×ℕ) (i:AAY m s) (UA:uhA x y f v i≠0):
    A1d i.1<=5+A1d v:=by
  obtain ⟨q,j,a,b⟩:=v
  simp only [A1d]
  by_contra! KG
  refine UA ?_
  unfold uhA
  refine Finset.sum_eq_zero fun e _=>?_
  rcases e with ⟨⟨k,r,c,t⟩,he⟩
  by_cases zero:f ⟨(k,r,c,t),he⟩=0
  .simp [zero]
  have bd:=bound _ zero
  simp only [uck.ABY] at bd
  have hr:=((uew w WF 1 hw k r c t).mp he).1
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v hv=>?_
  have hv':v<=c:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q' j':ℕ) (h:q'+j'<=r+k+j+q):
      ufB m s q' j' (u+a) (v+b) i=0:=by
    by_contra hh
    have h0:=JrJ m s q' j' (u+a) (v+b) i hh
    unfold A1d at h0
    omega
  split_ifs with h
  .rw[z q (k+j) (by omega)]
   simp
  .rw[z q (k+j) (by omega),z q (k+1+j) (by omega),z (q+1) (k+j) (by omega)]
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
local notation "LP" => AHu (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (AEG K):=AddMonoidAlgebra.commRing
theorem JpM {m s r J T:ℕ} (u:AAY m s ->K[X])
    (Kw:∀ i,u i≠0 ->i.1.2.1<=r/\ A1d i.1<=J/\ (u i).natDegree<=T):
    BQl (Ayv u) r J T:=by
  intro t
  unfold Ayv
  rw [finsetSum_coeff]
  apply (B5D _ _ _ _).mp
  intro a b l ho
  rw [Foj]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h:u i=0
  . simp only [h,YS,map_zero,zero_mul,coeff_zero,JjO]
  obtain ⟨hj,hw,ht⟩:=Kw i h
  unfold A1d at hw
  apply (B5D _ _ _ _).mpr _ a b l ho
  unfold udE
  have step:=(ukd.const (u i)).mul
    ((((Cck.pow i.1.1).mul (IbR.pow i.1.2.1)).mul
     (BfU.pow i.1.2.2.1)).mul (MpS.pow i.1.2.2.2))
  exact (step t).mono (by simp;omega) (by simp;omega) (by simp;omega)
theorem transfer {s r J T m:ℕ} {g p:LP} (hg:BQl g s J T) (hp:BQl p r J T)
    (hc:AHM (g-p) m) (i:ℕ) (hi:i+J<m):Bounds (g.coeff i) (r+2*i) J T:=by
  suffices eq:g.coeff i=p.coeff i by rw[eq];exact hp i
  ext b a l
  by_cases hb:b<=J
  . have hz:=hc i b (by omega)
    unfold AVm at hz
    rw [coeff_sub,coeff_sub,sub_eq_zero] at hz
    rw [hz]
  . have z {Q:AEG K} {k:ℕ} (hq:Bounds Q k J T):c3 Q a b l=0:=by
      by_contra hn
      exact hb (by simpa using hq.Cck a b l hn)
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
local notation "LP" => AHu (Polynomial K)
private theorem F9T {Al:Type*} [CommRing Al] (P:Polynomial Al[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem LJK (p:AEG K) (k:ℕ):
    At9 1 0 0 k p↔(Bivariate.swap p).natDegree<=k:=by
  constructor
  . intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext b l
    rw[F9T,coeff_zero,coeff_zero]
    by_contra hn
    have hi':i<=k:=by simpa using h i b l hn
    omega
  . intro h i b l hn
    have hh:(Bivariate.swap p).coeff i≠0:=by
      intro he
      apply hn
      unfold c3
      rw[<-F9T p i b,he,coeff_zero,coeff_zero]
    simpa using (le_natDegree_of_ne_zero hh).trans h
theorem Rjo {f g:AEG K} {k:ℕ} (hf:f≠0)
    (h:At9 1 0 0 k (f*g)):At9 1 0 0 k g:=by
  rw [LJK,map_mul] at h
  rw [LJK]
  by_cases hg:g=0
  . simp [hg]
  have swap_ne (p:AEG K) (hp:p≠0):Bivariate.swap p≠0:=by
    intro he
    apply hp
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    apply Polynomial.ext
    intro i
    rw [<-F9T p i b,he,coeff_zero,coeff_zero,coeff_zero]
  rw [natDegree_mul (swap_ne _ hf) (swap_ne _ hg)] at h
  omega
theorem Swp {f v:LP} {k:ℕ} (hf:f.coeff 0≠0)
    (hf':∀j,At9 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (i:ℕ) (hp:∀j,j<=i ->At9 1 0 0 (k+2*j) ((f*v).coeff j)):
    At9 1 0 0 (k+2*i) (v.coeff i):=by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih=>
    apply Rjo hf
    have H:=hp i le_rfl
    rw [coeff_mul,<-Finset.add_sum_erase _ _ (show (0,i)∈Finset.antidiagonal i from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add i))] at H
    intro a b l hn
    by_contra h
    apply hn
    have ez:=not_not.mp (mt (H a b l) h)
    rw[EYG,Foj] at ez
    rw [Finset.sum_eq_zero,add_zero] at ez
    . exact ez
    . rintro ⟨j,t⟩ hj
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hj
      have eq:j+t=i:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      cases j with
      | zero=>simp [<-eq] at ne
      | succ j=>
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
local notation "LP" => AHu (Polynomial K)
def depth (e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+e.2.2.1+e.2.2.2
def Ciu (m r J:ℕ) (e:ℕ×ℕ×ℕ×ℕ):Prop:=
  (depth e<m \/r<e.2.1)/\ A1d e<=J
theorem Ri2 {m s M r J:ℕ} (hr:1<=r)
    (c:AAY m s->K[X])
    (hc:∀ i,c i≠0 ->Ciu M r J i.1)
    (Amv:AHM (Ayv c) M)
    (hs:∀ i,i<=J ->At9 1 0 0 (r+2*i) ((Ayv c).coeff i)):
    ∀ e,c e=0:=by
 let A:=Polynomial K
 classical
 by_contra hnot
 push Not at hnot
 let nz:=Finset.univ.filter fun e:AAY m s=>c e≠0
 have Ilw:nz.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let DeB (e:AAY m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain ⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image nz DeB Ilw
 have GYS:c e0≠0:=(Finset.mem_filter.mp he0_mem).2
 let p0:=e0.1.2.2.1+e0.1.2.2.2
 let q0:=e0.1.1
 have hR0:(AVm (Ayv c) p0 q0).coeff (e0.1.2.1+2*e0.1.2.2.2)=0:=by
  by_cases hz:p0+q0<M
  . rw[Amv _ _ hz,coeff_zero]
  obtain ⟨hj,hw⟩:r<e0.1.2.1/\ A1d e0.1<=J:=
   ⟨(hc e0 GYS).1.resolve_left (by unfold depth;dsimp[p0,q0] at hz;omega),(hc e0 GYS).2⟩
  have ha:e0.1.2.1<2\/e0.1.2.2.1=0:=((ujg m s _ _ _ _).mp e0.2).2.2
  unfold A1d at hw
  have hp:p0<=J:=by dsimp[p0];omega
  apply Polynomial.ext
  intro l
  rw[coeff_zero]
  by_contra hn
  have hi:=hs p0 hp (e0.1.2.1+2*e0.1.2.2.2) q0 l hn
  dsimp[p0] at hi
  omega
 unfold Ayv at hR0
 have hmul:∀ (a:A) (H:AHu A),
   AVm (YS a*H) p0 q0=C a*AVm H p0 q0:=by
  intro a H;unfold YS AVm;simp[coeff_C_mul]
 unfold AVm at hR0
 rw[udi,udi,udi] at hR0
 have DnY:(∑ e:AAY m s,(((YS (c e)*udE e.1).coeff p0).coeff q0).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  .have h:=hmul (c e0) (udE e0.1)
   change (AVm (YS (c e0)*udE e0.1) p0 q0).coeff _=c e0
   have AVb:=HB6 (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 q0
    (by dsimp[p0,q0];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,AVb]
   simp[p0,q0,coeff_C_mul,coeff_X_pow]
  .intro e _ UA
   by_cases hce:c e=0
   .simp[hce,YS]
   .have hle:DeB e0<=DeB e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hce⟩)
    change (AVm (YS (c e)*udE e.1) p0 q0).coeff _=0
    have AVb:=HB6 (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 q0
     (by dsimp[p0,q0,DeB] at hle ⊢;omega)
    rw[hmul,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,AVb]
    split_ifs with hpq
    .rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     .exfalso;exact UA (Mpy hpq.1.symm hpq.2.symm hR.symm)
     .ring
    .simp
  .intro h;exact absurd (Finset.mem_univ _) h
 rw[DnY] at hR0
 exact GYS hR0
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
local notation "LP" => AHu (Polynomial K)
noncomputable local instance:CommRing (AHu (Polynomial K)):=AddMonoidAlgebra.commRing
def normal {w W WF d m s k:ℕ} (x:K) (y:K[X])
    (f:UK w WF d->K[X]) (g:UK w W s->K[X])
    (v:AAY (m-k) (s-d)->K[X]) (i:AAY m s):K[X]:=
  (∑ e,g e*ugP m s (C x) y e.1 i) -
  (∑ j,v j*uhA (C x) y f j.1 i)
private theorem combine {m s:ℕ} (a b:LP) (c d:AAY m s->K[X])
    (ha:AHM (a-Ayv c) m) (hb:AHM (b-Ayv d) m):
    AHM ((a-b)-Ayv (fun i=>c i-d i)) m:=by
  have he:Ayv (fun i=>c i-d i)=Ayv c-Ayv d:=by
    unfold Ayv
    refine Eq.trans ?_ (Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i=>YS (c i)*udE i.1) (g:=fun i=>YS (d i)*udE i.1))
    apply Finset.sum_congr rfl
    intro i _
    unfold YS
    rw [map_sub,map_sub,map_sub,sub_mul]
  rw [he,sub_sub_sub_comm (α:=AHu (Polynomial K))]
  exact uxQ ha hb
theorem STk [CharP K 2] {wY W Mg d m s k:ℕ}
  (hwY:0<wY) (hd:d<=s) (x:K) (y:K[X])
  (WZ:UK wY Mg d->K[X]) (g:UK wY W s->K[X])
  (v:AAY (m-k) (s-d)->K[X]):
  AHM ((localized x y g -localized x y WZ*Ayv v) -
    Ayv (normal (m:=m) (k:=k) x y WZ g v)) m:=by
 classical
 have h1:AHM ((∑ e:UK wY W s,YS (g e)*udF (C x) y e.1) -
   ∑ idx:AAY m s,YS (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx)*
    udE idx.1) m:=by
  have Ahi:(∑ e:UK wY W s,YS (g e)*udF (C x) y e.1) -
    ∑ idx:AAY m s,YS (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx)*
     udE idx.1=
    ∑ e:UK wY W s,YS (g e)*
     (udF (C x) y e.1 -
      ∑ idx:AAY m s,YS (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[YS,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have hms:∀ a b c:AHu (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=AHu (Polynomial K)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial K))])
   rw[hms];congr 1
   refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[Ahi];apply upx;intro e _
  have AEr:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
 have h2:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
   (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1) -
   ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
    v b*uhA (C x) y WZ b.1 idx)*udE idx.1) m:=by
  have Ahi:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
    (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1) -
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
     v b*uhA (C x) y WZ b.1 idx)*udE idx.1=
    ∑ b:AAY (m-k) (s-d),YS (v b)*
     ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:AAY m s,YS (uhA (C x) y WZ b.1 idx)*udE idx.1):=by
   have h2a:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
     (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1)=
     ∑ b:AAY (m-k) (s-d),
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
      (YS (v b)*udE b.1):=Finset.mul_sum _ _ _
   have h2b:(∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
      v b*uhA (C x) y WZ b.1 idx)*udE idx.1)=
     ∑ b:AAY (m-k) (s-d),∑ idx:AAY m s,
      YS (v b*uhA (C x) y WZ b.1 idx)*udE idx.1:=by
    trans ∑ idx:AAY m s,∑ b:AAY (m-k) (s-d),
      YS (v b*uhA (C x) y WZ b.1 idx)*udE idx.1
    .apply Finset.sum_congr rfl;intro idx _;unfold YS;simp only[map_sum,Finset.sum_mul]
    .exact Finset.sum_comm
   rw[h2a,h2b,<-Finset.sum_sub_distrib (G:=AHu (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have hms:∀ a b' c:AHu (Polynomial K),a*(b' -c)=a*b' -a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=AHu (Polynomial K)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial K))])
   rw[hms]
   refine congrArg₂ (· -·) (by rw[<-mul_assoc,mul_comm _ (YS (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
   unfold YS;simp only[map_mul,mul_assoc]
  rw[Ahi];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (GAz (by omega) hd (C x) y WZ b.1 hb)
 exact combine _ _ (fun idx=>∑ e,g e*ugP m s (C x) y e.1 idx)
   (fun idx=>∑ j,v j*uhA (C x) y WZ j.1 idx) h1 h2
theorem M1h {m s M:ℕ} (u:AAY m s->K[X])
    (Kw:∀i,u i≠0 ->M<=depth i.1):AHM (Ayv u) M:=by
  apply upx
  intro i _
  by_cases hz:u i=0
  . simp only[hz,YS,map_zero,zero_mul]
    intro a b h
    simp[AVm]
  have hh:=Kw i hz
  rcases i with ⟨⟨q,j,a,b⟩,hi⟩
  change M<=q+a+b at hh
  have hm:AHM (udE (A:=K[X]) (q,j,a,b)) M:=by
    intro p q' hp
    rw [HB6 _ _ _ _ _ _ (by omega),if_neg (by omega)]
  exact u1J (by omega) (ulc (unY _) hm)
theorem STj {w W WF m s k J:ℕ}
    (hw:0<w) (hJ:5<=J) (x:K) (y:K[X])
    (f:UK w WF 1->K[X]) (g:UK w W s->K[X])
    (v:AAY (m-k) (s-1)->K[X])
    (hf:∀e,f e≠0 ->uck.ABY e.1<=5)
    (hg:∀e,g e≠0 ->uck.ABY e.1<=J)
    (hv:∀i,v i≠0 ->A1d i.1<=J-5)
    (i:AAY m s) (UA:normal (k:=k) x y f g v i≠0):
    A1d i.1<=J:=by
  by_contra KG
  refine UA ?_
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_eq_zero (fun e _=>?_)) (Finset.sum_eq_zero (fun j _=>?_)).symm
  . rcases e with ⟨⟨a,b,c,d⟩,he⟩
    by_cases z:g ⟨(a,b,c,d),he⟩=0
    . rw[z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra hh
    have hb:=((uew w W s hw a b c d).mp he).1
    exact KG ((Oe5 _ _ (show b<=1 by omega) i hh).trans (hg _ z))
  . by_cases z:v j=0
    . rw [z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra hh
    have h:=Sfb hw _ _ f hf j.1 i hh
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
local notation "LP" => AHu (Polynomial K)
open ucK
theorem Ri1 [CharP K 2] {w W WF m s k J M r q H T:ℕ}
    (hw:0<w) (hs:1<=s) (hJ:5<=J) (ht:H<=T) (hM:M<=m)
    (x:K) (y:K[X]) (hy:y.natDegree<=q)
    (f:UK w WF 1->K[X]) (g:UK w W s->K[X])
    (v:AAY (m-k) (s-1)->K[X])
    (bf:∀e,f e≠0 ->uck.ABY e.1<=5)
    (bg:∀e,g e≠0 ->uck.ABY e.1<=J)
    (bv:∀i,v i≠0 ->A1d i.1<=J-5)
    (hf:UT q (∑ e,cC (f e)*ucS e.1)<=H)
    (hg:∀e,ALE (g e) (q*uck.ABY e.1) T)
    (hv:∀i,ALE (v i) (q*A1d i.1) (T-H))
    (GZM:∀i:AAY m s,Ciu M r J i.1 ->∀n,n+q*A1d i.1<=T ->
      (normal (k:=k) x y f g v i).coeff n=0):
    AHM (localized x y g -localized x y f*Ayv v) M/\
      ∀i,i+J<m ->Bounds ((localized x y g -localized x y f*Ayv v).coeff i)
        (r+2*i) J T:=by
  let u:=normal (k:=k) (m:=m) x y f g v
  have MG (i:AAY m s) (hn:u i≠0):
      M<=depth i.1/\ i.1.2.1<=r/\ A1d i.1<=J/\ (u i).natDegree<=T:=by
    have hw':=STj hw hJ x y f g v bf bg bv i hn
    have hi:(u i).natDegree+q*A1d i.1<=T:=
      M2W hw x y hy ht f g v hf hg hv i hn
    have KG:¬Ciu M r J i.1:=by
      intro hh
      have hz:(u i).coeff (u i).natDegree=0:=GZM i hh _ hi
      rw [coeff_natDegree] at hz
      exact leadingCoeff_ne_zero.mpr hn hz
    unfold Ciu at KG
    exact ⟨by omega,by omega,hw',by omega⟩
  have hc:=STk (k:=k) (m:=m) hw hs x y f g v
  constructor
  . have h1:=u1J hM hc
    have h2:=M1h (M:=M) u (fun i h=>(MG i h).1)
    have h:=uwI h1 h2
    unfold u at h
    rwa [sub_add_cancel] at h
  intro i hi
  have hu:=JpM (r:=r) (J:=J) (T:=T) u (fun j h=>(MG j h).2)
  have hg':BQl (localized x y g) s J T:=by
    apply ukd.sum x y q hy hw
    . intro j hn
      have h:=hg j hn
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    . intro j hn
      exact (Nat.le_add_right _ _).trans (bg j hn)
  have hf':BQl (localized x y f) 1 5 H:=by
    apply ukd.sum x y q hy hw
    . intro j hn
      have h:=IBB hw f hf j hn
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    . intro j hn
      exact (Nat.le_add_right _ _).trans (bf j hn)
  have hv':BQl (Ayv v) (s-1) (J-5) (T-H):=by
    apply JpM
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
