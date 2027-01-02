-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart033
import Mathlib.RingTheory.Finiteness.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
namespace k4Y
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsLocalRing k4t
def k5d(m w:ℤ×ℤ):ℤ:=m.1*w.1+m.2*w.2
structure k4W(n q:ℕ) where
 r:ℕ
 k5D:1≤r
 ray:Fin (r+2)→ℕ×ℕ
 b:Fin r→ℕ
 k5p:∀k:Fin r,2≤b k
 k5E:ray ⟨0,by omega⟩=(0,n)
 k5F:ray ⟨1,by omega⟩=(1,q)
 k5G:ray ⟨r+1,by omega⟩=(n,0)
 k5J:∀j:Fin (r+1),(ray j.castSucc).1<(ray j.succ).1
 k5K:∀j:Fin (r+1),(ray j.succ).2<(ray j.castSucc).2
 amJ:∀j:Fin (r+1),
  ((ray j.castSucc).1:ℤ)*(ray j.succ).2-((ray j.castSucc).2:ℤ)*(ray j.succ).1= -(n:ℤ)
 k5q:∀k:Fin (r+2),(n:ℤ)∣((ray k).2:ℤ)-(q:ℤ)*(ray k).1
 k5H:∀k:Fin r,
  (ray ⟨k.1,by omega⟩).1+(ray ⟨k.1+2,by omega⟩).1=b k*(ray ⟨k.1+1,by omega⟩).1
 k5I:∀k:Fin r,
  (ray ⟨k.1,by omega⟩).2+(ray ⟨k.1+2,by omega⟩).2=b k*(ray ⟨k.1+1,by omega⟩).2
namespace k4W
def k46(x₀ y₀ x₁ y₁:ℕ)(hy₁:0<y₁)(hy:y₁<y₀):
  List (ℕ×ℕ)×List ℕ:=
 let b:ℕ:=(y₀+y₁-1)/y₁
 let x₂:ℕ:=b*x₁-x₀
 let y₂:ℕ:=b*y₁-y₀
 if h0:y₂=0 then
  ([(x₁,y₁),(x₂,0)],[b])
 else
  have hy₂_pos:0<y₂:=Nat.pos_of_ne_zero h0
  have hy₂_lt:y₂<y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have hmod:(y₀+y₁-1)%y₁<y₁:=Nat.mod_lt _ hy₁
   have hcomm:y₁*b=b*y₁:=mul_comm y₁ b
   dsimp only[y₂,b] at *
   omega
  let recRes:=k46 x₁ y₁ x₂ y₂ hy₂_pos hy₂_lt
  ((x₁,y₁) :: recRes.1,b :: recRes.2)
termination_by y₁
private def k4U(n q x₀ y₀ x₁ y₁:ℕ)(res:List (ℕ×ℕ)×List ℕ):Prop:=
 let ate:=(x₀,y₀) :: res.1
 let bs:=res.2
 1≤bs.length ∧
 ate.length=bs.length+2 ∧
 ate[0]? = some (x₀,y₀) ∧
 ate[1]? = some (x₁,y₁) ∧
 ate.getLast? = some (n,0) ∧
 (∀k (hk:k<bs.length),2≤bs[k]) ∧
 (∀j (hj:j+1<ate.length),ate[j].1<ate[j+1].1) ∧
 (∀j (hj:j+1<ate.length),ate[j+1].2<ate[j].2) ∧
 (∀j (hj:j+1<ate.length),
  (ate[j].1:ℤ)*ate[j+1].2-(ate[j].2:ℤ)*ate[j+1].1= -(n:ℤ)) ∧
 (∀k (hk:k<ate.length),(n:ℤ)∣(ate[k].2:ℤ)-(q:ℤ)*ate[k].1) ∧
 (∀k (hk:k+2<ate.length)(hkb:k<bs.length),
  ate[k].1+ate[k+2].1=bs[k]*ate[k+1].1 ∧
  ate[k].2+ate[k+2].2=bs[k]*ate[k+1].2)
private lemma k47(n q:ℕ)(_hn:2≤n)(_hq1:1≤q)(_hqn:q<n)
  (hcop:Nat.Coprime n q):
  ∀(y₁ x₀ y₀ x₁:ℕ) (hy₁:0<y₁) (hy:y₁<y₀)
   (_hx:x₀<x₁)
   (_hdet:(x₀:ℤ)*y₁-(y₀:ℤ)*x₁= -(n:ℤ))
   (_hcong0:(n:ℤ)∣(y₀:ℤ)-(q:ℤ)*x₀)
   (_hcong1:(n:ℤ)∣(y₁:ℤ)-(q:ℤ)*x₁),
  k4U n q x₀ y₀ x₁ y₁ (k46 x₀ y₀ x₁ y₁ hy₁ hy):=by
 intro y₁
 induction y₁ using Nat.strong_induction_on with
 | ind y₁ ih=>
  intro x₀ y₀ x₁ hy₁ hy hx amJ hcong0 hcong1
  let b:ℕ:=(y₀+y₁-1)/y₁
  have hb_ge2:2≤b:=by
   have:2*y₁≤y₀+y₁-1:=by omega
   exact(Nat.le_div_iff_mul_le hy₁).mpr this
  have hby1_ge:y₀≤b*y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have hmod:(y₀+y₁-1)%y₁<y₁:=Nat.mod_lt _ hy₁
   have:y₁*b=b*y₁:=mul_comm y₁ b
   omega
  have hby1_lt:b*y₁-y₀<y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have:y₁*b=b*y₁:=mul_comm y₁ b
   omega
  let x₂:ℕ:=b*x₁-x₀
  let y₂:ℕ:=b*y₁-y₀
  have hbx1_ge:x₀+x₁<b*x₁:=by
   have h2x:2*x₁≤b*x₁:=Nat.mul_le_mul_right x₁ hb_ge2
   omega
  have hx1_lt:x₁<x₂:=by dsimp only[x₂];omega
  have hx_rec:x₀+x₂=b*x₁:=by dsimp only[x₂];omega
  have hy_rec:y₀+y₂=b*y₁:=by dsimp only[y₂];omega
  have hdet2:(x₁:ℤ)*y₂-(y₁:ℤ)*x₂= -(n:ℤ):=by
   have hx_z:(x₂:ℤ)=(b:ℤ)*x₁-x₀:=by omega
   have hy_z:(y₂:ℤ)=(b:ℤ)*y₁-y₀:=by omega
   rw[hx_z,hy_z]
   linear_combination amJ
  have hcong2:(n:ℤ)∣(y₂:ℤ)-(q:ℤ)*x₂:=by
   have hx_z:(x₂:ℤ)=(b:ℤ)*x₁-x₀:=by omega
   have hy_z:(y₂:ℤ)=(b:ℤ)*y₁-y₀:=by omega
   rw[hx_z,hy_z]
   have hcomb:(b:ℤ)*y₁-y₀-q*(b*x₁-x₀) =
     (b:ℤ)*(y₁-q*x₁)-(y₀-q*x₀):=by ring
   rw[hcomb]
   exact dvd_sub (dvd_mul_of_dvd_right hcong1 _) hcong0
  by_cases h0:y₂=0
  · have hx2_eq:x₂=n:=by
     rw[h0,Nat.cast_zero,mul_zero,zero_sub] at hdet2
     rw[h0,Nat.cast_zero,zero_sub] at hcong2
     have hmul:(y₁:ℤ)*x₂=n:=by linarith
     have hdvd_qx:(n:ℤ)∣(q:ℤ)*x₂:=by
      obtain⟨t,ht⟩:=hcong2
      exact⟨-t,by linarith⟩
     have hcop_z:IsCoprime (n:ℤ) (q:ℤ):=Nat.isCoprime_iff_coprime.mpr hcop
     have hdvd_x:(n:ℤ)∣(x₂:ℤ):=hcop_z.dvd_of_dvd_mul_left hdvd_qx
     have hx2_pos:0<x₂:=by omega
     have hn_le:(n:ℤ)≤(x₂:ℤ):=Int.le_of_dvd (by omega) hdvd_x
     have hx2_le:(x₂:ℤ)≤(n:ℤ):=by
      have:(1:ℤ)*x₂≤(y₁:ℤ)*x₂:=
       mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
     omega
    have hres:k46 x₀ y₀ x₁ y₁ hy₁ hy=([(x₁,y₁),(x₂,0)],[b]):=by
     rw[k46]
     simp only[b,x₂,y₂,h0, ↓reduceDIte]
    rw[hres]
    refine⟨by simp,by simp,rfl,rfl,by simp[hx2_eq], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk0:k=0:=by simp at hk;omega
      subst hk0;exact hb_ge2
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact hx
      · exact hx1_lt
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact hy
      · exact hy₁
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact amJ
      · simpa[h0] using hdet2
    · intro k hk
      have hk':k=0∨k=1∨k=2:=by simp at hk;omega
      rcases hk' with rfl | rfl | rfl
      · exact hcong0
      · exact hcong1
      · simpa[h0] using hcong2
    · intro k hk hkb
      have hk0:k=0:=by simp at hkb;omega
      subst hk0
      exact⟨hx_rec,by simpa[h0] using hy_rec⟩
  · have hy₂_pos:0<y₂:=Nat.pos_of_ne_zero h0
    have hres:k46 x₀ y₀ x₁ y₁ hy₁ hy =
      ((x₁,y₁) :: (k46 x₁ y₁ x₂ y₂ hy₂_pos hby1_lt).1,
       b :: (k46 x₁ y₁ x₂ y₂ hy₂_pos hby1_lt).2):=by
     rw[k46]
     simp only[b,x₂,y₂,h0, ↓reduceDIte]
    have hih:=ih y₂ hby1_lt x₁ y₁ x₂ hy₂_pos hby1_lt hx1_lt hdet2 hcong1 hcong2
    rw[hres]
    unfold k4U at hih ⊢
    dsimp only at hih ⊢
    rcases hih with ⟨hbs_pos,hlen,hr0,hr1,hlast,k5p,hx_st,hy_st,hdet_i,hcong_i,hrec_i⟩
    set tail:=k46 x₁ y₁ x₂ y₂ hy₂_pos hby1_lt
    have hlen':tail.1.length=tail.2.length+1:=by
     simp only[List.length_cons] at hlen;omega
    have htail1_ne:tail.1≠[]:=by
     intro hnil
     have:tail.1.length=0:=by simp[hnil]
     omega
    refine⟨by simp,by simp[hlen'],rfl,rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1:((x₀,y₀) :: (x₁,y₁) :: tail.1).getLast? = ((x₁,y₁) :: tail.1).getLast? := by
       simp
      rw[h1];exact hlast
    · intro k hk
      cases k with
      | zero=>exact hb_ge2
      | succ k=>exact k5p k (by simp at hk;omega)
    · intro j hj
      cases j with
      | zero=>exact hx
      | succ j=>exact hx_st j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro j hj
      cases j with
      | zero=>exact hy
      | succ j=>exact hy_st j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro j hj
      cases j with
      | zero=>exact amJ
      | succ j=>exact hdet_i j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro k hk
      cases k with
      | zero=>exact hcong0
      | succ k=>exact hcong_i k (by simp only[List.length_cons] at hk ⊢;omega)
    · intro k hk hkb
      cases k with
      | zero=>
       have ht0:tail.1[0]'(by omega)=(x₂,y₂):=by
        have h1:((x₁,y₁) :: tail.1)[1]? = some (x₂,y₂):=hr1
        simp only[List.getElem?_cons_succ] at h1
        have hlt:0<tail.1.length:=by omega
        rw[List.getElem?_eq_getElem hlt] at h1
        exact Option.some.inj h1
       simp only[List.getElem_cons_zero,List.getElem_cons_succ,ht0]
       exact⟨hx_rec,hy_rec⟩
      | succ k=>
       exact hrec_i k (by simp only[List.length_cons] at hk ⊢;omega) (by simp only[List.length_cons] at hkb ⊢;omega)
def k5Q(n q:ℕ)(hn:2≤n)(hq1:1≤q)(hqn:q<n)(hcop:Nat.Coprime n q):
  k4W n q:=by
 have hspec:=k47 n q hn hq1 hqn hcop q 0 n 1 (by omega) hqn (by omega)
  (by simp) (by simp) (by simp)
 unfold k4U at hspec
 dsimp only at hspec
 set res:=k46 0 n 1 q (by omega) hqn
 set ate:=(0,n) :: res.1
 set bs:=res.2
 rcases hspec with ⟨hbs_pos,hlen,hr0,hr1,hlast,k5p,hx_st,hy_st,hdet_i,hcong_i,hrec_i⟩
 have hbs_pos':1≤bs.length:=hbs_pos
 have hlen':ate.length=bs.length+2:=hlen
 refine
  { r:=bs.length
    k5D:=hbs_pos'
    ray:=fun k=>ate[k.1]'(by omega)
    b:=fun k=>bs[k.1]'k.2
    k5p:=fun k=>k5p k.1 k.2
    k5E:=by rfl
    k5F:=by
     have hlt:1<ate.length:=by omega
     have h1:ate[1]? = some (1,q):=hr1
     rw[List.getElem?_eq_getElem hlt] at h1
     exact Option.some.inj h1
    k5G:=by
     have hlt:ate.length-1<ate.length:=by omega
     have h1:ate.getLast? = some (ate[ate.length-1]'hlt):=
      (List.getLast?_eq_getElem? (l:=ate)).trans (List.getElem?_eq_getElem hlt)
     rw[hlast] at h1
     have hidx:bs.length+1=ate.length-1:=by omega
     simpa[hidx] using (Option.some.inj h1).symm
    k5J:=fun j=>hx_st j.1 (by omega)
    k5K:=fun j=>hy_st j.1 (by omega)
    amJ:=fun j=>hdet_i j.1 (by omega)
    k5q:=fun k=>hcong_i k.1 (by omega)
    k5H:=fun k=>(hrec_i k.1 (by omega) k.2).1
    k5I:=fun k=>(hrec_i k.1 (by omega) k.2).2 }
variable{n q:ℕ}(F:k4W n q)
lemma k6g(k:Fin (F.r+2)):(F.ray k).1≤n:=by
 have hmono:∀a b:Fin (F.r+2),a≤b→(F.ray a).1≤(F.ray b).1:=by
  intro a b hab
  have hstep:∀d:ℕ, ∀i (hi:i+d<F.r+2),
    (F.ray ⟨i,by omega⟩).1≤(F.ray ⟨i+d,hi⟩).1:=by
   intro d
   induction d with
   | zero=>intro i hi;exact le_rfl
   | succ d ih=>
    intro i hi
    have h1:=ih i (by omega)
    have h2:=F.k5J ⟨i+d,by omega⟩
    exact le_trans h1 (le_of_lt h2)
  have hd:a.1+(b.1-a.1)=b.1:=Nat.add_sub_of_le hab
  have h:=hstep (b.1-a.1) a.1 (by omega)
  simpa[hd] using h
 have hle:=hmono k ⟨F.r+1,by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp only;omega))
 simpa[F.k5G] using hle
lemma k6h(k:Fin (F.r+2)):(F.ray k).2≤n:=by
 have hanti:∀a b:Fin (F.r+2),a≤b→(F.ray b).2≤(F.ray a).2:=by
  intro a b hab
  have hstep:∀d:ℕ, ∀i (hi:i+d<F.r+2),
    (F.ray ⟨i+d,hi⟩).2≤(F.ray ⟨i,by omega⟩).2:=by
   intro d
   induction d with
   | zero=>intro i hi;exact le_rfl
   | succ d ih=>
    intro i hi
    have h1:=ih i (by omega)
    have h2:=F.k5K ⟨i+d,by omega⟩
    exact le_trans (le_of_lt h2) h1
  have hd:a.1+(b.1-a.1)=b.1:=Nat.add_sub_of_le hab
  have h:=hstep (b.1-a.1) a.1 (by omega)
  simpa[hd] using h
 have hle:=hanti ⟨0,by omega⟩ k (Fin.le_iff_val_le_val.mpr (by dsimp only;omega))
 rw[F.k5E] at hle
 exact hle
lemma k6i{k:Fin (F.r+2)}(hk:k.1<F.r+1):1≤(F.ray k).2:=by
 have hanti:∀d:ℕ, ∀i (hi:i+d<F.r+2),
   (F.ray ⟨i+d,hi⟩).2≤(F.ray ⟨i,by omega⟩).2:=by
  intro d;induction d with
  | zero=>intro i _;exact le_rfl
  | succ d ih=>
   intro i hi
   exact le_trans (le_of_lt (F.k5K ⟨i+d,by omega⟩)) (ih i (by omega))
 have hlt:(F.ray ⟨F.r+1,by omega⟩).2<(F.ray k).2:=by
  have hstep:=F.k5K ⟨k.1,hk⟩
  have hle:(F.ray ⟨F.r+1,by omega⟩).2≤(F.ray ⟨k.1+1,by omega⟩).2:=by
   have hd:(k.1+1)+(F.r-k.1)=F.r+1:=by omega
   simpa[hd] using hanti (F.r-k.1) (k.1+1) (by omega)
  exact lt_of_le_of_lt hle hstep
 simp[F.k5G] at hlt
 omega
def k6d(k:Fin (F.r+2)):ℤ×ℤ:=
 ((F.ray k).1,(F.ray k).2)
def k5e(j:Fin (F.r+1)):ℤ×ℤ:=
 (-((F.ray j.succ).2:ℤ),((F.ray j.succ).1:ℤ))
def k5g(j:Fin (F.r+1)):ℤ×ℤ:=
 (((F.ray j.castSucc).2:ℤ), -((F.ray j.castSucc).1:ℤ))
def k4Z(n q:ℕ)(m:ℤ×ℤ):Prop:=
 (n:ℤ)∣m.1+(q:ℤ)*m.2
lemma k5f(j:Fin (F.r+1)):k4Z n q (F.k5e j):=by
 have h:=F.k5q j.succ
 obtain⟨t,ht⟩:=h
 refine⟨-t, ?_⟩
 dsimp only[k5e]
 linarith
lemma k5h(j:Fin (F.r+1)):k4Z n q (F.k5g j):=by
 have h:=F.k5q j.castSucc
 obtain⟨t,ht⟩:=h
 refine⟨t, ?_⟩
 dsimp only[k5g]
 linarith
lemma k5i{m:ℤ×ℤ}(hm:k4Z n q m)(k:Fin (F.r+2)):
  (n:ℤ)∣k5d m (F.k6d k):=by
 obtain⟨t₁,ht₁⟩:=hm
 obtain⟨t₂,ht₂⟩:=F.k5q k
 refine⟨t₁*(F.ray k).1+m.2*t₂, ?_⟩
 dsimp only[k5d,k6d]
 linear_combination (F.ray k).1*ht₁+m.2*ht₂
def pair(m:ℤ×ℤ)(k:Fin (F.r+2)):ℤ:=
 k5d m (F.k6d k)/(n:ℤ)
lemma mul_pair{m:ℤ×ℤ}(hm:k4Z n q m)(k:Fin (F.r+2)):
  (n:ℤ)*F.pair m k=k5d m (F.k6d k):=by
 unfold pair
 exact Int.mul_ediv_cancel' (F.k5i hm k)
lemma pair_add(hn:0<n){m₁ m₂:ℤ×ℤ}
  (h₁:k4Z n q m₁)(h₂:k4Z n q m₂)(k:Fin (F.r+2)):
  F.pair (m₁.1+m₂.1,m₁.2+m₂.2) k=F.pair m₁ k+F.pair m₂ k:=by
 have hsum:k4Z n q (m₁.1+m₂.1,m₁.2+m₂.2):=by
  obtain⟨t₁,ht₁⟩:=h₁;obtain⟨t₂,ht₂⟩:=h₂
  exact⟨t₁+t₂,by dsimp only;linear_combination ht₁+ht₂⟩
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[mul_add,F.mul_pair hsum,F.mul_pair h₁,F.mul_pair h₂]
 dsimp only[k5d,k6d]
 ring
lemma k5Y(hn:0<n)(c:ℤ){m:ℤ×ℤ}(hm:k4Z n q m)(k:Fin (F.r+2)):
  F.pair (c*m.1,c*m.2) k=c*F.pair m k:=by
 have hsc:k4Z n q (c*m.1,c*m.2):=by
  obtain⟨t,ht⟩:=hm;exact⟨c*t,by dsimp only;linear_combination c*ht⟩
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hsc,mul_left_comm,F.mul_pair hm]
 dsimp only[k5d,k6d]
 ring
lemma k5R(hn:0<n)(j:Fin (F.r+1)):F.pair (F.k5e j) j.castSucc=1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.k5f j),mul_one]
 dsimp only[k5d,k5e,k6d]
 linear_combination -(F.amJ j)
lemma k5S(hn:0<n)(j:Fin (F.r+1)):F.pair (F.k5e j) j.succ=0:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.k5f j),mul_zero]
 dsimp only[k5d,k5e,k6d]
 ring
lemma k5T(hn:0<n)(j:Fin (F.r+1)):F.pair (F.k5g j) j.castSucc=0:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.k5h j),mul_zero]
 dsimp only[k5d,k5g,k6d]
 ring
lemma k5U(hn:0<n)(j:Fin (F.r+1)):F.pair (F.k5g j) j.succ=1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.k5h j),mul_one]
 dsimp only[k5d,k5g,k6d]
 linear_combination -(F.amJ j)
lemma k55(hn:0<n){m:ℤ×ℤ}(hm:k4Z n q m):
  F.pair m ⟨0,by omega⟩=m.2:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hm]
 dsimp only[k5d,k6d]
 rw[F.k5E]
 simp[mul_comm]
lemma k5W(hn:0<n){m:ℤ×ℤ}(hm:k4Z n q m):
  F.pair m ⟨F.r+1,by omega⟩=m.1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hm]
 simp[k5d,k6d,F.k5G,mul_comm]
lemma k5n(hn:0<n){m:ℤ×ℤ}(hm:k4Z n q m)(j:Fin (F.r+1)):
  m=(F.pair m j.castSucc*(F.k5e j).1+F.pair m j.succ*(F.k5g j).1,
     F.pair m j.castSucc*(F.k5e j).2+F.pair m j.succ*(F.k5g j).2):=by
 have hn0:(n:ℤ)≠0:=by omega
 have hp1:=F.mul_pair hm j.castSucc
 have hp2:=F.mul_pair hm j.succ
 have hd:=F.amJ j
 dsimp only[k5d,k6d] at hp1 hp2
 ext
 · apply mul_left_cancel₀ hn0
   dsimp only[k5e,k5g]
   linear_combination ((F.ray j.succ).2:ℤ)*hp1-((F.ray j.castSucc).2:ℤ)*hp2+m.1*hd
 · apply mul_left_cancel₀ hn0
   dsimp only[k5e,k5g]
   linear_combination -((F.ray j.succ).1:ℤ)*hp1+((F.ray j.castSucc).1:ℤ)*hp2+m.2*hd
lemma k5X(hn:0<n){m:ℤ×ℤ}(hm:k4Z n q m)(k:Fin F.r):
  F.pair m ⟨k.1,by omega⟩+F.pair m ⟨k.1+2,by omega⟩ =
   (F.b k:ℤ)*F.pair m ⟨k.1+1,by omega⟩:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[mul_add,F.mul_pair hm,F.mul_pair hm,mul_left_comm,F.mul_pair hm]
 dsimp only[k5d,k6d]
 have h1z:((F.ray ⟨k.1,by omega⟩).1:ℤ)+((F.ray ⟨k.1+2,by omega⟩).1:ℤ) =
   (F.b k:ℤ)*((F.ray ⟨k.1+1,by omega⟩).1:ℤ):=by exact_mod_cast F.k5H k
 have h2z:((F.ray ⟨k.1,by omega⟩).2:ℤ)+((F.ray ⟨k.1+2,by omega⟩).2:ℤ) =
   (F.b k:ℤ)*((F.ray ⟨k.1+1,by omega⟩).2:ℤ):=by exact_mod_cast F.k5I k
 linear_combination m.1*h1z+m.2*h2z
lemma k41(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  |F.pair (F.k5e j) k| ≤ (n:ℤ):=by
 have hn0:(0:ℤ)<n:=by omega
 have hmul:(n:ℤ)*F.pair (F.k5e j) k =
   -((F.ray j.succ).2:ℤ)*(F.ray k).1+((F.ray j.succ).1:ℤ)*(F.ray k).2:=
  F.mul_pair (F.k5f j) k
 have h1:((F.ray j.succ).2:ℤ)≤n:=by exact_mod_cast F.k6h j.succ
 have h2:((F.ray j.succ).1:ℤ)≤n:=by exact_mod_cast F.k6g j.succ
 have h3:((F.ray k).1:ℤ)≤n:=by exact_mod_cast F.k6g k
 have h4:((F.ray k).2:ℤ)≤n:=by exact_mod_cast F.k6h k
 have hprod1:((F.ray j.succ).2:ℤ)*(F.ray k).1≤(n:ℤ)*n:=
  mul_le_mul h1 h3 (by omega) (by omega)
 have hprod2:((F.ray j.succ).1:ℤ)*(F.ray k).2≤(n:ℤ)*n:=
  mul_le_mul h2 h4 (by omega) (by omega)
 have hprod1_nn:0≤((F.ray j.succ).2:ℤ)*(F.ray k).1:=by positivity
 have hprod2_nn:0≤((F.ray j.succ).1:ℤ)*(F.ray k).2:=by positivity
 rw[abs_le]
 constructor
 · nlinarith
 · nlinarith
lemma k42(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  |F.pair (F.k5g j) k| ≤ (n:ℤ):=by
 have hn0:(0:ℤ)<n:=by omega
 have hmul:(n:ℤ)*F.pair (F.k5g j) k =
   ((F.ray j.castSucc).2:ℤ)*(F.ray k).1-((F.ray j.castSucc).1:ℤ)*(F.ray k).2:=by
  rw[F.mul_pair (F.k5h j)]
  dsimp only[k5d,k5g,k6d]
  ring
 have h1:((F.ray j.castSucc).2:ℤ)≤n:=by exact_mod_cast F.k6h j.castSucc
 have h2:((F.ray j.castSucc).1:ℤ)≤n:=by exact_mod_cast F.k6g j.castSucc
 have h3:((F.ray k).1:ℤ)≤n:=by exact_mod_cast F.k6g k
 have h4:((F.ray k).2:ℤ)≤n:=by exact_mod_cast F.k6h k
 have hprod1:((F.ray j.castSucc).2:ℤ)*(F.ray k).1≤(n:ℤ)*n:=
  mul_le_mul h1 h3 (by omega) (by omega)
 have hprod2:((F.ray j.castSucc).1:ℤ)*(F.ray k).2≤(n:ℤ)*n:=
  mul_le_mul h2 h4 (by omega) (by omega)
 have hprod1_nn:0≤((F.ray j.castSucc).2:ℤ)*(F.ray k).1:=by positivity
 have hprod2_nn:0≤((F.ray j.castSucc).1:ℤ)*(F.ray k).2:=by positivity
 rw[abs_le]
 constructor
 · nlinarith
 · nlinarith
def weight(k:Fin (F.r+2)):ℤ:=
 (n:ℤ)*(k.1:ℤ)*((F.r+1-k.1:ℕ):ℤ)
lemma k6q:F.weight ⟨0,by omega⟩=0:=by simp[weight]
lemma k6o:F.weight ⟨F.r+1,by omega⟩=0:=by simp[weight]
lemma weight_nonneg(k:Fin (F.r+2)):0≤F.weight k:=by
 unfold weight;positivity
lemma k6p(k:Fin F.r):
  2*(n:ℤ) ≤
   (F.b k:ℤ)*F.weight ⟨k.1+1,by omega⟩ -
    F.weight ⟨k.1,by omega⟩-F.weight ⟨k.1+2,by omega⟩:=by
 have hb:(2:ℤ)≤F.b k:=by exact_mod_cast F.k5p k
 have hw_nn:0≤F.weight ⟨k.1+1,by omega⟩:=F.weight_nonneg _
 have h1:2*F.weight ⟨k.1+1,by omega⟩≤(F.b k:ℤ)*F.weight ⟨k.1+1,by omega⟩:=
  mul_le_mul_of_nonneg_right hb hw_nn
 have h2:2*F.weight ⟨k.1+1,by omega⟩-F.weight ⟨k.1,by omega⟩-F.weight ⟨k.1+2,by omega⟩ =
   2*(n:ℤ):=by
  unfold weight
  have ha:((F.r+1-k.1:ℕ):ℤ)=(F.r:ℤ)+1-k.1:=by omega
  have hb':((F.r+1-(k.1+1):ℕ):ℤ)=(F.r:ℤ)-k.1:=by omega
  have hc:((F.r+1-(k.1+2):ℕ):ℤ)=(F.r:ℤ)-1-k.1:=by omega
  simp only[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw[ha,hb',hc]
  ring
 linarith
def vertex(j:Fin (F.r+1)):ℤ×ℤ:=
 (F.weight j.castSucc*(F.k5e j).1+F.weight j.succ*(F.k5g j).1,
  F.weight j.castSucc*(F.k5e j).2+F.weight j.succ*(F.k5g j).2)
lemma vertex_mem(j:Fin (F.r+1)):k4Z n q (F.vertex j):=by
 obtain⟨tx,htx⟩:=F.k5f j
 obtain⟨ty,hty⟩:=F.k5h j
 refine⟨F.weight j.castSucc*tx+F.weight j.succ*ty, ?_⟩
 dsimp only[vertex]
 linear_combination F.weight j.castSucc*htx+F.weight j.succ*hty
lemma k53(hn:0<n)(j:Fin (F.r+1)):
  F.pair (F.vertex j) j.castSucc=F.weight j.castSucc:=by
 have hx_sc:k4Z n q (F.weight j.castSucc*(F.k5e j).1,F.weight j.castSucc*(F.k5e j).2):=by
  obtain⟨t,ht⟩:=F.k5f j
  exact⟨F.weight j.castSucc*t,by linear_combination F.weight j.castSucc*ht⟩
 have hy_sc:k4Z n q (F.weight j.succ*(F.k5g j).1,F.weight j.succ*(F.k5g j).2):=by
  obtain⟨t,ht⟩:=F.k5h j
  exact⟨F.weight j.succ*t,by linear_combination F.weight j.succ*ht⟩
 have h1:=F.pair_add hn hx_sc hy_sc j.castSucc
 change F.pair (F.weight j.castSucc*(F.k5e j).1+F.weight j.succ*(F.k5g j).1,
  F.weight j.castSucc*(F.k5e j).2+F.weight j.succ*(F.k5g j).2) j.castSucc=_
 rw[h1,F.k5Y hn _ (F.k5f j),F.k5Y hn _ (F.k5h j),
  F.k5R hn,F.k5T hn]
 ring
lemma k54(hn:0<n)(j:Fin (F.r+1)):
  F.pair (F.vertex j) j.succ=F.weight j.succ:=by
 have hx_sc:k4Z n q (F.weight j.castSucc*(F.k5e j).1,F.weight j.castSucc*(F.k5e j).2):=by
  obtain⟨t,ht⟩:=F.k5f j
  exact⟨F.weight j.castSucc*t,by linear_combination F.weight j.castSucc*ht⟩
 have hy_sc:k4Z n q (F.weight j.succ*(F.k5g j).1,F.weight j.succ*(F.k5g j).2):=by
  obtain⟨t,ht⟩:=F.k5h j
  exact⟨F.weight j.succ*t,by linear_combination F.weight j.succ*ht⟩
 have h1:=F.pair_add hn hx_sc hy_sc j.succ
 change F.pair (F.weight j.castSucc*(F.k5e j).1+F.weight j.succ*(F.k5g j).1,
  F.weight j.castSucc*(F.k5e j).2+F.weight j.succ*(F.k5g j).2) j.succ=_
 rw[h1,F.k5Y hn _ (F.k5f j),F.k5Y hn _ (F.k5h j),
  F.k5S hn,F.k5U hn]
 ring
lemma k52(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2))
  (hk1:k≠j.castSucc)(hk2:k≠j.succ):
  F.weight k+2*(n:ℤ)≤F.pair (F.vertex j) k:=by
 let g:ℕ→ℤ:=fun t=>if ht:t<F.r+2 then F.pair (F.vertex j) ⟨t,ht⟩-F.weight ⟨t,ht⟩ else 0
 have hg_val:∀(t:Fin (F.r+2)),g t.1=F.pair (F.vertex j) t-F.weight t:=fun t=>by
  simp only[g,dite_eq_left t.2]
 have hg_j:g j.1=0:=by
  have:=hg_val j.castSucc
  simp[F.k53 hn] at this
  exact this
 have hg_j1:g (j.1+1)=0:=by
  have:=hg_val j.succ
  simp[F.k54 hn] at this
  exact this
 have hstep:∀(t:ℕ) (ht:t<F.r),
   g t+g (t+2)≥(F.b ⟨t,ht⟩:ℤ)*g (t+1)+2*(n:ℤ):=by
  intro t ht
  have h0:=hg_val ⟨t,by omega⟩
  have h1:=hg_val ⟨t+1,by omega⟩
  have h2:=hg_val ⟨t+2,by omega⟩
  have hpr:=F.k5X hn (F.vertex_mem j) ⟨t,ht⟩
  have hcv:=F.k6p ⟨t,ht⟩
  dsimp only at h0 h1 h2 hpr hcv
  rw[h0,h1,h2,mul_sub]
  linarith
 have hright:∀d:ℕ,j.1+1+d<F.r+2 →
   0≤g (j.1+1+d) ∧
   (1≤d→2*(n:ℤ)≤g (j.1+1+d)∧g (j.1+d)≤g (j.1+1+d)):=by
  intro d
  induction d with
  | zero=>
   intro _
   refine⟨by simp[hg_j1],fun h=>by omega⟩
  | succ d ih=>
   intro hd
   cases d with
   | zero=>
    have hst:=hstep j.1 (by omega)
    rw[hg_j,hg_j1,mul_zero,zero_add,zero_add] at hst
    have hge:2*(n:ℤ)≤g (j.1+2):=by linarith
    refine⟨by linarith,fun _=>⟨hge,by rw[hg_j1];linarith⟩⟩
   | succ d=>
    have ih_prev:=ih (by omega)
    have⟨h2n_prev,hmono_prev⟩:=ih_prev.2 (by omega)
    have hst:=hstep (j.1+d+1) (by omega)
    have hb:(2:ℤ)≤F.b ⟨j.1+d+1,by omega⟩:=by
     exact_mod_cast F.k5p ⟨j.1+d+1,by omega⟩
    have heq1:j.1+1+(d+1)=j.1+d+2:=by omega
    have heq2:j.1+(d+1)=j.1+d+1:=by omega
    have heq3:j.1+1+(d+1+1)=j.1+d+3:=by omega
    have heq4:j.1+(d+1+1)=j.1+d+2:=by omega
    rw[heq1] at ih_prev h2n_prev hmono_prev
    rw[heq2] at hmono_prev
    rw[heq3,heq4]
    have hmul:2*g (j.1+d+2)≤(F.b ⟨j.1+d+1,by omega⟩:ℤ)*g (j.1+d+2):=
     mul_le_mul_of_nonneg_right hb ih_prev.1
    have hst':g (j.1+d+1)+g (j.1+d+3) ≥
      (F.b ⟨j.1+d+1,by omega⟩:ℤ)*g (j.1+d+2)+2*(n:ℤ):=hst
    refine⟨by linarith,fun _=>⟨by linarith,by linarith⟩⟩
 have hleft:∀d:ℕ,d≤j.1 →
   0≤g (j.1-d) ∧
   (1≤d→2*(n:ℤ)≤g (j.1-d)∧g (j.1-d+1)≤g (j.1-d)):=by
  intro d
  induction d with
  | zero=>
   intro _
   refine⟨by simp[hg_j],fun h=>by omega⟩
  | succ d ih=>
   intro hd
   cases d with
   | zero=>
    have hst:=hstep (j.1-1) (by omega)
    have heq1:j.1-1+1=j.1:=by omega
    have heq2:j.1-1+2=j.1+1:=by omega
    rw[heq1,heq2,hg_j,hg_j1] at hst
    refine⟨by linarith,fun _=>⟨by linarith,by rw[heq1,hg_j];linarith⟩⟩
   | succ d=>
    have ih_prev:=ih (by omega)
    have⟨h2n_prev,hmono_prev⟩:=ih_prev.2 (by omega)
    have hst:=hstep (j.1-(d+2)) (by omega)
    have hb:(2:ℤ)≤F.b ⟨j.1-(d+2),by omega⟩:=by
     exact_mod_cast F.k5p ⟨j.1-(d+2),by omega⟩
    have heq1:j.1-(d+2)+1=j.1-(d+1):=by omega
    have heq2:j.1-(d+2)+2=j.1-(d+1)+1:=by omega
    rw[heq1,heq2] at hst
    have hmul:2*g (j.1-(d+1))≤(F.b ⟨j.1-(d+2),by omega⟩:ℤ)*g (j.1-(d+1)):=
     mul_le_mul_of_nonneg_right hb ih_prev.1
    refine⟨by linarith,fun _=>⟨by linarith,by rw[heq1];linarith⟩⟩
 have hcases:k.1<j.1∨j.1+1<k.1:=by
  have h1:k.1≠j.1:=fun h=>hk1 (Fin.ext h)
  have h2:k.1≠j.1+1:=fun h=>hk2 (Fin.ext h)
  omega
 rcases hcases with hlt | hgt
 · have h:=(hleft (j.1-k.1) (by omega)).2 (by omega)
   have heq:j.1-(j.1-k.1)=k.1:=by omega
   rw[heq,hg_val k] at h
   linarith
 · have h:=(hright (k.1-(j.1+1)) (by omega)).2 (by omega)
   have heq:j.1+1+(k.1-(j.1+1))=k.1:=by omega
   rw[heq,hg_val k] at h
   linarith
lemma k51(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair (F.vertex j) k:=by
 by_cases h1:k=j.castSucc
 · subst h1;exact le_of_eq (F.k53 hn j).symm
 · by_cases h2:k=j.succ
   · subst h2;exact le_of_eq (F.k54 hn j).symm
   · have:=F.k52 hn j k h1 h2
     linarith
lemma k5Z(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair ((F.vertex j).1+(F.k5e j).1,(F.vertex j).2+(F.k5e j).2) k:=by
 rw[F.pair_add hn (F.vertex_mem j) (F.k5f j)]
 by_cases h1:k=j.castSucc
 · subst h1;rw[F.k53 hn,F.k5R hn];omega
 · by_cases h2:k=j.succ
   · subst h2;rw[F.k54 hn,F.k5S hn];omega
   · have hv:=F.k52 hn j k h1 h2
     have hx:=(abs_le.mp (F.k41 hn j k)).1
     linarith
lemma k50(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair ((F.vertex j).1+(F.k5g j).1,(F.vertex j).2+(F.k5g j).2) k:=by
 rw[F.pair_add hn (F.vertex_mem j) (F.k5h j)]
 by_cases h1:k=j.castSucc
 · subst h1;rw[F.k53 hn,F.k5T hn];omega
 · by_cases h2:k=j.succ
   · subst h2;rw[F.k54 hn,F.k5U hn];omega
   · have hv:=F.k52 hn j k h1 h2
     have hy:=(abs_le.mp (F.k42 hn j k)).1
     linarith
lemma k6n:(F.vertex ⟨0,by omega⟩).2=0:=by
 dsimp only[vertex,k5e,k5g]
 have h0:(⟨0,by omega⟩:Fin (F.r+1)).castSucc=⟨0,by omega⟩:=rfl
 have h1:(⟨0,by omega⟩:Fin (F.r+1)).succ=⟨1,by omega⟩:=rfl
 rw[h0,h1,F.k5E,F.k6q]
 simp
lemma k6m:(F.vertex ⟨F.r,by omega⟩).1=0:=by
 simp[vertex,k5e,k5g,F.k5G,F.k6o]
theorem k5m(hn:0<n){m:ℤ×ℤ}(hm:k4Z n q m)
  (hI:∀k:Fin (F.r+2),F.weight k≤F.pair m k):
  ∃(j₁ j₂:Fin (F.r+1)) (l₁ l₂:ℕ),0<l₂ ∧
   0≤((l₁+l₂:ℕ):ℤ)*m.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1 ∧
   0≤((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2:=by
 have hm1_nn:0≤ m.1:=by
  rw[←F.k5W hn hm];exact le_trans (F.weight_nonneg _) (hI _)
 have hm2_nn:0≤ m.2:=by
  rw[←F.k55 hn hm];exact le_trans (F.weight_nonneg _) (hI _)
 by_cases hbig:(F.vertex ⟨0,by omega⟩).1≤ m.1
 · refine⟨⟨0,by omega⟩,⟨0,by omega⟩,0,1,by omega, ?_, ?_⟩
   · have h0:(⟨0,by omega⟩:Fin (F.r+1))=0:=rfl
     simp only[zero_add,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,sub_zero]
     linarith
   · simp only[zero_add,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,sub_zero]
     rw[F.k6n]
     linarith
 · push Not at hbig
   have hex_j:∃j:Fin F.r,(F.vertex j.succ).1≤ m.1∧m.1<(F.vertex j.castSucc).1:=by
    have k5r:∀s:ℕ,(hs:s≤F.r) →
      m.1<(F.vertex ⟨F.r-s,by omega⟩).1 →
      ∃j:Fin F.r,(F.vertex j.succ).1≤ m.1∧m.1<(F.vertex j.castSucc).1:=by
     intro s
     induction s with
     | zero=>
      intro _ hlt
      have h0:(F.vertex ⟨F.r-0,by omega⟩).1=0:=by simpa using F.k6m
      omega
     | succ s ih=>
      intro hs hlt
      by_cases hnext:(F.vertex ⟨F.r-s,by omega⟩).1≤ m.1
      · refine⟨⟨F.r-(s+1),by omega⟩, ?_, ?_⟩
        · have hidx:(⟨F.r-(s+1),by omega⟩:Fin F.r).succ=⟨F.r-s,by omega⟩:=
           Fin.ext (by simp only[Fin.val_succ];omega)
          rw[hidx];exact hnext
        · exact hlt
      · push Not at hnext
        exact ih (by omega) hnext
    have h0:(⟨F.r-F.r,by omega⟩:Fin (F.r+1))=⟨0,by omega⟩:=
     Fin.ext (by dsimp only;omega)
    exact k5r F.r (le_refl F.r) (by rw[h0];exact hbig)
   obtain⟨j,hj_lo,hj_hi⟩:=hex_j
   let l₁:ℕ:=Int.toNat (m.1-(F.vertex j.succ).1)
   let l₂:ℕ:=Int.toNat ((F.vertex j.castSucc).1-m.1)
   have hl₁:(l₁:ℤ)=m.1-(F.vertex j.succ).1:=Int.toNat_of_nonneg (by linarith)
   have hl₂:(l₂:ℤ)=(F.vertex j.castSucc).1-m.1:=Int.toNat_of_nonneg (by linarith)
   have hl₂_pos:0<l₂:=by omega
   refine⟨j.castSucc,j.succ,l₁,l₂,hl₂_pos, ?_, ?_⟩
   · have hsum_z:((l₁+l₂:ℕ):ℤ)=(F.vertex j.castSucc).1-(F.vertex j.succ).1:=by
      rw[Nat.cast_add,hl₁,hl₂];ring
     rw[hsum_z,hl₁,hl₂]
     linarith
   ·
    have hsum_z:((l₁+l₂:ℕ):ℤ)=(F.vertex j.castSucc).1-(F.vertex j.succ).1:=by
     rw[Nat.cast_add,hl₁,hl₂];ring
    have hfst0:((l₁+l₂:ℕ):ℤ)*m.1-(l₁:ℤ)*(F.vertex j.castSucc).1 -
      (l₂:ℤ)*(F.vertex j.succ).1=0:=by
     rw[hsum_z,hl₁,hl₂];ring
    have hdot_m:(n:ℤ)*F.weight ⟨j.1+1,by omega⟩ ≤
      k5d m (F.k6d ⟨j.1+1,by omega⟩):=by
     rw[←F.mul_pair hm]
     exact mul_le_mul_of_nonneg_left (hI _) (by omega)
    have hdot_j:k5d (F.vertex j.castSucc) (F.k6d ⟨j.1+1,by omega⟩) =
      (n:ℤ)*F.weight ⟨j.1+1,by omega⟩:=by
     rw[←F.mul_pair (F.vertex_mem j.castSucc)]
     exact congr_arg ((n:ℤ) * ·) (F.k54 hn j.castSucc)
    have hdot_j1:k5d (F.vertex j.succ) (F.k6d ⟨j.1+1,by omega⟩) =
      (n:ℤ)*F.weight ⟨j.1+1,by omega⟩:=by
     rw[←F.mul_pair (F.vertex_mem j.succ)]
     exact congr_arg ((n:ℤ) * ·) (F.k53 hn j.succ)
    have hcomb:(((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j.castSucc).2 -
      (l₂:ℤ)*(F.vertex j.succ).2)*((F.ray ⟨j.1+1,by omega⟩).2:ℤ) =
      ((l₁+l₂:ℕ):ℤ)*k5d m (F.k6d ⟨j.1+1,by omega⟩) -
      (l₁:ℤ)*k5d (F.vertex j.castSucc) (F.k6d ⟨j.1+1,by omega⟩) -
      (l₂:ℤ)*k5d (F.vertex j.succ) (F.k6d ⟨j.1+1,by omega⟩):=by
     dsimp only[k5d,k6d]
     linear_combination -((F.ray ⟨j.1+1,by omega⟩).1:ℤ)*hfst0
    have hcomb_nn:0≤(((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j.castSucc).2 -
      (l₂:ℤ)*(F.vertex j.succ).2)*((F.ray ⟨j.1+1,by omega⟩).2:ℤ):=by
     rw[hcomb,hdot_j,hdot_j1]
     have h1:((l₁+l₂:ℕ):ℤ)*((n:ℤ)*F.weight ⟨j.1+1,by omega⟩) ≤
       ((l₁+l₂:ℕ):ℤ)*k5d m (F.k6d ⟨j.1+1,by omega⟩):=
      mul_le_mul_of_nonneg_left hdot_m (by positivity)
     rw[Nat.cast_add] at h1 ⊢
     linarith
    have hy_pos:(0:ℤ)<((F.ray ⟨j.1+1,by omega⟩).2:ℤ):=by
     have:=F.k6i (k:=⟨j.1+1,by omega⟩) (by dsimp only;omega)
     omega
    exact nonneg_of_mul_nonneg_left hcomb_nn hy_pos
end k4W
section FormalCyclicQuotient
def k40(C:Type*)[Field C](n q:ℕ)
  (f:PowerSeries (PowerSeries C)):Prop:=
 ∀a b:ℕ,PowerSeries.coeff a (PowerSeries.coeff b f)≠0→n∣a+q*b
def k4V(C:Type*)[Field C](n q:ℕ):
  Subalgebra C (PowerSeries (PowerSeries C)) where
 carrier:={ f | k40 C n q f }
 zero_mem':=fun a b h=>absurd (by simp) h
 one_mem':=fun a b h=>by
  by_cases hb:b=0
  · subst hb
    by_cases ha:a=0
    · subst ha;simp
    · exfalso;apply h;simp[PowerSeries.coeff_one,ha]
  · exfalso;apply h;simp[PowerSeries.coeff_one,hb]
 add_mem':=fun {f g} hf hg a b hab=>by
  rw[map_add,map_add] at hab
  by_cases h1:PowerSeries.coeff a (PowerSeries.coeff b f)=0
  · rw[h1,zero_add] at hab;exact hg a b hab
  · exact hf a b h1
 mul_mem':=fun {f g} hf hg a b hab=>by
  rw[PowerSeries.coeff_mul,map_sum] at hab
  have hex:∃p∈Finset.antidiagonal b,
    PowerSeries.coeff a (PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g)≠0:=by
   by_contra hall
   push Not at hall
   exact hab (Finset.sum_eq_zero hall)
  obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex
  rw[Finset.mem_antidiagonal] at hb_mem
  rw[PowerSeries.coeff_mul] at hb_ne
  have hex2:∃p∈Finset.antidiagonal a,
    PowerSeries.coeff p.1 (PowerSeries.coeff b₁ f) *
     PowerSeries.coeff p.2 (PowerSeries.coeff b₂ g)≠0:=by
   by_contra hall
   push Not at hall
   exact hb_ne (Finset.sum_eq_zero hall)
  obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
  rw[Finset.mem_antidiagonal] at ha_mem
  have h1:=hf a₁ b₁ (left_ne_zero_of_mul ha_ne)
  have h2:=hg a₂ b₂ (right_ne_zero_of_mul ha_ne)
  have hsum:a+q*b=(a₁+q*b₁)+(a₂+q*b₂):=by
   rw[←ha_mem, ←hb_mem];ring
  rw[hsum]
  exact dvd_add h1 h2
 algebraMap_mem':=fun c a b h=>by
  have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
    PowerSeries.C (PowerSeries.C c):=by
   simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
  rw[hmap] at h
  by_cases hb:b=0
  · subst hb
    by_cases ha:a=0
    · subst ha;simp
    · exfalso;apply h;simp[PowerSeries.coeff_C,ha]
  · exfalso;apply h;simp[PowerSeries.coeff_C,hb]
noncomputable def k5N(C:Type*)[Field C](a b:ℕ):PowerSeries (PowerSeries C):=
 (PowerSeries.C (PowerSeries.X:PowerSeries C))^a*(PowerSeries.X:PowerSeries (PowerSeries C))^b
lemma k48(C:Type*)[Field C](a b i j:ℕ):
  PowerSeries.coeff i (PowerSeries.coeff j (k5N C a b)) =
   if i=a∧j=b then (1:C) else 0:=by
 simp only[k5N, ←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
 by_cases hj:j=b
 · subst hj
   simp only[↓reduceIte,mul_one,PowerSeries.coeff_X_pow,and_true]
 · simp[hj]
lemma k5O{C:Type*} [Field C]{n q a b:ℕ}
  (hdvd:n∣a+q*b):
  k5N C a b∈k4V C n q:=by
 intro i j hij
 rw[k48] at hij
 split_ifs at hij with h
 · rcases h with ⟨rfl,rfl⟩;exact hdvd
 · exact absurd rfl hij
lemma k5P(C:Type*)[Field C](a b:ℕ):k5N C a b≠0:=by
 intro h0
 have h:=congr_arg (fun f=>PowerSeries.coeff a (PowerSeries.coeff b f)) h0
 rw[k48] at h
 simp at h
noncomputable def k6r{C:Type*} [Field C](w:ℕ×ℕ)
  (f:PowerSeries (PowerSeries C)):ℕ:=
  open Classical in
 if h:∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0 then
  Nat.find (⟨(h.choose.1*w.1+h.choose.2*w.2),
   ⟨h.choose.1,h.choose.2,rfl,h.choose_spec⟩⟩:
    ∃d:ℕ, ∃a b:ℕ,a*w.1+b*w.2=d ∧
     PowerSeries.coeff a (PowerSeries.coeff b f)≠0)
 else 0
lemma k5k{C:Type*} [Field C]
  {f:PowerSeries (PowerSeries C)}(hf:f≠0):
  ∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0:=by
 by_contra hall
 push Not at hall
 apply hf
 ext b a
 exact hall (a,b)
lemma k6s{C:Type*} [Field C](w:ℕ×ℕ)
  {f:PowerSeries (PowerSeries C)}{a b:ℕ}
  (h:PowerSeries.coeff a (PowerSeries.coeff b f)≠0):
  k6r w f≤a*w.1+b*w.2:=by
 classical
 have hex:∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0:=⟨(a,b),h⟩
 simp only[k6r,dite_eq_left hex]
 exact Nat.find_min' _ ⟨a,b,rfl,h⟩
lemma k5l{C:Type*} [Field C](w:ℕ×ℕ)
  {f:PowerSeries (PowerSeries C)}(hf:f≠0):
  ∃a b:ℕ,a*w.1+b*w.2=k6r w f ∧
   PowerSeries.coeff a (PowerSeries.coeff b f)≠0:=by
 classical
 have hex:=k5k hf
 simp only[k6r,dite_eq_left hex]
 exact Nat.find_spec (p:=fun d=> ∃a b:ℕ,a*w.1+b*w.2=d ∧
  PowerSeries.coeff a (PowerSeries.coeff b f)≠0) _
lemma k6t{C:Type*} [Field C](w:ℕ×ℕ)(a b:ℕ):
  k6r w (k5N C a b)=a*w.1+b*w.2:=by
 apply le_antisymm
 · apply k6s
   rw[k48];simp
 · obtain⟨i,j,hij,hne⟩:=k5l w (k5P C a b)
   rw[k48] at hne
   split_ifs at hne with h
   · rcases h with ⟨rfl,rfl⟩;omega
   · exact absurd rfl hne
theorem k6u{C:Type*} [Field C]{w:ℕ×ℕ}(_hw1:1≤w.1)(hw2:1≤w.2)
  {f g:PowerSeries (PowerSeries C)}(hf:f≠0)(hg:g≠0):
  k6r w (f*g)=k6r w f+k6r w g:=by
 classical
 let df:=k6r w f
 let dg:=k6r w g
 have hge:df+dg≤k6r w (f*g):=by
  obtain⟨a,b,hab,hne⟩:=k5l w (mul_ne_zero hf hg)
  rw[PowerSeries.coeff_mul,map_sum] at hne
  have hex1:∃p∈Finset.antidiagonal b,
    PowerSeries.coeff a (PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g)≠0:=by
   by_contra hall;push Not at hall;exact hne (Finset.sum_eq_zero hall)
  obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex1
  rw[Finset.mem_antidiagonal] at hb_mem
  rw[PowerSeries.coeff_mul] at hb_ne
  have hex2:∃p∈Finset.antidiagonal a,
    PowerSeries.coeff p.1 (PowerSeries.coeff b₁ f) *
     PowerSeries.coeff p.2 (PowerSeries.coeff b₂ g)≠0:=by
   by_contra hall;push Not at hall;exact hb_ne (Finset.sum_eq_zero hall)
  obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
  rw[Finset.mem_antidiagonal] at ha_mem
  have h1:df≤a₁*w.1+b₁*w.2:=k6s w (left_ne_zero_of_mul ha_ne)
  have h2:dg≤a₂*w.1+b₂*w.2:=k6s w (right_ne_zero_of_mul ha_ne)
  have hsum:a*w.1+b*w.2=(a₁*w.1+b₁*w.2)+(a₂*w.1+b₂*w.2):=by
   rw[←ha_mem, ←hb_mem];ring
  omega
 have hle:k6r w (f*g)≤df+dg:=by
  have hex_f:∃a₁:ℕ, ∃b₁:ℕ,a₁*w.1+b₁*w.2=df ∧
    PowerSeries.coeff a₁ (PowerSeries.coeff b₁ f)≠0:=by
   obtain⟨a,b,hab,hne⟩:=k5l w hf
   exact⟨a,b,hab,hne⟩
  have hex_g:∃a₂:ℕ, ∃b₂:ℕ,a₂*w.1+b₂*w.2=dg ∧
    PowerSeries.coeff a₂ (PowerSeries.coeff b₂ g)≠0:=by
   obtain⟨a,b,hab,hne⟩:=k5l w hg
   exact⟨a,b,hab,hne⟩
  let a₁:=Nat.find hex_f
  obtain⟨b₁,hab₁,hf₁⟩:=Nat.find_spec hex_f
  change a₁*w.1+b₁*w.2=df at hab₁
  change PowerSeries.coeff a₁ (PowerSeries.coeff b₁ f)≠0 at hf₁
  let a₂:=Nat.find hex_g
  obtain⟨b₂,hab₂,hg₂⟩:=Nat.find_spec hex_g
  change a₂*w.1+b₂*w.2=dg at hab₂
  change PowerSeries.coeff a₂ (PowerSeries.coeff b₂ g)≠0 at hg₂
  have ha₁_min:∀a' b':ℕ,a'*w.1+b'*w.2=df →
    PowerSeries.coeff a' (PowerSeries.coeff b' f)≠0→a₁≤a':=fun a' b' h1 h2=>
   Nat.find_min' hex_f ⟨b',h1,h2⟩
  have ha₂_min:∀a' b':ℕ,a'*w.1+b'*w.2=dg →
    PowerSeries.coeff a' (PowerSeries.coeff b' g)≠0→a₂≤a':=fun a' b' h1 h2=>
   Nat.find_min' hex_g ⟨b',h1,h2⟩
  have hcoeff_ne:PowerSeries.coeff (a₁+a₂) (PowerSeries.coeff (b₁+b₂) (f*g))≠0:=by
   rw[PowerSeries.coeff_mul,map_sum]
   rw[Finset.sum_eq_single (b₁,b₂)]
   · rw[PowerSeries.coeff_mul,Finset.sum_eq_single (a₁,a₂)]
     · exact mul_ne_zero hf₁ hg₂
     · rintro ⟨i₁,i₂⟩ hi_mem hi_ne
       rw[Finset.mem_antidiagonal] at hi_mem
       by_contra hterm
       have hfi:=left_ne_zero_of_mul hterm
       have hgi:=right_ne_zero_of_mul hterm
       have h1:df≤ i₁*w.1+b₁*w.2:=k6s w hfi
       have h2:dg≤ i₂*w.1+b₂*w.2:=k6s w hgi
       have hsum:(i₁*w.1+b₁*w.2)+(i₂*w.1+b₂*w.2)=df+dg:=by
        have hmul:(i₁+i₂)*w.1=(a₁+a₂)*w.1:=congr_arg (· * w.1) hi_mem
        linarith
       have heq1:i₁*w.1+b₁*w.2=df:=by omega
       have heq2:i₂*w.1+b₂*w.2=dg:=by omega
       have hle1:=ha₁_min i₁ b₁ heq1 hfi
       have hle2:=ha₂_min i₂ b₂ heq2 hgi
       exact hi_ne (Prod.ext (by omega) (by omega))
     · intro hnot;exact absurd (Finset.mem_antidiagonal.mpr (rfl:a₁+a₂=a₁+a₂)) hnot
   · rintro ⟨j₁,j₂⟩ hj_mem hj_ne
     rw[Finset.mem_antidiagonal] at hj_mem
     rw[PowerSeries.coeff_mul]
     apply Finset.sum_eq_zero
     rintro ⟨i₁,i₂⟩ hi_mem
     rw[Finset.mem_antidiagonal] at hi_mem
     by_contra hterm
     have hfi:=left_ne_zero_of_mul hterm
     have hgi:=right_ne_zero_of_mul hterm
     have h1:df≤ i₁*w.1+j₁*w.2:=k6s w hfi
     have h2:dg≤ i₂*w.1+j₂*w.2:=k6s w hgi
     have hsum:(i₁*w.1+j₁*w.2)+(i₂*w.1+j₂*w.2)=df+dg:=by
      have h1':(i₁+i₂)*w.1=(a₁+a₂)*w.1:=congr_arg (· * w.1) hi_mem
      have h2':(j₁+j₂)*w.2=(b₁+b₂)*w.2:=congr_arg (· * w.2) hj_mem
      linarith
     have heq1:i₁*w.1+j₁*w.2=df:=by omega
     have heq2:i₂*w.1+j₂*w.2=dg:=by omega
     have hle1:=ha₁_min i₁ j₁ heq1 hfi
     have hle2:=ha₂_min i₂ j₂ heq2 hgi
     have hi1_eq:i₁=a₁:=by omega
     have hj1_eq:j₁=b₁:=by
      have:j₁*w.2=b₁*w.2:=by rw[hi1_eq] at heq1;omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
     exact hj_ne (Prod.ext hj1_eq (by omega))
   · intro hnot;exact absurd (Finset.mem_antidiagonal.mpr (rfl:b₁+b₂=b₁+b₂)) hnot
  have hle':=k6s w hcoeff_ne
  have hsum:(a₁+a₂)*w.1+(b₁+b₂)*w.2=df+dg:=by linarith
  omega
 exact le_antisymm hle hge
noncomputable def k6w(C:Type*)[Field C](m:ℤ×ℤ):
  FractionRing (PowerSeries (PowerSeries C)):=
 (algebraMap (PowerSeries (PowerSeries C)) _ (PowerSeries.C (PowerSeries.X:PowerSeries C)))^m.1 *
  (algebraMap (PowerSeries (PowerSeries C)) _ (PowerSeries.X:PowerSeries (PowerSeries C)))^m.2
lemma k6x(C:Type*)[Field C](m₁ m₂:ℤ×ℤ):
  k6w C (m₁.1+m₂.1,m₁.2+m₂.2)=k6w C m₁*k6w C m₂:=by
 have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
   (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
  refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
  intro h0
  have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0
  simp at this
 have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
   (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=by
  refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
 simp only[k6w,zpow_add₀ hu,zpow_add₀ hv]
 ring
lemma k6C(C:Type*)[Field C](m:ℤ×ℤ):
  k6w C (-m.1, -m.2)=(k6w C m)⁻¹:=by
 simp only[k6w,zpow_neg,mul_inv]
lemma k6B(C:Type*)[Field C](a b:ℕ):
  k6w C (a,b)=algebraMap (PowerSeries (PowerSeries C)) _ (k5N C a b):=by
 simp[k6w,k5N,map_mul,map_pow]
lemma k6D(C:Type*)[Field C](k:ℤ)(m:ℤ×ℤ):
  k6w C (k*m.1,k*m.2)=(k6w C m)^k:=by
 simp only[k6w,mul_zpow, ←zpow_mul,mul_comm k]
noncomputable def k5x(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(j:Fin (F.r+1)):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
 Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) _ '' (k4V C n q:Set _)) ∪
   {k6w C (F.k5e j),k6w C (F.k5g j)})
def k5t{n q:ℕ}(F:k4W n q):Fin (F.r+1)×Fin 3→ℤ×ℤ
 | (j,⟨0,_⟩)=>F.vertex j
 | (j,⟨1,_⟩)=>((F.vertex j).1+(F.k5e j).1,(F.vertex j).2+(F.k5e j).2)
 | (j,⟨2,_⟩)=>((F.vertex j).1+(F.k5g j).1,(F.vertex j).2+(F.k5g j).2)
lemma k5u{n q:ℕ}(F:k4W n q)(idx:Fin (F.r+1)×Fin 3):
  k4W.k4Z n q (k5t F idx):=by
 rcases idx with ⟨j,⟨k,hk⟩⟩
 match k,hk with
 | 0,_=>exact F.vertex_mem j
 | 1,_=>
  obtain⟨t1,h1⟩:=F.vertex_mem j;obtain⟨t2,h2⟩:=F.k5f j
  exact⟨t1+t2,by dsimp[k5t];linear_combination h1+h2⟩
 | 2,_=>
  obtain⟨t1,h1⟩:=F.vertex_mem j;obtain⟨t2,h2⟩:=F.k5h j
  exact⟨t1+t2,by dsimp[k5t];linear_combination h1+h2⟩
lemma k5w{n q:ℕ}(F:k4W n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3)(k:Fin (F.r+2)):
  F.weight k≤F.pair (k5t F idx) k:=by
 rcases idx with ⟨j,⟨t,ht⟩⟩
 match t,ht with
 | 0,_=>exact F.k51 hn j k
 | 1,_=>exact F.k5Z hn j k
 | 2,_=>exact F.k50 hn j k
lemma k5v{n q:ℕ}(F:k4W n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3):
  0≤(k5t F idx).1∧0≤(k5t F idx).2:=by
 have hm:=k5u F idx
 constructor
 · rw[←F.k5W hn hm]
   exact le_trans (F.weight_nonneg _) (k5w F hn idx _)
 · rw[←F.k55 hn hm]
   exact le_trans (F.weight_nonneg _) (k5w F hn idx _)
theorem k45(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(hn:0<n)
  (j:Fin (F.r+1)):
  Algebra.adjoin C
   ((algebraMap (PowerSeries (PowerSeries C)) _ '' (k4V C n q:Set _)) ∪
    Set.range (fun idx:Fin (F.r+1)×Fin 3=>
     k6w C (k5t F idx)*(k6w C (F.vertex j))⁻¹)) =
   k5x C F j:=by
 apply le_antisymm
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | ⟨idx,rfl⟩)
   · exact Algebra.subset_adjoin (Or.inl hx)
   ·
    let m:=k5t F idx
    let diff:ℤ×ℤ:=(m.1-(F.vertex j).1,m.2-(F.vertex j).2)
    have hdiff_mem:k4W.k4Z n q diff:=by
     obtain⟨t1,h1⟩:=k5u F idx
     obtain⟨t2,h2⟩:=F.vertex_mem j
     exact⟨t1-t2,by dsimp[diff];linear_combination h1-h2⟩
    have hpair1:0≤F.pair diff j.castSucc:=by
     have hsum:(diff.1+(F.vertex j).1,diff.2+(F.vertex j).2)=m:=by
      ext<;>dsimp[diff]<;>ring
     have hadd:=F.pair_add hn hdiff_mem (F.vertex_mem j) j.castSucc
     rw[hsum,F.k53 hn] at hadd
     have hge:=k5w F hn idx j.castSucc
     linarith
    have hpair2:0≤F.pair diff j.succ:=by
     have hsum:(diff.1+(F.vertex j).1,diff.2+(F.vertex j).2)=m:=by
      ext<;>dsimp[diff]<;>ring
     have hadd:=F.pair_add hn hdiff_mem (F.vertex_mem j) j.succ
     rw[hsum,F.k54 hn] at hadd
     have hge:=k5w F hn idx j.succ
     linarith
    have hexp:=F.k5n hn hdiff_mem j
    let α:ℕ:=Int.toNat (F.pair diff j.castSucc)
    let β:ℕ:=Int.toNat (F.pair diff j.succ)
    have hα:(α:ℤ)=F.pair diff j.castSucc:=Int.toNat_of_nonneg hpair1
    have hβ:(β:ℤ)=F.pair diff j.succ:=Int.toNat_of_nonneg hpair2
    have hz_eq:k6w C m*(k6w C (F.vertex j))⁻¹ =
      (k6w C (F.k5e j))^α*(k6w C (F.k5g j))^β:=by
     rw[←k6C, ←k6x]
     have heq1:(m.1 + -(F.vertex j).1,m.2 + -(F.vertex j).2)=diff:=by
      ext<;>dsimp[diff]<;>ring
     rw[heq1,hexp, ←hα, ←hβ]
     have hadd:=k6x C ((α:ℤ)*(F.k5e j).1,(α:ℤ)*(F.k5e j).2)
      ((β:ℤ)*(F.k5g j).1,(β:ℤ)*(F.k5g j).2)
     dsimp only at hadd
     rw[hadd,k6D,k6D,zpow_natCast,zpow_natCast]
    dsimp only
    rw[hz_eq]
    exact mul_mem
     (pow_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))) α)
     (pow_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) β)
 · rw[k5x,Algebra.adjoin_le_iff]
   rintro x (hx | hx | hx)
   · exact Algebra.subset_adjoin (Or.inl hx)
   · rw[hx]
     have h1:k6w C (F.k5e j) =
       k6w C (k5t F (j,⟨1,by omega⟩))*(k6w C (F.vertex j))⁻¹:=by
      rw[←k6C, ←k6x]
      congr 1;ext<;>dsimp[k5t]<;>ring
     rw[h1]
     exact Algebra.subset_adjoin (Or.inr ⟨(j,⟨1,by omega⟩),rfl⟩)
   · rw[Set.mem_singleton_iff.mp hx]
     have h1:k6w C (F.k5g j) =
       k6w C (k5t F (j,⟨2,by omega⟩))*(k6w C (F.vertex j))⁻¹:=by
      rw[←k6C, ←k6x]
      congr 1;ext<;>dsimp[k5t]<;>ring
     rw[h1]
     exact Algebra.subset_adjoin (Or.inr ⟨(j,⟨2,by omega⟩),rfl⟩)
theorem k43(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3):
  ∃j:Fin (F.r+1),
   let U_h:=Algebra.adjoin C
    ((algebraMap (PowerSeries (PowerSeries C)) _ '' (k4V C n q:Set _)) ∪
     Set.range (fun idx':Fin (F.r+1)×Fin 3=>
      k6w C (k5t F idx')*(k6w C (k5t F idx))⁻¹))
   U_h=Algebra.adjoin C
    ((k5x C F j:Set _) ∪
     {(k6w C (k5t F idx)*(k6w C (F.vertex j))⁻¹)⁻¹}):=by
 obtain⟨j₁,j₂,l₁,l₂,hl₂_pos,hfst,hsnd⟩:=
  F.k5m hn (k5u F idx) (k5w F hn idx)
 refine⟨j₂, ?_⟩
 let h:=k5t F idx
 let U_h:=Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) _ '' (k4V C n q:Set _)) ∪
   Set.range (fun idx':Fin (F.r+1)×Fin 3=>
    k6w C (k5t F idx')*(k6w C h)⁻¹))
 let U_v:=k5x C F j₂
 let r₁:ℕ:=Int.toNat (((l₁+l₂:ℕ):ℤ)*h.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1)
 let r₂:ℕ:=Int.toNat (((l₁+l₂:ℕ):ℤ)*h.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2)
 have hr₁:(r₁:ℤ)=((l₁+l₂:ℕ):ℤ)*h.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1:=
  Int.toNat_of_nonneg hfst
 have hr₂:(r₂:ℤ)=((l₁+l₂:ℕ):ℤ)*h.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2:=
  Int.toNat_of_nonneg hsnd
 have hr_mem:k5N C r₁ r₂∈k4V C n q:=by
  apply k5O
  obtain⟨th,hth⟩:=k5u F idx
  obtain⟨t1,ht1⟩:=F.vertex_mem j₁
  obtain⟨t2,ht2⟩:=F.vertex_mem j₂
  have hzdvd:(n:ℤ)∣(r₁:ℤ)+(q:ℤ)*(r₂:ℤ):=by
   refine⟨((l₁+l₂:ℕ):ℤ)*th-(l₁:ℤ)*t1-(l₂:ℤ)*t2, ?_⟩
   rw[hr₁,hr₂]
   linear_combination ((l₁+l₂:ℕ):ℤ)*hth-(l₁:ℤ)*ht1-(l₂:ℤ)*ht2
  exact Int.ofNat_dvd.mp (by exact_mod_cast hzdvd)
 have hinv_mem_Uh:k6w C h*(k6w C (F.vertex j₂))⁻¹∈U_h:=by
  have h1:k6w C (F.vertex j₁)*(k6w C h)⁻¹∈U_h:=
   Algebra.subset_adjoin (Or.inr ⟨(j₁,⟨0,by omega⟩),rfl⟩)
  have h2:k6w C (F.vertex j₂)*(k6w C h)⁻¹∈U_h:=
   Algebra.subset_adjoin (Or.inr ⟨(j₂,⟨0,by omega⟩),rfl⟩)
  have h3:k6w C (r₁,r₂)∈U_h:=by
   rw[k6B]
   exact Algebra.subset_adjoin (Or.inl ⟨k5N C r₁ r₂,hr_mem,rfl⟩)
  have hid:k6w C h*(k6w C (F.vertex j₂))⁻¹ =
    (k6w C (F.vertex j₁)*(k6w C h)⁻¹)^l₁ *
    (k6w C (F.vertex j₂)*(k6w C h)⁻¹)^(l₂-1) *
    k6w C (r₁,r₂):=by
   have hexp_eq:(h.1 + -(F.vertex j₂).1,h.2 + -(F.vertex j₂).2) =
     (((l₁:ℤ)*(F.vertex j₁).1 + -((l₁:ℤ)*h.1)) +
      (((l₂-1:ℕ):ℤ)*(F.vertex j₂).1 + -(((l₂-1:ℕ):ℤ)*h.1))+(r₁:ℤ),
      ((l₁:ℤ)*(F.vertex j₁).2 + -((l₁:ℤ)*h.2)) +
      (((l₂-1:ℕ):ℤ)*(F.vertex j₂).2 + -(((l₂-1:ℕ):ℤ)*h.2))+(r₂:ℤ)):=by
    have hl₂':((l₂-1:ℕ):ℤ)=(l₂:ℤ)-1:=by omega
    ext<;>rw[hr₁,hr₂,hl₂',Nat.cast_add]<;>ring
   rw[←k6C, ←k6x,hexp_eq]
   let p1:ℤ×ℤ:=((l₁:ℤ)*(F.vertex j₁).1 + -((l₁:ℤ)*h.1),
    (l₁:ℤ)*(F.vertex j₁).2 + -((l₁:ℤ)*h.2))
   let p2:ℤ×ℤ:=(((l₂-1:ℕ):ℤ)*(F.vertex j₂).1 + -(((l₂-1:ℕ):ℤ)*h.1),
    ((l₂-1:ℕ):ℤ)*(F.vertex j₂).2 + -(((l₂-1:ℕ):ℤ)*h.2))
   have ha1:=k6x C (p1.1+p2.1,p1.2+p2.2) (r₁,r₂)
   have ha2:=k6x C p1 p2
   have ha3:=k6x C ((l₁:ℤ)*(F.vertex j₁).1,(l₁:ℤ)*(F.vertex j₁).2)
    (-((l₁:ℤ)*h.1), -((l₁:ℤ)*h.2))
   have ha4:=k6x C (((l₂-1:ℕ):ℤ)*(F.vertex j₂).1,((l₂-1:ℕ):ℤ)*(F.vertex j₂).2)
    (-(((l₂-1:ℕ):ℤ)*h.1), -(((l₂-1:ℕ):ℤ)*h.2))
   dsimp only[p1,p2] at ha1 ha2 ha3 ha4
   rw[ha1,ha2,ha3,ha4]
   rw[k6C C ((l₁:ℤ)*h.1,(l₁:ℤ)*h.2),
    k6C C (((l₂-1:ℕ):ℤ)*h.1,((l₂-1:ℕ):ℤ)*h.2),
    k6D,k6D,k6D,k6D,
    zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,
    mul_pow,mul_pow,inv_pow,inv_pow]
  rw[hid]
  exact mul_mem (mul_mem (pow_mem h1 l₁) (pow_mem h2 (l₂-1))) h3
 have hUj2_le:U_v≤U_h:=by
  dsimp only[U_v]
  rw[←k45 C F hn j₂,Algebra.adjoin_le_iff]
  rintro x (hx | ⟨idx',rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hmul:k6w C (k5t F idx')*(k6w C (F.vertex j₂))⁻¹ =
      (k6w C (k5t F idx')*(k6w C h)⁻¹) *
       (k6w C h*(k6w C (F.vertex j₂))⁻¹):=by
     have hz0:k6w C h≠0:=by
      have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
        (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
       refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
       intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
      have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
        (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
       (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
      exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
     field_simp [hz0]
    dsimp only
    rw[hmul]
    exact mul_mem (Algebra.subset_adjoin (Or.inr ⟨idx',rfl⟩)) hinv_mem_Uh
 apply le_antisymm
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | ⟨idx',rfl⟩)
   · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
   · have hmul:k6w C (k5t F idx')*(k6w C h)⁻¹ =
       (k6w C (k5t F idx')*(k6w C (F.vertex j₂))⁻¹) *
        (k6w C h*(k6w C (F.vertex j₂))⁻¹)⁻¹:=by
      have hz0:k6w C (F.vertex j₂)≠0:=by
       have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
         (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
        refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
        intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
       have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
         (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
       exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
      field_simp [hz0]
     dsimp only
     rw[hmul]
     have h1:k6w C (k5t F idx')*(k6w C (F.vertex j₂))⁻¹∈U_v:=by
      dsimp only[U_v]
      rw[←k45 C F hn j₂]
      exact Algebra.subset_adjoin (Or.inr ⟨idx',rfl⟩)
     exact mul_mem (Algebra.subset_adjoin (Or.inl h1)) (Algebra.subset_adjoin (Or.inr rfl))
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | hx)
   · exact hUj2_le hx
   · rw[Set.mem_singleton_iff.mp hx]
     have hinv_eq:(k6w C h*(k6w C (F.vertex j₂))⁻¹)⁻¹ =
       k6w C (F.vertex j₂)*(k6w C h)⁻¹:=by
      rw[mul_inv,inv_inv,mul_comm]
     rw[hinv_eq]
     exact Algebra.subset_adjoin (Or.inr ⟨(j₂,⟨0,by omega⟩),rfl⟩)
noncomputable def k56(R:Type*)[CommRing R](n:ℕ)(hn:0<n):
  PowerSeries R →+* PowerSeries R where
 toFun f:=PowerSeries.mk fun k=>if n∣k then PowerSeries.coeff (k/n) f else 0
 map_zero':=by ext k;simp
 map_one':=by
  ext k
  simp only[PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases hk0:k=0
  · subst hk0;simp
  · simp only[hk0, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      obtain⟨m,rfl⟩:=h1
      rw[Nat.mul_div_cancel_left _ hn] at h2
      subst h2;exact hk0 (mul_zero n)
    · rfl
    · rfl
 map_add' f g:=by
  ext k
  simp only[map_add,PowerSeries.coeff_mk]
  split_ifs<;>simp
 map_mul' f g:=by
  ext k
  simp only[PowerSeries.coeff_mk,PowerSeries.coeff_mul]
  by_cases hdiv:n∣k
  · obtain⟨m,rfl⟩:=hdiv
    simp only[dvd_mul_right, ↓reduceIte,Nat.mul_div_cancel_left _ hn]
    rw[←Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (n*m))
     (fun p:ℕ×ℕ=>n∣p.1∧n∣p.2)]
    have hzero: ∑p∈(Finset.antidiagonal (n*m)).filter
      (fun p:ℕ×ℕ=> ¬ (n∣p.1∧n∣p.2)),
      (if n∣p.1 then PowerSeries.coeff (p.1/n) f else 0) *
      (if n∣p.2 then PowerSeries.coeff (p.2/n) g else 0)=0:=by
     refine Finset.sum_eq_zero fun p hp=> ?_
     have hnot:=(Finset.mem_filter.mp hp).2
     by_cases h1:n∣p.1
     · have h2:¬ (n∣p.2):=fun h2=>hnot ⟨h1,h2⟩
       simp[h1,h2]
     · simp[h1]
    rw[hzero,add_zero]
    refine Finset.sum_nbij (fun p:ℕ×ℕ=>(n*p.1,n*p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw[Finset.mem_antidiagonal] at hp
      rw[Finset.mem_filter,Finset.mem_antidiagonal]
      exact⟨by rw[←mul_add,hp],dvd_mul_right n p.1,dvd_mul_right n p.2⟩
    · intro p₁ _ p₂ _ heq
      simp only[Prod.mk.injEq] at heq
      ext
      · exact Nat.eq_of_mul_eq_mul_left hn heq.1
      · exact Nat.eq_of_mul_eq_mul_left hn heq.2
    · intro p hp
      have hp':p∈(Finset.antidiagonal (n*m)).filter
        (fun p:ℕ×ℕ=>n∣p.1∧n∣p.2):=Finset.mem_coe.mp hp
      rw[Finset.mem_filter,Finset.mem_antidiagonal] at hp'
      obtain⟨hsum,⟨a,ha⟩,⟨b,hb⟩⟩:=hp'
      refine⟨(a,b), ?_,by ext<;>simp[ha,hb]⟩
      rw[Finset.mem_coe,Finset.mem_antidiagonal]
      apply Nat.eq_of_mul_eq_mul_left hn
      rw[mul_add, ←ha, ←hb,hsum]
    · intro p _
      simp[dvd_mul_right,Nat.mul_div_cancel_left _ hn]
  · simp only[hdiv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p hp=> ?_
    rw[Finset.mem_antidiagonal] at hp
    by_cases h1:n∣p.1
    · have h2:¬ (n∣p.2):=fun h2=>hdiv (hp ▸ dvd_add h1 h2)
      simp[h1,h2]
    · simp[h1]
lemma k5a(R:Type*)[CommRing R](n:ℕ)(hn:0<n)(f:PowerSeries R)(k:ℕ):
  PowerSeries.coeff k (k56 R n hn f)=if n∣k then PowerSeries.coeff (k/n) f else 0:=by
 simp[k56]
noncomputable def k57(C:Type*)[Field C](n:ℕ)(hn:0<n):
  PowerSeries (PowerSeries C) →+* PowerSeries (PowerSeries C):=
 (k56 (PowerSeries C) n hn).comp (PowerSeries.map (k56 C n hn))
lemma k5b(C:Type*)[Field C](n:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C))(a b:ℕ):
  PowerSeries.coeff a (PowerSeries.coeff b (k57 C n hn f)) =
   if n∣b then (if n∣a then PowerSeries.coeff (a/n) (PowerSeries.coeff (b/n) f) else 0)
   else 0:=by
 simp only[k57,RingHom.comp_apply,k5a]
 split_ifs with hb ha
 · simp[PowerSeries.coeff_map,k5a,ha]
 · simp[PowerSeries.coeff_map,k5a,ha]
 · simp
lemma k58(C:Type*)[Field C](n:ℕ)(hn:0<n):
  Function.Injective (k57 C n hn):=by
 intro f g hfg
 ext b a
 have h:=congr_arg (fun s=>PowerSeries.coeff (n*a) (PowerSeries.coeff (n*b) s)) hfg
 simp only[k5b,dvd_mul_right, ↓reduceIte,Nat.mul_div_cancel_left _ hn] at h
 exact h
lemma k59(C:Type*)[Field C](n q:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C)):
  k57 C n hn f∈k4V C n q:=by
 intro a b hne
 rw[k5b] at hne
 by_cases hb:n∣b
 · simp only[hb, ↓reduceIte] at hne
   by_cases ha:n∣a
   · exact dvd_add ha (dvd_mul_of_dvd_right hb q)
   · simp only[ha, ↓reduceIte] at hne;exact absurd rfl hne
 · simp only[hb, ↓reduceIte] at hne;exact absurd rfl hne
lemma k6a(C:Type*)[Field C](n:ℕ)(hn:0<n):
  k57 C n hn (PowerSeries.C (PowerSeries.X:PowerSeries C))=k5N C n 0:=by
 ext b a
 rw[k5b,k48]
 by_cases hb:b=0
 · subst hb
   simp only[dvd_zero, ↓reduceIte,Nat.zero_div,PowerSeries.coeff_C,and_true]
   by_cases ha:a=n
   · subst ha;simp[Nat.div_self hn]
   · by_cases hda:n∣a
     · simp only[hda,ha, ↓reduceIte]
       rw[PowerSeries.coeff_X]
       have hne1:a/n≠1:=by
        intro h1
        obtain⟨k,rfl⟩:=hda
        rw[Nat.mul_div_cancel_left _ hn] at h1
        subst h1;exact ha (mul_one n)
       simp[hne1]
     · simp[hda,ha]
 · simp only[hb,and_false, ↓reduceIte]
   split_ifs with hdb hda
   · have hne0:b/n≠0:=by
      obtain⟨k,rfl⟩:=hdb
      rw[Nat.mul_div_cancel_left _ hn]
      intro hk;subst hk;exact hb (mul_zero n)
     simp[PowerSeries.coeff_C,hne0]
   · rfl
   · rfl
lemma k6b(C:Type*)[Field C](n:ℕ)(hn:0<n):
  k57 C n hn (PowerSeries.X:PowerSeries (PowerSeries C))=k5N C 0 n:=by
 ext b a
 rw[k5b,k48]
 by_cases hb:b=n
 · rw[hb]
   simp only[dvd_refl, ↓reduceIte,Nat.div_self hn,PowerSeries.coeff_X,and_true]
   by_cases ha:a=0
   · subst ha;simp
   · by_cases hda:n∣a
     · simp only[hda,ha, ↓reduceIte,PowerSeries.coeff_one]
       have hne0:a/n≠0:=by
        obtain⟨k,rfl⟩:=hda
        rw[Nat.mul_div_cancel_left _ hn]
        intro hk;subst hk;exact ha (mul_zero n)
       simp[hne0]
     · simp[hda,ha]
 · simp only[hb,and_false, ↓reduceIte]
   split_ifs with hdb hda
   · have hne1:b/n≠1:=by
      obtain⟨k,rfl⟩:=hdb
      rw[Nat.mul_div_cancel_left _ hn]
      intro hk;subst hk;exact hb (mul_one n)
     simp[PowerSeries.coeff_X,hne1]
   · rfl
   · rfl
noncomputable def k6k(C:Type*)[Field C](n:ℕ)
  (f:PowerSeries (PowerSeries C))(i j:ℕ):PowerSeries (PowerSeries C):=
 PowerSeries.mk fun b=>PowerSeries.mk fun a=>
  PowerSeries.coeff (i+n*a) (PowerSeries.coeff (j+n*b) f)
lemma k5c(C:Type*)[Field C](n:ℕ)(f:PowerSeries (PowerSeries C))
  (i j a b:ℕ):
  PowerSeries.coeff a (PowerSeries.coeff b (k6k C n f i j)) =
   PowerSeries.coeff (i+n*a) (PowerSeries.coeff (j+n*b) f):=by
 simp[k6k]
lemma k49(C:Type*)[Field C](i j a b:ℕ)(g:PowerSeries (PowerSeries C)):
  PowerSeries.coeff a (PowerSeries.coeff b (k5N C i j*g)) =
   if i≤a∧j≤b then PowerSeries.coeff (a-i) (PowerSeries.coeff (b-j) g) else 0:=by
 rw[k5N,mul_assoc, ←map_pow,PowerSeries.coeff_C_mul]
 rw[PowerSeries.coeff_X_pow_mul']
 by_cases hi:i≤a
 · simp only[hi, ↓reduceIte,PowerSeries.coeff_X_pow_mul']
   by_cases hj:j≤b
   · simp[hj]
   · simp[hj]
 · simp[hi]
lemma k5j(C:Type*)[Field C](n:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C)):
  f= ∑i∈Finset.range n, ∑j∈Finset.range n,
   k5N C i j*k57 C n hn (k6k C n f i j):=by
 ext b a
 rw[map_sum,map_sum]
 simp only[map_sum,k49,k5b]
 have ha_lt:a%n<n:=Nat.mod_lt a hn
 have hb_lt:b%n<n:=Nat.mod_lt b hn
 rw[Finset.sum_eq_single (a%n)]
 · rw[Finset.sum_eq_single (b%n)]
   · have hle_a:a%n≤a:=Nat.mod_le a n
     have hle_b:b%n≤b:=Nat.mod_le b n
     have hd_a:n∣a-a%n:=by
      refine⟨a/n, ?_⟩
      have:=Nat.div_add_mod a n;omega
     have hd_b:n∣b-b%n:=by
      refine⟨b/n, ?_⟩
      have:=Nat.div_add_mod b n;omega
     have hqa:(a-a%n)/n=a/n:=by
      have:=Nat.div_add_mod a n
      have:a-a%n=n*(a/n):=by omega
      rw[this,Nat.mul_div_cancel_left _ hn]
     have hqb:(b-b%n)/n=b/n:=by
      have:=Nat.div_add_mod b n
      have:b-b%n=n*(b/n):=by omega
      rw[this,Nat.mul_div_cancel_left _ hn]
     simp only[hle_a,hle_b,and_self,hd_b,hd_a, ↓reduceIte,k5c,hqa,hqb]
     have h1:a%n+n*(a/n)=a:=by have:=Nat.div_add_mod a n;omega
     have h2:b%n+n*(b/n)=b:=by have:=Nat.div_add_mod b n;omega
     rw[h1,h2]
   · intro j hj hne
     have hj_lt:j<n:=Finset.mem_range.mp hj
     split_ifs with hle hd_b hd_a
     · exfalso
       obtain⟨k,hk⟩:=hd_b
       have hbmod:b%n=j:=by
        have hb_eq:b=j+n*k:=by omega
        rw[hb_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj_lt]
       exact hne hbmod.symm
     · rfl
     · rfl
     · rfl
   · intro hmem;exact absurd (Finset.mem_range.mpr hb_lt) hmem
 · intro i hi hne
   have hi_lt:i<n:=Finset.mem_range.mp hi
   refine Finset.sum_eq_zero fun j _=> ?_
   split_ifs with hle hd_b hd_a
   · exfalso
     obtain⟨k,hk⟩:=hd_a
     have hamod:a%n=i:=by
      have ha_eq:a=i+n*k:=by omega
      rw[ha_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi_lt]
     exact hne hamod.symm
   · rfl
   · rfl
   · rfl
 · intro hmem;exact absurd (Finset.mem_range.mpr ha_lt) hmem
lemma k6l(C:Type*)[Field C](n q:ℕ)
  {f:PowerSeries (PowerSeries C)}(hf:f∈k4V C n q)
  {i j:ℕ}(hnd:¬ (n∣i+q*j)):
  k6k C n f i j=0:=by
 ext b a
 rw[k5c,map_zero,map_zero]
 by_contra hne
 have hdvd:=hf (i+n*a) (j+n*b) hne
 have heq:(i+n*a)+q*(j+n*b)=(i+q*j)+n*(a+q*b):=by ring
 rw[heq] at hdvd
 exact hnd ((Nat.dvd_add_left (dvd_mul_right n (a+q*b))).mp hdvd)
lemma k4V.isUnit_iff(C:Type*)[Field C](n q:ℕ)
  (x:k4V C n q):
  IsUnit x↔PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1)≠0:=by
 constructor
 · rintro ⟨u,rfl⟩ h0
   have h1:PowerSeries.coeff 0 (PowerSeries.coeff 0 (u.1.1*u.2.1))=1:=by
    have hm:u.1.1*u.2.1=1:=congr_arg Subtype.val u.val_inv
    rw[hm];simp
   rw[PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul,map_mul] at h1
   rw[PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_zero_eq_constantCoeff] at h0
   rw[h0,zero_mul] at h1
   exact zero_ne_one h1
 · intro hne
   have hconst_unit:IsUnit (PowerSeries.constantCoeff x.1):=by
    rw[PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr (by simpa[PowerSeries.coeff_zero_eq_constantCoeff] using hne)
   have hunit_ps:IsUnit x.1:=PowerSeries.isUnit_iff_constantCoeff.mpr hconst_unit
   obtain⟨u,hu⟩:=hunit_ps
   have hinv_mem:(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1∈k4V C n q:=by
    let g:PowerSeries (PowerSeries C):=(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1
    have hmul:x.1*g=1:=by rw[←hu];exact u.mul_inv
    suffices h:∀b a:ℕ, ¬ (n∣a+q*b) →
      PowerSeries.coeff a (PowerSeries.coeff b g)=0 by
     intro a b hne_g
     by_contra hnd
     exact hne_g (h b a hnd)
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ihb=>
     intro a
     induction a using Nat.strong_induction_on with
     | ind a iha=>
      intro hnd
      have h00:PowerSeries.coeff a (PowerSeries.coeff b (x.1*g))=0:=by
       rw[hmul]
       by_cases hb0:b=0
       · subst hb0
         have ha0:a≠0:=fun ha=>hnd (by simp[ha])
         simp[PowerSeries.coeff_one,ha0]
       · simp[PowerSeries.coeff_one,hb0]
      rw[PowerSeries.coeff_mul,map_sum] at h00
      have hsplit: ∑p∈Finset.antidiagonal b,
        PowerSeries.coeff a (PowerSeries.coeff p.1 x.1*PowerSeries.coeff p.2 g) =
        PowerSeries.coeff a (PowerSeries.coeff 0 x.1*PowerSeries.coeff b g):=by
       refine Finset.sum_eq_single (0,b) ?_ ?_
       · intro p hp hpne
         rw[Finset.mem_antidiagonal] at hp
         have hp2_lt:p.2<b:=by
          by_contra hge
          have hp2_eq:p.2=b:=by omega
          have hp1_eq:p.1=0:=by omega
          exact hpne (Prod.ext hp1_eq hp2_eq)
         rw[PowerSeries.coeff_mul]
         refine Finset.sum_eq_zero fun r hr=> ?_
         rw[Finset.mem_antidiagonal] at hr
         by_cases hx0:PowerSeries.coeff r.1 (PowerSeries.coeff p.1 x.1)=0
         · rw[hx0,zero_mul]
         · have hx_dvd:n∣r.1+q*p.1:=x.2 r.1 p.1 hx0
           have hnd2:¬ (n∣r.2+q*p.2):=by
            intro hd2
            have hsum:a+q*b=(r.1+q*p.1)+(r.2+q*p.2):=by
             rw[←hr, ←hp];ring
            exact hnd (hsum ▸ dvd_add hx_dvd hd2)
           rw[ihb p.2 hp2_lt r.2 hnd2,mul_zero]
       · intro hnot
         exact absurd (Finset.mem_antidiagonal.mpr (zero_add b)) hnot
      rw[hsplit,PowerSeries.coeff_mul] at h00
      have hsplit2: ∑r∈Finset.antidiagonal a,
        PowerSeries.coeff r.1 (PowerSeries.coeff 0 x.1) *
         PowerSeries.coeff r.2 (PowerSeries.coeff b g) =
        PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1) *
         PowerSeries.coeff a (PowerSeries.coeff b g):=by
       refine Finset.sum_eq_single (0,a) ?_ ?_
       · intro r hr hrne
         rw[Finset.mem_antidiagonal] at hr
         have hr2_lt:r.2<a:=by
          by_contra hge
          have hr2_eq:r.2=a:=by omega
          have hr1_eq:r.1=0:=by omega
          exact hrne (Prod.ext hr1_eq hr2_eq)
         by_cases hx0:PowerSeries.coeff r.1 (PowerSeries.coeff 0 x.1)=0
         · rw[hx0,zero_mul]
         · have hx_dvd:n∣r.1+q*0:=x.2 r.1 0 hx0
           have hnd2:¬ (n∣r.2+q*b):=by
            intro hd2
            have hsum:a+q*b=(r.1+q*0)+(r.2+q*b):=by
             rw[←hr];ring
            exact hnd (hsum ▸ dvd_add hx_dvd hd2)
           rw[iha r.2 hr2_lt hnd2,mul_zero]
       · intro hnot
         exact absurd (Finset.mem_antidiagonal.mpr (zero_add a)) hnot
      rw[hsplit2] at h00
      exact(mul_eq_zero.mp h00).resolve_left hne
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1,hinv_mem⟩, ?_⟩
   apply Subtype.ext
   change x.1*(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1=1
   rw[←hu];exact u.mul_inv
instance k4V.instIsLocalRing (C:Type*) [Field C] (n q:ℕ):
  IsLocalRing (k4V C n q):=by
 apply IsLocalRing.of_nonunits_add
 intro a b ha hb
 rw[mem_nonunits_iff,k4V.isUnit_iff,not_not] at ha hb ⊢
 change PowerSeries.coeff 0 (PowerSeries.coeff 0 (a.1+b.1))=0
 rw[map_add,map_add,ha,hb,add_zero]
lemma k4V.mem_maximalIdeal_iff(C:Type*)[Field C](n q:ℕ)
  (x:k4V C n q):
  x∈IsLocalRing.maximalIdeal (k4V C n q)↔
   PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1)=0:=by
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,k4V.isUnit_iff,not_not]
lemma k4V.isNoetherianRing(C:Type*)[Field C](n q:ℕ)(hn:0<n):
  IsNoetherianRing (k4V C n q):=by
 let φ:PowerSeries (PowerSeries C) →+* k4V C n q:=
  (k57 C n hn).codRestrict (k4V C n q).toSubring
   (fun f=>k59 C n q hn f)
 let:Algebra (PowerSeries (PowerSeries C)) (k4V C n q):=φ.toAlgebra
 have hfin:Module.Finite (PowerSeries (PowerSeries C)) (k4V C n q):=by
  classical
  rw[Module.finite_def]
  let T:=(Finset.range n ×ˢ Finset.range n).filter (fun p:ℕ×ℕ=>n∣p.1+q*p.2)
  have hTdvd:∀p:{ y // y∈T },n∣p.1.1+q*p.1.2:=
   fun p=>(Finset.mem_filter.mp p.2).2
  let gens:Finset (k4V C n q):=
   T.attach.image fun p=>⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩
  refine⟨gens, ?_⟩
  rw[eq_top_iff]
  intro x _
  have hdecomp:x= ∑p∈T.attach,
    (k6k C n x.1 p.1.1 p.1.2) •
     (⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
      k4V C n q):=by
   apply Subtype.ext
   have heq:=k5j C n hn x.1
   have hprod: ∑i∈Finset.range n, ∑j∈Finset.range n,
      k5N C i j*k57 C n hn (k6k C n x.1 i j) =
     ∑p∈Finset.range n ×ˢ Finset.range n,
      k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2):=
    (Finset.sum_product (Finset.range n) (Finset.range n)
     (fun p:ℕ×ℕ=>k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2))).symm
   rw[hprod] at heq
   change x.1=(k4V C n q).val (∑p∈T.attach,
    (k6k C n x.1 p.1.1 p.1.2) •
     (⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
      k4V C n q))
   rw[map_sum]
   conv_lhs=>rw[heq]
   have hcoe:∀p:{ y // y∈T },
     ((k4V C n q).val ((k6k C n x.1 p.1.1 p.1.2) •
      (⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
       k4V C n q))) =
     k5N C p.1.1 p.1.2*k57 C n hn (k6k C n x.1 p.1.1 p.1.2):=by
    intro p
    change (φ (k6k C n x.1 p.1.1 p.1.2)).1*k5N C p.1.1 p.1.2=_
    rw[mul_comm];rfl
   simp_rw [hcoe]
   rw[Finset.sum_attach (s:=T) (f:=fun p:ℕ×ℕ=>
    k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2))]
   rw[←Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
    (fun p:ℕ×ℕ=>n∣p.1+q*p.2)]
   have hrest: ∑p∈(Finset.range n ×ˢ Finset.range n).filter
     (fun p:ℕ×ℕ=> ¬ (n∣p.1+q*p.2)),
     k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2)=0:=by
    refine Finset.sum_eq_zero fun p hp=> ?_
    rw[k6l C n q x.2 (Finset.mem_filter.mp hp).2,map_zero,mul_zero]
   rw[hrest,add_zero]
  rw[hdecomp]
  refine Submodule.sum_mem _ fun p _=>Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩)
 have hnoeth_mod:IsNoetherian (PowerSeries (PowerSeries C)) (k4V C n q):=
  isNoetherian_of_isNoetherianRing_of_finite (PowerSeries (PowerSeries C)) (k4V C n q)
 rw[isNoetherianRing_iff_ideal_fg]
 intro I
 let M:Submodule (PowerSeries (PowerSeries C)) (k4V C n q):=
  I.restrictScalars (PowerSeries (PowerSeries C))
 obtain⟨s,hs⟩:=hnoeth_mod.noetherian M
 refine⟨s,le_antisymm ?_ ?_⟩
 · rw[Ideal.span_le]
   intro y hy
   have:y∈M:=by rw[←hs];exact Submodule.subset_span hy
   exact this
 · intro y hy
   have hyM:y∈Submodule.span (PowerSeries (PowerSeries C)) (s:Set _):=by
    rw[hs];exact hy
   exact Submodule.span_induction
    (fun z hz=>Ideal.subset_span hz)
    (zero_mem _)
    (fun _ _ _ _ ha hb=>add_mem ha hb)
    (fun r _ _ ha=>Ideal.mul_mem_left _ (φ r) ha)
    hyM
lemma k4V.k5M(C:Type*)[Field C](n q:ℕ)(hn:0<n):
  IsLocalRing.maximalIdeal (k4V C n q) ≤
   Ideal.span { z:k4V C n q |
    ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=k5N C a b }:=by
 intro x hx
 rw[k4V.mem_maximalIdeal_iff] at hx
 let I:Ideal (k4V C n q):=
  Ideal.span { z:k4V C n q |
   ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=k5N C a b }
 let T:=(Finset.range n ×ˢ Finset.range n).filter (fun p:ℕ×ℕ=>n∣p.1+q*p.2)
 have hTdvd:∀p:{ y // y∈T },n∣p.1.1+q*p.1.2:=
  fun p=>(Finset.mem_filter.mp p.2).2
 have hdecomp:x= ∑p∈T.attach,
   (⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
    k4V C n q) *
   ⟨k57 C n hn (k6k C n x.1 p.1.1 p.1.2),
    k59 C n q hn _⟩:=by
  apply Subtype.ext
  have heq:=k5j C n hn x.1
  have hprod: ∑i∈Finset.range n, ∑j∈Finset.range n,
     k5N C i j*k57 C n hn (k6k C n x.1 i j) =
    ∑p∈Finset.range n ×ˢ Finset.range n,
     k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2):=
   (Finset.sum_product (Finset.range n) (Finset.range n)
    (fun p:ℕ×ℕ=>k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2))).symm
  rw[hprod] at heq
  change x.1=(k4V C n q).val (∑p∈T.attach,
   (⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
    k4V C n q) *
   ⟨k57 C n hn (k6k C n x.1 p.1.1 p.1.2),
    k59 C n q hn _⟩)
  rw[map_sum]
  conv_lhs=>rw[heq]
  change _= ∑p∈T.attach,k5N C p.1.1 p.1.2*k57 C n hn (k6k C n x.1 p.1.1 p.1.2)
  rw[Finset.sum_attach (s:=T) (f:=fun p:ℕ×ℕ=>
   k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2))]
  rw[←Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
   (fun p:ℕ×ℕ=>n∣p.1+q*p.2)]
  have hrest: ∑p∈(Finset.range n ×ˢ Finset.range n).filter
    (fun p:ℕ×ℕ=> ¬ (n∣p.1+q*p.2)),
    k5N C p.1 p.2*k57 C n hn (k6k C n x.1 p.1 p.2)=0:=by
   refine Finset.sum_eq_zero fun p hp=> ?_
   rw[k6l C n q x.2 (Finset.mem_filter.mp hp).2,map_zero,mul_zero]
  rw[hrest,add_zero]
 rw[hdecomp]
 refine Ideal.sum_mem I fun p _=> ?_
 by_cases hp0:p.1.1=0∧p.1.2=0
 · let g:=k6k C n x.1 p.1.1 p.1.2
   have hg00:PowerSeries.coeff 0 (PowerSeries.coeff 0 g)=0:=by
    simp only[g,k5c,hp0.1,hp0.2,mul_zero,add_zero];exact hx
   let g₁:PowerSeries (PowerSeries C):=
    PowerSeries.C (PowerSeries.mk fun a=>PowerSeries.coeff (a+1) (PowerSeries.coeff 0 g))
   let g₂:PowerSeries (PowerSeries C):=
    PowerSeries.mk fun b=>PowerSeries.coeff (b+1) g
   have hg_eq:g=PowerSeries.C (PowerSeries.X:PowerSeries C)*g₁ +
     (PowerSeries.X:PowerSeries (PowerSeries C))*g₂:=by
    ext b a
    cases b with
    | zero=>
     simp only[map_add,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero,PowerSeries.constantCoeff_C,g₁]
     rw[←PowerSeries.coeff_zero_eq_constantCoeff]
     cases a with
     | zero=>
      rw[PowerSeries.coeff_zero_eq_constantCoeff,map_mul,PowerSeries.constantCoeff_X,
       zero_mul, ←PowerSeries.coeff_zero_eq_constantCoeff,hg00]
     | succ a=>
      rw[PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    | succ b=>
     simp only[map_add,PowerSeries.coeff_succ_X_mul,g₁,g₂, ←map_mul,
      PowerSeries.coeff_C,Nat.succ_ne_zero, ↓reduceIte,zero_add,PowerSeries.coeff_mk]
   have hpow_eq:(⟨k5N C p.1.1 p.1.2,k5O (hTdvd p)⟩:
      k4V C n q) *
     ⟨k57 C n hn (k6k C n x.1 p.1.1 p.1.2),
      k59 C n q hn _⟩ =
     ⟨k5N C n 0,k5O (by simp)⟩ *
      ⟨k57 C n hn g₁,k59 C n q hn g₁⟩ +
     ⟨k5N C 0 n,k5O (by simp)⟩ *
      ⟨k57 C n hn g₂,k59 C n q hn g₂⟩:=by
    apply Subtype.ext
    change k5N C p.1.1 p.1.2*k57 C n hn g =
     k5N C n 0*k57 C n hn g₁+k5N C 0 n*k57 C n hn g₂
    have hm00:k5N C p.1.1 p.1.2=1:=by simp[k5N,hp0.1,hp0.2]
    rw[hm00,one_mul,hg_eq,map_add,map_mul,map_mul,k6a C n hn,k6b C n hn]
   rw[hpow_eq]
   refine Ideal.add_mem I ?_ ?_
   · exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨n,0,by omega,by simp,rfl⟩)
   · exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨0,n,by omega,by simp,rfl⟩)
 · have hpos:0<p.1.1+p.1.2:=by omega
   exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨p.1.1,p.1.2,hpos,hTdvd p,rfl⟩)
noncomputable def k5C(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(hn:0<n):
  Ideal (k4V C n q):=
 Ideal.span (Set.range fun idx:Fin (F.r+1)×Fin 3=>
  (⟨k5N C (k5t F idx).1.toNat (k5t F idx).2.toNat,by
   apply k5O
   obtain⟨h1,h2⟩:=k5v F hn idx
   obtain⟨t,ht⟩:=k5u F idx
   have hz:(n:ℤ)∣((k5t F idx).1.toNat:ℤ) +
     (q:ℤ)*((k5t F idx).2.toNat:ℤ):=by
    rw[Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2];exact⟨t,ht⟩
   exact Int.ofNat_dvd.mp (by exact_mod_cast hz)⟩:k4V C n q))
theorem k6c(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(hn:0<n):
  (IsLocalRing.maximalIdeal (k4V C n q))^(2*n^2*F.r) ≤
   k5C C F hn:=by
 have hv0:F.vertex ⟨0,by omega⟩=(((n^2*F.r:ℕ):ℤ),0):=by
  simp only[k4W.vertex,k4W.k5e,k4W.k5g,k4W.weight]
  have k5E:=F.k5E
  have h01:(F.ray ⟨0,by omega⟩).1=0:=by rw[k5E]
  have h02:(F.ray ⟨0,by omega⟩).2=n:=by rw[k5E]
  have hsub1:F.r+1-1=F.r:=by omega
  ext
  · simp only[Fin.castSucc_mk,Fin.succ_mk,zero_add,h02,hsub1]
    push_cast;ring
  · simp only[Fin.castSucc_mk,Fin.succ_mk,zero_add,h01,hsub1]
    push_cast;ring
 have hvr:F.vertex ⟨F.r,by omega⟩=(0,((n^2*F.r:ℕ):ℤ)):=by
  simp only[k4W.vertex,k4W.k5e,k4W.k5g,k4W.weight]
  have hrayr:=F.k5G
  have hr1:(F.ray ⟨F.r+1,by omega⟩).1=n:=by rw[hrayr]
  have hr2:(F.ray ⟨F.r+1,by omega⟩).2=0:=by rw[hrayr]
  have hsub1:F.r+1-F.r=1:=by omega
  have hsub0:F.r+1-(F.r+1)=0:=by omega
  ext
  · simp only[Fin.castSucc_mk,Fin.succ_mk,hr2,hsub1,hsub0]
    push_cast;ring
  · simp only[Fin.castSucc_mk,Fin.succ_mk,hr1,hsub1,hsub0]
    push_cast;ring
 let M:ℕ:=n^2*F.r
 have huM_mem:(⟨k5N C M 0,k5O
   ⟨n*F.r,by dsimp[M];ring⟩⟩:k4V C n q)∈k5C C F hn:=by
  apply Ideal.subset_span
  refine⟨(⟨0,by omega⟩,⟨0,by omega⟩), ?_⟩
  apply Subtype.ext
  change k5N C (F.vertex ⟨0,by omega⟩).1.toNat (F.vertex ⟨0,by omega⟩).2.toNat=k5N C M 0
  rw[hv0];simp only[Int.toNat_natCast,Int.toNat_zero];rfl
 have hvM_mem:(⟨k5N C 0 M,k5O
   ⟨q*n*F.r,by dsimp[M];ring⟩⟩:k4V C n q)∈k5C C F hn:=by
  apply Ideal.subset_span
  refine⟨(⟨F.r,by omega⟩,⟨0,by omega⟩), ?_⟩
  apply Subtype.ext
  change k5N C (F.vertex ⟨F.r,by omega⟩).1.toNat (F.vertex ⟨F.r,by omega⟩).2.toNat=k5N C 0 M
  rw[hvr];simp only[Int.toNat_natCast,Int.toNat_zero];rfl
 have hdeg:∀k:ℕ, ∀f∈(IsLocalRing.maximalIdeal (k4V C n q))^k,
   ∀a b:ℕ,PowerSeries.coeff a (PowerSeries.coeff b f.1)≠0→k≤a+b:=by
  intro k
  induction k with
  | zero=>intro _ _ _ _ _;omega
  | succ k ih=>
   rw[pow_succ]
   intro f hf
   refine Submodule.mul_induction_on hf ?_ ?_
   · intro x hx y hy a b hne
     rw[k4V.mem_maximalIdeal_iff] at hy
     change PowerSeries.coeff a (PowerSeries.coeff b (x.1*y.1))≠0 at hne
     rw[PowerSeries.coeff_mul,map_sum] at hne
     have hex:∃p∈Finset.antidiagonal b,
       PowerSeries.coeff a (PowerSeries.coeff p.1 x.1*PowerSeries.coeff p.2 y.1)≠0:=by
      by_contra hall;push Not at hall;exact hne (Finset.sum_eq_zero hall)
     obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex
     rw[Finset.mem_antidiagonal] at hb_mem
     rw[PowerSeries.coeff_mul] at hb_ne
     have hex2:∃r∈Finset.antidiagonal a,
       PowerSeries.coeff r.1 (PowerSeries.coeff b₁ x.1) *
        PowerSeries.coeff r.2 (PowerSeries.coeff b₂ y.1)≠0:=by
      by_contra hall;push Not at hall;exact hb_ne (Finset.sum_eq_zero hall)
     obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
     rw[Finset.mem_antidiagonal] at ha_mem
     have h1:=ih x hx a₁ b₁ (left_ne_zero_of_mul ha_ne)
     have h2:1≤a₂+b₂:=by
      by_contra h0
      have ha2:a₂=0:=by omega
      have hb2:b₂=0:=by omega
      subst ha2;subst hb2
      exact right_ne_zero_of_mul ha_ne hy
     omega
   · intro x y hx hy a b hne
     change PowerSeries.coeff a (PowerSeries.coeff b (x.1+y.1))≠0 at hne
     rw[map_add,map_add] at hne
     by_cases hx0:PowerSeries.coeff a (PowerSeries.coeff b x.1)=0
     · rw[hx0,zero_add] at hne;exact hy a b hne
     · exact hx a b hx0
 intro f hf
 have hf_deg:=hdeg (2*n^2*F.r) f hf
 let g₁:PowerSeries (PowerSeries C):=
  PowerSeries.mk fun b=>PowerSeries.mk fun a=>
   PowerSeries.coeff (a+M) (PowerSeries.coeff b f.1)
 let g₂:PowerSeries (PowerSeries C):=
  PowerSeries.mk fun b=>PowerSeries.mk fun a=>
   if a<M then PowerSeries.coeff a (PowerSeries.coeff (b+M) f.1) else 0
 have hg₁_mem:g₁∈k4V C n q:=by
  intro a b hne
  simp only[g₁,PowerSeries.coeff_mk] at hne
  have hd:=f.2 (a+M) b hne
  have hM_dvd:n∣M:=⟨n*F.r,by simp[M];ring⟩
  have heq:(a+M)+q*b=(a+q*b)+M:=by ring
  rw[heq] at hd
  exact(Nat.dvd_add_left hM_dvd).mp hd
 have hg₂_mem:g₂∈k4V C n q:=by
  intro a b hne
  simp only[g₂,PowerSeries.coeff_mk] at hne
  split_ifs at hne with ha
  · have hd:=f.2 a (b+M) hne
    have hM_dvd:n∣q*M:=⟨q*n*F.r,by simp[M];ring⟩
    have heq:a+q*(b+M)=(a+q*b)+q*M:=by ring
    rw[heq] at hd
    exact(Nat.dvd_add_left hM_dvd).mp hd
  · exact absurd rfl hne
 have hf_eq:f =
   (⟨k5N C M 0,k5O ⟨n*F.r,by dsimp[M];ring⟩⟩:
    k4V C n q)*⟨g₁,hg₁_mem⟩ +
   (⟨k5N C 0 M,k5O ⟨q*n*F.r,by dsimp[M];ring⟩⟩:
    k4V C n q)*⟨g₂,hg₂_mem⟩:=by
  apply Subtype.ext
  change f.1=k5N C M 0*g₁+k5N C 0 M*g₂
  ext b a
  rw[map_add,map_add,k49,k49]
  simp only[Nat.zero_le,and_true,true_and,Nat.sub_zero,g₁,g₂,PowerSeries.coeff_mk]
  by_cases ha:M≤a
  · have hnotlt:¬ (a<M):=by omega
    simp only[ha, ↓reduceIte,Nat.sub_add_cancel ha,hnotlt]
    split_ifs<;>simp
  · simp only[ha, ↓reduceIte,zero_add]
    have halt:a<M:=by omega
    by_cases hb:M≤b
    · simp only[hb,halt, ↓reduceIte,Nat.sub_add_cancel hb]
    · simp only[hb, ↓reduceIte]
      by_contra hne
      have hge:=hf_deg a b hne
      have:2*n^2*F.r=2*M:=by simp[M];ring
      omega
 rw[hf_eq]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ huM_mem) (Ideal.mul_mem_right _ _ hvM_mem)
theorem k5L
  {C R:Type*} [Field C][CommRing R][IsDomain R][IsNoetherianRing R]
  (u₀:R)(hu₀:u₀≠0)(Q:Ideal R)[Q.IsMaximal](huQ:u₀∈Q)
  (e:(R ⧸ Ideal.span ({u₀}:Set R)) ≃+* Polynomial C):
  k4t.k4s (Localization.AtPrime Q):=by
 let _:CommRing (Localization.AtPrime Q):=inferInstance
 have:IsNoetherianRing (Localization.AtPrime Q):=
  IsLocalization.isNoetherianRing Q.primeCompl (Localization.AtPrime Q) inferInstance
 let ψ:R →+* Polynomial C:=e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({u₀}:Set R)))
 have hψ_surj:Function.Surjective ψ:=e.surjective.comp Ideal.Quotient.mk_surjective
 have hker_ψ:RingHom.ker ψ=Ideal.span ({u₀}:Set R):=by
  ext r
  simp only[RingHom.mem_ker,ψ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
   RingEquiv.coe_toRingHom,map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
 let M:Ideal (Polynomial C):=Q.map ψ
 have hM_comap:M.comap ψ=Q:=by
  ext r
  simp only[Ideal.mem_comap,M]
  constructor
  · intro hr
    have hmem:∃q∈Q,ψ q=ψ r:=by
     have hker_le:RingHom.ker ψ≤Q:=by
      rw[hker_ψ,Ideal.span_le];exact Set.singleton_subset_iff.mpr huQ
     have himg:(Q.map ψ:Set (Polynomial C))=ψ '' (Q:Set R):=by
      ext y
      constructor
      · intro hy
        refine Submodule.span_induction ?_ ⟨0,zero_mem Q,map_zero ψ⟩ ?_ ?_ hy
        · rintro _ ⟨q,hq,rfl⟩;exact⟨q,hq,rfl⟩
        · rintro _ _ _ _ ⟨q₁,hq₁,rfl⟩ ⟨q₂,hq₂,rfl⟩
          exact⟨q₁+q₂,add_mem hq₁ hq₂,map_add ψ _ _⟩
        · rintro a _ _ ⟨q,hq,rfl⟩
          obtain⟨r',rfl⟩:=hψ_surj a
          exact⟨r'*q,Ideal.mul_mem_left Q r' hq,map_mul ψ _ _⟩
      · rintro ⟨q,hq,rfl⟩;exact Ideal.mem_map_of_mem ψ hq
     have:ψ r∈(Q.map ψ:Set (Polynomial C)):=hr
     rw[himg] at this
     exact this
    obtain⟨q,hq,hqr⟩:=hmem
    have hdiff:r-q∈RingHom.ker ψ:=by
     rw[RingHom.mem_ker,map_sub,hqr,sub_self]
    rw[hker_ψ] at hdiff
    have hle:Ideal.span ({u₀}:Set R)≤Q:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huQ)
    have:r=q+(r-q):=by ring
    rw[this]
    exact add_mem hq (hle hdiff)
  · intro hr;exact Ideal.mem_map_of_mem ψ hr
 have hM_max:M.IsMaximal:=by
  rw[Ideal.isMaximal_iff]
  refine⟨?_,fun J y hMJ hyM hyJ=> ?_⟩
  · intro h1
    have:(1:R)∈M.comap ψ:=by rw[Ideal.mem_comap,map_one];exact h1
    rw[hM_comap] at this
    exact(Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q this isUnit_one)
  · obtain⟨r,rfl⟩:=hψ_surj y
    have hrQ:r∉Q:=fun hr=>hyM (by rwa[←hM_comap] at hr)
    obtain⟨c,q,hq,hc⟩:=Ideal.IsMaximal.exists_inv inferInstance hrQ
    have h1:ψ (c*r+q)∈J:=by
     rw[map_add,map_mul]
     exact add_mem (Ideal.mul_mem_left J (ψ c) hyJ) (hMJ (Ideal.mem_map_of_mem ψ hq))
    rw[hc,map_one] at h1
    exact h1
 have:M.IsMaximal:=hM_max
 have hM_ne_bot:M≠ ⊥ := by
  intro hbot
  have hbot_max:(⊥ : Ideal (Polynomial C)).IsMaximal:=hbot ▸ hM_max
  have hX_not:(Polynomial.X:Polynomial C)∉(⊥ : Ideal (Polynomial C)):=by
   simp[Polynomial.X_ne_zero]
  obtain⟨c,q,hq,hc⟩:=Ideal.IsMaximal.exists_inv hbot_max hX_not
  rw[Ideal.mem_bot] at hq
  rw[hq,add_zero] at hc
  have hX_unit:IsUnit (Polynomial.X:Polynomial C):=
   isUnit_iff_exists_inv.mpr ⟨c,by rw[mul_comm,hc]⟩
  have hdeg:=Polynomial.natDegree_eq_zero_of_isUnit hX_unit
  simp at hdeg
 obtain⟨p,hp⟩:=IsPrincipalIdealRing.principal M
 have hp_eq:M=Ideal.span ({p}:Set (Polynomial C)):=by
  simpa[Ideal.submodule_span_eq] using hp
 obtain⟨v₀,hv₀⟩:=hψ_surj p
 have hQ_eq:Q=Ideal.span ({u₀,v₀}:Set R):=by
  apply le_antisymm
  · intro r hr
    have hψr:ψ r∈M:=Ideal.mem_map_of_mem ψ hr
    rw[hp_eq,Ideal.mem_span_singleton] at hψr
    obtain⟨t,ht⟩:=hψr
    obtain⟨s,hs⟩:=hψ_surj t
    have hdiff:r-v₀*s∈RingHom.ker ψ:=by
     rw[RingHom.mem_ker,map_sub,map_mul,hv₀,hs,ht,sub_self]
    rw[hker_ψ,Ideal.mem_span_singleton] at hdiff
    obtain⟨w,hw⟩:=hdiff
    have hr_eq:r=u₀*w+v₀*s:=by linear_combination hw
    rw[hr_eq]
    exact Ideal.add_mem _
     (Ideal.mul_mem_right w _ (Ideal.subset_span (by simp)))
     (Ideal.mul_mem_right s _ (Ideal.subset_span (by simp)))
  · rw[Ideal.span_le]
    rintro x (rfl | rfl)
    · exact huQ
    · change x∈Q
      rw[←hM_comap,Ideal.mem_comap,hv₀,hp_eq]
      exact Ideal.subset_span rfl
 let RM:=Localization.AtPrime M
 have:IsNoetherianRing RM:=IsLocalization.isNoetherianRing M.primeCompl RM inferInstance
 have hM_map:M.map (algebraMap (Polynomial C) RM)=Ideal.span ({algebraMap (Polynomial C) RM p}:Set RM):=by
  have h1:=congr_arg (Ideal.map (algebraMap (Polynomial C) RM)) hp_eq
  rw[h1,Ideal.map_span,Set.image_singleton]
 have hRM_not_field:¬ IsField RM:=by
  intro hf
  have hbot:IsLocalRing.maximalIdeal RM= ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hp_ne:p≠0:=fun h0=>hM_ne_bot (by rw[hp_eq,h0,Ideal.span_singleton_eq_bot])
  have hp_mem:algebraMap (Polynomial C) RM p∈IsLocalRing.maximalIdeal RM:=by
   rw[←Localization.AtPrime.map_eq_maximalIdeal,hM_map]
   exact Ideal.subset_span rfl
  rw[hbot,Ideal.mem_bot] at hp_mem
  exact hp_ne ((map_eq_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mp hp_mem)
 have hRM_princ:(IsLocalRing.maximalIdeal RM).IsPrincipal:=by
  refine⟨⟨algebraMap (Polynomial C) RM p, ?_⟩⟩
  rw[←Localization.AtPrime.map_eq_maximalIdeal,hM_map]
 have:IsDiscreteValuationRing RM:=
  ((IsDiscreteValuationRing.TFAE RM hRM_not_field).out 5 1).mp hRM_princ
 have hcomap_pc:Q.primeCompl≤M.primeCompl.comap ψ:=by
  intro s hs hmem
  exact hs (hM_comap ▸ hmem)
 let φ:Localization.AtPrime Q →+* RM:=IsLocalization.map RM ψ hcomap_pc
 have hφ_surj:Function.Surjective φ:=by
  intro y
  obtain⟨⟨a,t⟩,hy⟩:=IsLocalization.surj M.primeCompl y
  obtain⟨f,rfl⟩:=hψ_surj a
  obtain⟨s,hs⟩:=hψ_surj t.1
  have hsQ:s∈Q.primeCompl:=fun hmem=>t.2 (hs ▸ Ideal.mem_map_of_mem ψ hmem)
  refine⟨IsLocalization.mk' (Localization.AtPrime Q) f ⟨s,hsQ⟩, ?_⟩
  apply mul_right_cancel₀
   ((map_ne_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mpr
    (nonZeroDivisors.ne_zero (M.primeCompl_le_nonZeroDivisors t.2)))
  rw[hy]
  have hspec:=congr_arg φ (IsLocalization.mk'_spec (Localization.AtPrime Q) f ⟨s,hsQ⟩)
  rw[map_mul,IsLocalization.map_eq,IsLocalization.map_eq,hs] at hspec
  exact hspec
 have hker_φ:RingHom.ker φ =
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _):=by
  ext x
  simp only[RingHom.mem_ker,Ideal.mem_span_singleton]
  obtain⟨⟨f,s⟩,hx⟩:=IsLocalization.surj Q.primeCompl x
  have hs_unit:IsUnit (algebraMap R (Localization.AtPrime Q) s.1):=
   IsLocalization.map_units (Localization.AtPrime Q) s
  have hs_ne0:algebraMap R (Localization.AtPrime Q) s.1≠0:=
   (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors)).mpr
    (nonZeroDivisors.ne_zero (Q.primeCompl_le_nonZeroDivisors s.2))
  constructor
  · intro hφ0
    have hψf0:algebraMap (Polynomial C) RM (ψ f)=0:=by
     have h:=congr_arg φ hx
     rw[map_mul,hφ0,zero_mul] at h
     simpa[φ,IsLocalization.map_eq] using h.symm
    have hψf:ψ f=0:=
     (map_eq_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mp hψf0
    have hf_in:f∈Ideal.span ({u₀}:Set R):=by rwa[←hker_ψ]
    obtain⟨w,rfl⟩:=Ideal.mem_span_singleton.mp hf_in
    obtain⟨us,hus⟩:=hs_unit
    refine⟨algebraMap R (Localization.AtPrime Q) w *
     ((us⁻¹:(Localization.AtPrime Q)ˣ):_), ?_⟩
    apply mul_right_cancel₀ hs_ne0
    calc x*algebraMap R (Localization.AtPrime Q) s.1
      = algebraMap R (Localization.AtPrime Q) (u₀*w):=hx
     _=algebraMap R (Localization.AtPrime Q) u₀ *
       (algebraMap R (Localization.AtPrime Q) w *
        ((us⁻¹:(Localization.AtPrime Q)ˣ):_)) *
       algebraMap R (Localization.AtPrime Q) s.1:=by
       rw[map_mul, ←hus];ring_nf;rw[mul_assoc,Units.inv_mul,mul_one]
  · rintro ⟨w,rfl⟩
    rw[map_mul]
    have hu0_map:φ (algebraMap R (Localization.AtPrime Q) u₀)=0:=by
     rw[IsLocalization.map_eq]
     have:ψ u₀=0:=by rw[←RingHom.mem_ker,hker_ψ];exact Ideal.subset_span rfl
     rw[this,map_zero]
    rw[hu0_map,zero_mul]
 let eQ:((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)) ≃+* RM:=
  (Ideal.quotEquivOfEq hker_φ.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
 have hdom:IsDomain ((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)):=
  eQ.toMulEquiv.isDomain RM
 have hdvr:IsDiscreteValuationRing ((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)):=
  k4t.k4s.k4u eQ.symm
 have hu_ne:algebraMap R (Localization.AtPrime Q) u₀≠0:=
  (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime Q)
   Q.primeCompl_le_nonZeroDivisors)).mpr hu₀
 have hmaxQ:IsLocalRing.maximalIdeal (Localization.AtPrime Q) =
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀,
    algebraMap R (Localization.AtPrime Q) v₀}:Set _):=by
  have hQ_map:=congr_arg (Ideal.map (algebraMap R (Localization.AtPrime Q))) hQ_eq
  rw[←Localization.AtPrime.map_eq_maximalIdeal,hQ_map,Ideal.map_span]
  simp
 exact⟨⟨algebraMap R _ u₀,algebraMap R _ v₀,hu_ne,hmaxQ,hdom,hdvr⟩⟩
lemma k5y(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)(hn:0<n)
  (j:Fin (F.r+1)):IsNoetherianRing (k5x C F j):=by
 have:IsNoetherianRing (k4V C n q):=
  k4V.isNoetherianRing C n q hn
 let ι:k4V C n q →+* k5x C F j:=
  { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
     Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
    map_one':=by apply Subtype.ext;exact map_one _
    map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
    map_zero':=by apply Subtype.ext;exact map_zero _
    map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
 let:Algebra (k4V C n q) (k5x C F j):=ι.toAlgebra
 have hft:Algebra.FiniteType (k4V C n q) (k5x C F j):=by
  classical
  refine⟨⟨{⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩,
       ⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩}, ?_⟩⟩
  rw[eq_top_iff]
  intro z _
  let S:Subalgebra (k4V C n q) (k5x C F j):=
   Algebra.adjoin (k4V C n q)
    ({⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩,
     ⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩}:Set (k5x C F j))
  suffices ∀(w:FractionRing (PowerSeries (PowerSeries C)))
    (hw:w∈k5x C F j),(⟨w,hw⟩:k5x C F j)∈S by
   simpa[S] using this z.1 z.2
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · exact S.algebraMap_mem ⟨f,hf⟩
   · exact Algebra.subset_adjoin (by simp)
   · exact Algebra.subset_adjoin (by simp)
  | algebraMap c=>
   have hc:(⟨algebraMap C _ c,Subalgebra.algebraMap_mem _ c⟩:k5x C F j) =
     algebraMap (k4V C n q) (k5x C F j) (algebraMap C _ c):=by
    apply Subtype.ext
    change algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
     algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
      (algebraMap C (PowerSeries (PowerSeries C)) c)
    rw[←IsScalarTower.algebraMap_apply]
   rw[hc]
   exact S.algebraMap_mem _
  | add x y hx hy ihx ihy=>exact add_mem ihx ihy
  | mul x y hx hy ihx ihy=>exact mul_mem ihx ihy
 exact Algebra.FiniteType.isNoetherianRing (k4V C n q) (k5x C F j)
noncomputable def k6v(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) where
 carrier:={ z | ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  z=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨k6r w g≤k6r w f) }
 zero_mem':=⟨0,1,one_ne_zero,by simp,Or.inl rfl⟩
 one_mem':=⟨1,1,one_ne_zero,by simp,Or.inr (le_refl _)⟩
 algebraMap_mem' c:=by
  refine⟨algebraMap C (PowerSeries (PowerSeries C)) c,1,one_ne_zero, ?_, ?_⟩
  · rw[map_one,div_one, ←IsScalarTower.algebraMap_apply]
  · by_cases hc:c=0
    · left;simp[hc]
    · right
      have h1:k6r w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · have h00:PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0:=by
          simp
         simpa using k6s w h00
       · exact Nat.zero_le _
      omega
 add_mem':=by
  rintro z₁ z₂ ⟨f₁,g₁,hg₁,rfl,h1⟩ ⟨f₂,g₂,hg₂,rfl,h2⟩
  refine⟨f₁*g₂+f₂*g₁,g₁*g₂,mul_ne_zero hg₁ hg₂, ?_, ?_⟩
  · have hg₁':algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C))) g₁≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₁
    have hg₂':algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C))) g₂≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₂
    rw[map_add,map_mul,map_mul,map_mul]
    field_simp [hg₁',hg₂']
  · by_cases hsum0:f₁*g₂+f₂*g₁=0
    · exact Or.inl hsum0
    · right
      rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂]
      obtain⟨a,b,hab_eq,hab_ne⟩:=k5l w hsum0
      rw[←hab_eq]
      rw[map_add,map_add] at hab_ne
      by_cases ht1:PowerSeries.coeff a (PowerSeries.coeff b (f₁*g₂))≠0
      · have hf₁_ne:f₁≠0:=fun h0=>ht1 (by simp[h0])
        have hle1:=k6s w ht1
        rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hf₁_ne hg₂] at hle1
        rcases h1 with rfl | h1
        · exact absurd rfl hf₁_ne
        · omega
      · push Not at ht1
        rw[ht1,zero_add] at hab_ne
        have hf₂_ne:f₂≠0:=fun h0=>hab_ne (by simp[h0])
        have hle2:=k6s w hab_ne
        rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hf₂_ne hg₁] at hle2
        rcases h2 with rfl | h2
        · exact absurd rfl hf₂_ne
        · omega
 mul_mem':=by
  rintro z₁ z₂ ⟨f₁,g₁,hg₁,rfl,h1⟩ ⟨f₂,g₂,hg₂,rfl,h2⟩
  refine⟨f₁*f₂,g₁*g₂,mul_ne_zero hg₁ hg₂, ?_, ?_⟩
  · rw[map_mul,map_mul,div_mul_div_comm]
  · by_cases hf₁:f₁=0
    · left;simp[hf₁]
    · by_cases hf₂:f₂=0
      · left;simp[hf₂]
      · right
        rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂,
         k6u (by omega:1≤w.1) (by omega:1≤w.2) hf₁ hf₂]
        rcases h1 with rfl | h1
        · exact absurd rfl hf₁
        · rcases h2 with rfl | h2
          · exact absurd rfl hf₂
          · omega
def k4X(C:Type*)[Field C](w:ℕ×ℕ)
  (z:FractionRing (PowerSeries (PowerSeries C))):Prop:=
 ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  z=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨k6r w g<k6r w f)
lemma k5o(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2){x y:FractionRing (PowerSeries (PowerSeries C))}
  (hx:k4X C w x)(hy:y∈k6v C w hw1 hw2):
  k4X C w (x*y):=by
 rcases hx with ⟨f₁,g₁,hg₁,rfl,h1⟩
 rcases hy with ⟨f₂,g₂,hg₂,rfl,h2⟩
 refine⟨f₁*f₂,g₁*g₂,mul_ne_zero hg₁ hg₂,by rw[map_mul,map_mul,div_mul_div_comm], ?_⟩
 by_cases hf₁:f₁=0
 · left;simp[hf₁]
 · by_cases hf₂:f₂=0
   · left;simp[hf₂]
   · right
     rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂,
      k6u (by omega:1≤w.1) (by omega:1≤w.2) hf₁ hf₂]
     rcases h1 with rfl | h1
     · exact absurd rfl hf₁
     · rcases h2 with rfl | h2
       · exact absurd rfl hf₂
       · omega
lemma k6y(C:Type*)[Field C](m:ℤ×ℤ):
  ∃a₁ b₁ a₂ b₂:ℕ,
   (a₁:ℤ)-(a₂:ℤ)=m.1∧(b₁:ℤ)-(b₂:ℤ)=m.2 ∧
   k6w C m =
    algebraMap (PowerSeries (PowerSeries C)) _ (k5N C a₁ b₁) /
    algebraMap (PowerSeries (PowerSeries C)) _ (k5N C a₂ b₂):=by
 refine⟨m.1.toNat,m.2.toNat,(-m.1).toNat,(-m.2).toNat,by omega,by omega, ?_⟩
 rw[←k6B, ←k6B,div_eq_mul_inv, ←k6C, ←k6x]
 congr 1
 ext<;>dsimp<;>omega
lemma k6A(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2)(m:ℤ×ℤ)
  (hge:0≤ m.1*(w.1:ℤ)+m.2*(w.2:ℤ)):
  k6w C m∈k6v C w hw1 hw2:=by
 obtain⟨a₁,b₁,a₂,b₂,ha,hb,heq⟩:=k6y C m
 change ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  k6w C m=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨k6r w g≤k6r w f)
 refine⟨k5N C a₁ b₁,k5N C a₂ b₂,k5P C a₂ b₂,heq,Or.inr ?_⟩
 rw[k6t,k6t]
 have h:((a₂*w.1+b₂*w.2:ℕ):ℤ)≤((a₁*w.1+b₁*w.2:ℕ):ℤ):=by
  push_cast
  nlinarith
 exact_mod_cast h
lemma k6z(C:Type*)[Field C](w:ℕ×ℕ)(m:ℤ×ℤ)
  (hpos:0< m.1*(w.1:ℤ)+m.2*(w.2:ℤ)):
  k4X C w (k6w C m):=by
 obtain⟨a₁,b₁,a₂,b₂,ha,hb,heq⟩:=k6y C m
 refine⟨k5N C a₁ b₁,k5N C a₂ b₂,k5P C a₂ b₂,heq,Or.inr ?_⟩
 rw[k6t,k6t]
 have h:((a₂*w.1+b₂*w.2:ℕ):ℤ)<((a₁*w.1+b₁*w.2:ℕ):ℤ):=by
  push_cast
  nlinarith
 exact_mod_cast h
lemma k4W.k6e{n q:ℕ}(F:k4W n q)(k:Fin (F.r+2))(hk:0<k.1):
  0<(F.ray k).1:=by
 suffices ∀m:ℕ,(hm:m<F.r+2)→0< m→0<(F.ray ⟨m,hm⟩).1 from
  this k.1 k.2 hk
 intro m
 induction m with
 | zero=>intro _ h;omega
 | succ m ih=>
  intro hm _
  have hst:=F.k5J ⟨m,by omega⟩
  have hlt:(F.ray ⟨m,by omega⟩).1<(F.ray ⟨m+1,hm⟩).1:=hst
  omega
lemma k4W.k6f{n q:ℕ}(F:k4W n q)(k:Fin (F.r+2))(hk:k.1<F.r+1):
  0<(F.ray k).2:=by
 suffices ∀d:ℕ,(hd:d≤F.r+1)→0<d→0<(F.ray ⟨F.r+1-d,by omega⟩).2 by
  have heq:k=⟨F.r+1-(F.r+1-k.1),by omega⟩:=by ext;simp;omega
  rw[heq]
  exact this (F.r+1-k.1) (by omega) (by omega)
 intro d
 induction d with
 | zero=>intro _ h;omega
 | succ d ih=>
  intro hd _
  have hst:=F.k5K ⟨F.r-d,by omega⟩
  have h1:(⟨F.r-d,by omega⟩:Fin (F.r+1)).castSucc=⟨F.r+1-(d+1),by omega⟩:=by
   ext;simp
  have h2:(⟨F.r-d,by omega⟩:Fin (F.r+1)).succ=⟨F.r+1-d,by omega⟩:=by
   ext;simp;omega
  rw[h1,h2] at hst
  omega
theorem k5B(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)
  (hn:0<n)(j:Fin (F.r+1))(hjr:j.1<F.r):
  Nonempty ((k5x C F j ⧸
   Ideal.span ({(⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩:
    k5x C F j)}:Set (k5x C F j))) ≃+* Polynomial C):=by
 let R:=k5x C F j
 let xj:R:=⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:R:=⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let w:ℕ×ℕ:=F.ray j.succ
 have hw1:0<w.1:=F.k6e j.succ (by simp)
 have hw2:0<w.2:=F.k6f j.succ (by simp;omega)
 let mk:R →+* R ⧸ Ideal.span ({yj}:Set R):=Ideal.Quotient.mk (Ideal.span ({yj}:Set R))
 let φ:Polynomial C →+* R ⧸ Ideal.span ({yj}:Set R):=
  mk.comp (Polynomial.aeval xj).toRingHom
 have hm_in_span:∀f:k4V C n q,
   f∈IsLocalRing.maximalIdeal (k4V C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:R)∈Ideal.span ({yj}:Set R):=by
  let ιR:k4V C n q →+* R:=
   { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
      Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
     map_one':=by apply Subtype.ext;exact map_one _
     map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
     map_zero':=by apply Subtype.ext;exact map_zero _
     map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
  intro f hf
  have hmem:=k4V.k5M C n q hn hf
  have hle:Ideal.span { z:k4V C n q |
     ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=k5N C a b } ≤
    (Ideal.span ({yj}:Set R)).comap ιR:=by
   rw[Ideal.span_le]
   rintro z ⟨a,b,hab_pos,hab_dvd,hz_eq⟩
   change z∈(Ideal.span ({yj}:Set R)).comap ιR
   rw[Ideal.mem_comap,Ideal.mem_span_singleton]
   have hm_lat:k4W.k4Z n q ((a:ℤ),(b:ℤ)):=by
    obtain⟨t,ht⟩:=hab_dvd
    exact⟨(t:ℤ),by dsimp;exact_mod_cast ht⟩
   have hexp:=F.k5n hn hm_lat j
   have hp1_nn:0≤F.pair ((a:ℤ),(b:ℤ)) j.castSucc:=by
    have hmul:=F.mul_pair hm_lat j.castSucc
    dsimp only[k5d,k4W.k6d] at hmul
    have hnn:(0:ℤ)≤(a:ℤ)*((F.ray j.castSucc).1:ℤ) +
      (b:ℤ)*((F.ray j.castSucc).2:ℤ):=by positivity
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   have hp2_pos:0<F.pair ((a:ℤ),(b:ℤ)) j.succ:=by
    have hmul:=F.mul_pair hm_lat j.succ
    dsimp only[k5d,k4W.k6d] at hmul
    have hpos:(0:ℤ)<(a:ℤ)*(w.1:ℤ)+(b:ℤ)*(w.2:ℤ):=by
     have hw1z:(1:ℤ)≤(w.1:ℤ):=by omega
     have hw2z:(1:ℤ)≤(w.2:ℤ):=by omega
     have habz:(1:ℤ)≤(a:ℤ)+(b:ℤ):=by omega
     nlinarith
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   let k₁:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.castSucc).toNat
   let k₂:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.succ-1).toNat
   refine⟨xj^k₁*yj^k₂, ?_⟩
   apply Subtype.ext
   change algebraMap (PowerSeries (PowerSeries C)) _ z.1 =
    k6w C (F.k5g j)*(k6w C (F.k5e j)^k₁*k6w C (F.k5g j)^k₂)
   rw[hz_eq, ←k6B,hexp,
    k6x C (F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.k5e j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.k5e j).2)
     (F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.k5g j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.k5g j).2),
    k6D,k6D]
   have hk1:F.pair ((a:ℤ),(b:ℤ)) j.castSucc=(k₁:ℤ):=by omega
   have hk2:F.pair ((a:ℤ),(b:ℤ)) j.succ=1+(k₂:ℤ):=by omega
   rw[hk1,hk2,zpow_natCast,zpow_add₀ (by
    have hu:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
     refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
     intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
    have hv:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
    exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)),zpow_one,zpow_natCast]
   ring
  exact hle hmem
 have hφ_surj:Function.Surjective φ:=by
  intro q
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective q
  suffices ∀(v:FractionRing (PowerSeries (PowerSeries C)))
    (hv:v∈k5x C F j), ∃P:Polynomial C,φ P=mk ⟨v,hv⟩ by
   exact this z.1 z.2
  intro v hv
  induction hv using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · let c:C:=PowerSeries.coeff 0 (PowerSeries.coeff 0 f)
     let f₀:k4V C n q:=
      ⟨f,hf⟩-algebraMap C (k4V C n q) c
     have hf₀_max:f₀∈IsLocalRing.maximalIdeal (k4V C n q):=by
      rw[k4V.mem_maximalIdeal_iff]
      change PowerSeries.coeff 0 (PowerSeries.coeff 0
       (f-algebraMap C (PowerSeries (PowerSeries C)) c))=0
      have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
        PowerSeries.C (PowerSeries.C c):=by
       simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
      rw[hmap,map_sub,map_sub]
      simp[c]
     have hdiff:(⟨algebraMap (PowerSeries (PowerSeries C)) _ f,
       Algebra.subset_adjoin (Or.inl ⟨f,hf,rfl⟩)⟩:R) -
       algebraMap C R c∈Ideal.span ({yj}:Set R):=by
      have h1:=hm_in_span f₀ hf₀_max
      convert h1 using 1
      apply Subtype.ext
      change algebraMap (PowerSeries (PowerSeries C)) _ f -
       algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
       algebraMap (PowerSeries (PowerSeries C)) _
        (f-algebraMap C (PowerSeries (PowerSeries C)) c)
      rw[map_sub, ←IsScalarTower.algebraMap_apply]
     refine⟨Polynomial.C c, ?_⟩
     simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      Polynomial.aeval_C]
     symm
     exact(Ideal.Quotient.eq (I:=Ideal.span ({yj}:Set R))).mpr hdiff
   · exact⟨Polynomial.X,by simp[φ,xj]⟩
   · refine⟨0, ?_⟩
     rw[map_zero]
     symm
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  | algebraMap c=>
   exact⟨Polynomial.C c,by
    simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
     Polynomial.aeval_C];rfl⟩
  | add x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁+P₂, ?_⟩
   rw[map_add,hP₁,hP₂, ←map_add];rfl
  | mul x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁*P₂, ?_⟩
   rw[map_mul,hP₁,hP₂, ←map_mul];rfl
 have hR_le_val:k5x C F j≤k6v C w hw1 hw2:=by
  rw[k5x,Algebra.adjoin_le_iff]
  rintro z (⟨f,_,rfl⟩ | (rfl | rfl))
  · change ∃f' g':PowerSeries (PowerSeries C),g'≠0 ∧
     algebraMap (PowerSeries (PowerSeries C)) _ f =
      algebraMap (PowerSeries (PowerSeries C)) _ f'/algebraMap (PowerSeries (PowerSeries C)) _ g' ∧
     (f'=0∨k6r w g'≤k6r w f')
    refine⟨f,1,one_ne_zero,by simp, ?_⟩
    by_cases hf:f=0
    · exact Or.inl hf
    · right
      have h1:k6r w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · simpa using k6s w (by simp:
          PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0)
       · exact Nat.zero_le _
      omega
  · apply k6A C w hw1 hw2
    have hmp:=F.mul_pair (F.k5f j) j.succ
    rw[F.k5S hn j,mul_zero] at hmp
    change 0=(F.k5e j).1*(w.1:ℤ)+(F.k5e j).2*(w.2:ℤ) at hmp
    linarith
  · apply k6A C w hw1 hw2
    have hmp:=F.mul_pair (F.k5h j) j.succ
    rw[F.k5U hn j,mul_one] at hmp
    change (n:ℤ)=(F.k5g j).1*(w.1:ℤ)+(F.k5g j).2*(w.2:ℤ) at hmp
    omega
 have hyj_pos:k4X C w yj.1:=by
  apply k6z C w
  have hmp:=F.mul_pair (F.k5h j) j.succ
  rw[F.k5U hn j,mul_one] at hmp
  change (n:ℤ)=(F.k5g j).1*(w.1:ℤ)+(F.k5g j).2*(w.2:ℤ) at hmp
  omega
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
   mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hP
  obtain⟨r,hr⟩:=hP
  have hval_pos:k4X C w ((Polynomial.aeval xj P:R).1):=by
   have heq:(Polynomial.aeval xj P:R).1=yj.1*r.1:=congr_arg Subtype.val hr
   rw[heq]
   exact k5o C w hw1 hw2 hyj_pos (hR_le_val r.2)
  rcases hval_pos with ⟨f,g,hg0,hfg_eq,hord_lt⟩
  let D:ℕ:=P.natDegree
  let S:PowerSeries (PowerSeries C):=
   ∑d∈Finset.range (D+1),
    PowerSeries.C (PowerSeries.C (P.coeff d))*k5N C ((D-d)*w.2) (d*w.1)
  have hS_eq:algebraMap (PowerSeries (PowerSeries C)) _ (k5N C (D*w.2) 0) *
    (Polynomial.aeval xj P:R).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ S:=by
   have haeval_val:(Polynomial.aeval xj P:R).1 =
     ∑d∈Finset.range (D+1),
      algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d) *
       (k6w C (F.k5e j))^d:=by
    have h1:Polynomial.aeval xj P =
      ∑d∈Finset.range (D+1),
       algebraMap C R (P.coeff d)*xj^d:=by
     rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self D)]
     refine Finset.sum_congr rfl fun d _=>by rw[Algebra.smul_def]
    rw[h1]
    change (k5x C F j).val (∑d∈Finset.range (D+1),algebraMap C R (P.coeff d)*xj^d)=_
    rw[map_sum]
    refine Finset.sum_congr rfl fun d _=>rfl
   rw[haeval_val,Finset.mul_sum,map_sum]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hd_le:d≤D:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
   rw[map_mul]
   have hC_map:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) (PowerSeries.C (PowerSeries.C (P.coeff d))) =
     algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d):=by
    have hc:PowerSeries.C (PowerSeries.C (P.coeff d)) =
      algebraMap C (PowerSeries (PowerSeries C)) (P.coeff d):=by
     simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
    rw[hc, ←IsScalarTower.algebraMap_apply]
   rw[hC_map]
   rw[←mul_assoc,mul_comm (algebraMap (PowerSeries (PowerSeries C)) _ (k5N C (D*w.2) 0)),
    mul_assoc]
   congr 1
   rw[←k6B, ←k6B, ←zpow_natCast, ←k6D, ←k6x]
   congr 1
   dsimp only[k4W.k5e]
   ext
   · change ((D*w.2:ℕ):ℤ)+(d:ℤ) * -((w.2:ℕ):ℤ)=(((D-d)*w.2:ℕ):ℤ)
     rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd_le];ring
   · change (0:ℤ)+(d:ℤ)*((w.1:ℕ):ℤ)=((d*w.1:ℕ):ℤ)
     push_cast;ring
  have hS_coeff:PowerSeries.coeff 0 (PowerSeries.coeff (D*w.1) S)=P.leadingCoeff:=by
   simp only[S,map_sum]
   rw[Finset.sum_eq_single D]
   · rw[Nat.sub_self,zero_mul]
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,k48]
     simp only[and_self, ↓reduceIte,mul_one];rfl
   · intro d hd hdne
     have hd_lt:d<D:=by have:=Finset.mem_range.mp hd;omega
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,k48]
     have hne_b:D*w.1≠d*w.1:=by nlinarith
     simp[hne_b]
   · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hS_ne0:S≠0:=by
   intro h0
   have h:=congr_arg (fun s=>PowerSeries.coeff 0 (PowerSeries.coeff (D*w.1) s)) h0
   rw[hS_coeff,map_zero,map_zero] at h
   exact(Polynomial.leadingCoeff_ne_zero.mpr hP0) h
  have hS_ord:k6r w S≤D*w.1*w.2:=by
   have hle:=k6s w
    (by rw[hS_coeff];exact Polynomial.leadingCoeff_ne_zero.mpr hP0)
   simpa[mul_assoc,mul_comm] using hle
  have hSg_eq:S*g=k5N C (D*w.2) 0*f:=by
   apply IsFractionRing.injective (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
   rw[map_mul,map_mul, ←hS_eq,hfg_eq]
   have hg':algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) g≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg0
   field_simp [hg']
  rcases hord_lt with rfl | hord_lt
  · rw[mul_zero] at hSg_eq
    exact(mul_ne_zero hS_ne0 hg0) hSg_eq
  · have hf0:f≠0:=by
     intro hf0
     rw[hf0,mul_zero] at hSg_eq
     exact(mul_ne_zero hS_ne0 hg0) hSg_eq
    have hord_eq:=congr_arg (k6r w) hSg_eq
    rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hS_ne0 hg0,
     k6u (by omega:1≤w.1) (by omega:1≤w.2) (k5P C (D*w.2) 0) hf0,
     k6t] at hord_eq
    simp only[zero_mul,add_zero] at hord_eq
    have hmul_eq:D*w.2*w.1=D*w.1*w.2:=by ring
    omega
 exact⟨(RingEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩).symm⟩
theorem k5A(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)
  (hn:0<n)(j:Fin (F.r+1))(hj0:0<j.1):
  Nonempty ((k5x C F j ⧸
   Ideal.span ({(⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩:
    k5x C F j)}:Set (k5x C F j))) ≃+* Polynomial C):=by
 let R:=k5x C F j
 let xj:R:=⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:R:=⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let w:ℕ×ℕ:=F.ray j.castSucc
 have hw1:0<w.1:=F.k6e j.castSucc (by simp[hj0])
 have hw2:0<w.2:=F.k6f j.castSucc (by simp;have:=j.isLt;omega)
 let mk:R →+* R ⧸ Ideal.span ({xj}:Set R):=Ideal.Quotient.mk (Ideal.span ({xj}:Set R))
 let φ:Polynomial C →+* R ⧸ Ideal.span ({xj}:Set R):=
  mk.comp (Polynomial.aeval yj).toRingHom
 have hm_in_span:∀f:k4V C n q,
   f∈IsLocalRing.maximalIdeal (k4V C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:R)∈Ideal.span ({xj}:Set R):=by
  let ιR:k4V C n q →+* R:=
   { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
      Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
     map_one':=by apply Subtype.ext;exact map_one _
     map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
     map_zero':=by apply Subtype.ext;exact map_zero _
     map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
  intro f hf
  have hmem:=k4V.k5M C n q hn hf
  have hle:Ideal.span { z:k4V C n q |
     ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=k5N C a b } ≤
    (Ideal.span ({xj}:Set R)).comap ιR:=by
   rw[Ideal.span_le]
   rintro z ⟨a,b,hab_pos,hab_dvd,hz_eq⟩
   change z∈(Ideal.span ({xj}:Set R)).comap ιR
   rw[Ideal.mem_comap,Ideal.mem_span_singleton]
   have hm_lat:k4W.k4Z n q ((a:ℤ),(b:ℤ)):=by
    obtain⟨t,ht⟩:=hab_dvd
    exact⟨(t:ℤ),by dsimp;exact_mod_cast ht⟩
   have hexp:=F.k5n hn hm_lat j
   have hp1_pos:0<F.pair ((a:ℤ),(b:ℤ)) j.castSucc:=by
    have hmul:=F.mul_pair hm_lat j.castSucc
    dsimp only[k5d,k4W.k6d] at hmul
    have hpos:(0:ℤ)<(a:ℤ)*(w.1:ℤ)+(b:ℤ)*(w.2:ℤ):=by
     have hw1z:(1:ℤ)≤(w.1:ℤ):=by omega
     have hw2z:(1:ℤ)≤(w.2:ℤ):=by omega
     have habz:(1:ℤ)≤(a:ℤ)+(b:ℤ):=by omega
     nlinarith
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   have hp2_nn:0≤F.pair ((a:ℤ),(b:ℤ)) j.succ:=by
    have hmul:=F.mul_pair hm_lat j.succ
    dsimp only[k5d,k4W.k6d] at hmul
    have hnn:(0:ℤ)≤(a:ℤ)*((F.ray j.succ).1:ℤ) +
      (b:ℤ)*((F.ray j.succ).2:ℤ):=by positivity
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   let k₁:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.castSucc-1).toNat
   let k₂:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.succ).toNat
   refine⟨xj^k₁*yj^k₂, ?_⟩
   apply Subtype.ext
   change algebraMap (PowerSeries (PowerSeries C)) _ z.1 =
    k6w C (F.k5e j)*(k6w C (F.k5e j)^k₁*k6w C (F.k5g j)^k₂)
   rw[hz_eq, ←k6B,hexp,
    k6x C (F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.k5e j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.k5e j).2)
     (F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.k5g j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.k5g j).2),
    k6D,k6D]
   have hk1:F.pair ((a:ℤ),(b:ℤ)) j.castSucc=1+(k₁:ℤ):=by omega
   have hk2:F.pair ((a:ℤ),(b:ℤ)) j.succ=(k₂:ℤ):=by omega
   rw[hk1,hk2,zpow_natCast,zpow_add₀ (by
    have hu:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
     refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
     intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
    have hv:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
    exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)),zpow_one,zpow_natCast]
   ring
  exact hle hmem
 have hφ_surj:Function.Surjective φ:=by
  intro q
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective q
  suffices ∀(v:FractionRing (PowerSeries (PowerSeries C)))
    (hv:v∈k5x C F j), ∃P:Polynomial C,φ P=mk ⟨v,hv⟩ by
   exact this z.1 z.2
  intro v hv
  induction hv using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · let c:C:=PowerSeries.coeff 0 (PowerSeries.coeff 0 f)
     let f₀:k4V C n q:=
      ⟨f,hf⟩-algebraMap C (k4V C n q) c
     have hf₀_max:f₀∈IsLocalRing.maximalIdeal (k4V C n q):=by
      rw[k4V.mem_maximalIdeal_iff]
      change PowerSeries.coeff 0 (PowerSeries.coeff 0
       (f-algebraMap C (PowerSeries (PowerSeries C)) c))=0
      have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
        PowerSeries.C (PowerSeries.C c):=by
       simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
      rw[hmap,map_sub,map_sub]
      simp[c]
     have hdiff:(⟨algebraMap (PowerSeries (PowerSeries C)) _ f,
       Algebra.subset_adjoin (Or.inl ⟨f,hf,rfl⟩)⟩:R) -
       algebraMap C R c∈Ideal.span ({xj}:Set R):=by
      have h1:=hm_in_span f₀ hf₀_max
      convert h1 using 1
      apply Subtype.ext
      change algebraMap (PowerSeries (PowerSeries C)) _ f -
       algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
       algebraMap (PowerSeries (PowerSeries C)) _
        (f-algebraMap C (PowerSeries (PowerSeries C)) c)
      rw[map_sub, ←IsScalarTower.algebraMap_apply]
     refine⟨Polynomial.C c, ?_⟩
     simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      Polynomial.aeval_C]
     symm
     exact(Ideal.Quotient.eq (I:=Ideal.span ({xj}:Set R))).mpr hdiff
   · refine⟨0, ?_⟩
     rw[map_zero]
     symm
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
   · exact⟨Polynomial.X,by simp[φ,yj]⟩
  | algebraMap c=>
   exact⟨Polynomial.C c,by
    simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
     Polynomial.aeval_C];rfl⟩
  | add x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁+P₂, ?_⟩
   rw[map_add,hP₁,hP₂, ←map_add];rfl
  | mul x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁*P₂, ?_⟩
   rw[map_mul,hP₁,hP₂, ←map_mul];rfl
 have hR_le_val:k5x C F j≤k6v C w hw1 hw2:=by
  rw[k5x,Algebra.adjoin_le_iff]
  rintro z (⟨f,_,rfl⟩ | (rfl | rfl))
  · change ∃f' g':PowerSeries (PowerSeries C),g'≠0 ∧
     algebraMap (PowerSeries (PowerSeries C)) _ f =
      algebraMap (PowerSeries (PowerSeries C)) _ f'/algebraMap (PowerSeries (PowerSeries C)) _ g' ∧
     (f'=0∨k6r w g'≤k6r w f')
    refine⟨f,1,one_ne_zero,by simp, ?_⟩
    by_cases hf:f=0
    · exact Or.inl hf
    · right
      have h1:k6r w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · simpa using k6s w (by simp:
          PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0)
       · exact Nat.zero_le _
      omega
  · apply k6A C w hw1 hw2
    have hmp:=F.mul_pair (F.k5f j) j.castSucc
    rw[F.k5R hn j,mul_one] at hmp
    change (n:ℤ)=(F.k5e j).1*(w.1:ℤ)+(F.k5e j).2*(w.2:ℤ) at hmp
    omega
  · apply k6A C w hw1 hw2
    have hmp:=F.mul_pair (F.k5h j) j.castSucc
    rw[F.k5T hn j,mul_zero] at hmp
    change 0=(F.k5g j).1*(w.1:ℤ)+(F.k5g j).2*(w.2:ℤ) at hmp
    linarith
 have hxj_pos:k4X C w xj.1:=by
  apply k6z C w
  have hmp:=F.mul_pair (F.k5f j) j.castSucc
  rw[F.k5R hn j,mul_one] at hmp
  change (n:ℤ)=(F.k5e j).1*(w.1:ℤ)+(F.k5e j).2*(w.2:ℤ) at hmp
  omega
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
   mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hP
  obtain⟨r,hr⟩:=hP
  have hval_pos:k4X C w ((Polynomial.aeval yj P:R).1):=by
   have heq:(Polynomial.aeval yj P:R).1=xj.1*r.1:=congr_arg Subtype.val hr
   rw[heq]
   exact k5o C w hw1 hw2 hxj_pos (hR_le_val r.2)
  rcases hval_pos with ⟨f,g,hg0,hfg_eq,hord_lt⟩
  let D:ℕ:=P.natDegree
  let S:PowerSeries (PowerSeries C):=
   ∑d∈Finset.range (D+1),
    PowerSeries.C (PowerSeries.C (P.coeff d))*k5N C (d*w.2) ((D-d)*w.1)
  have hS_eq:algebraMap (PowerSeries (PowerSeries C)) _ (k5N C 0 (D*w.1)) *
    (Polynomial.aeval yj P:R).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ S:=by
   have haeval_val:(Polynomial.aeval yj P:R).1 =
     ∑d∈Finset.range (D+1),
      algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d) *
       (k6w C (F.k5g j))^d:=by
    have h1:Polynomial.aeval yj P =
      ∑d∈Finset.range (D+1),
       algebraMap C R (P.coeff d)*yj^d:=by
     rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self D)]
     refine Finset.sum_congr rfl fun d _=>by rw[Algebra.smul_def]
    rw[h1]
    change (k5x C F j).val (∑d∈Finset.range (D+1),algebraMap C R (P.coeff d)*yj^d)=_
    rw[map_sum]
    refine Finset.sum_congr rfl fun d _=>rfl
   rw[haeval_val,Finset.mul_sum,map_sum]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hd_le:d≤D:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
   rw[map_mul]
   have hC_map:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) (PowerSeries.C (PowerSeries.C (P.coeff d))) =
     algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d):=by
    have hc:PowerSeries.C (PowerSeries.C (P.coeff d)) =
      algebraMap C (PowerSeries (PowerSeries C)) (P.coeff d):=by
     simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
    rw[hc, ←IsScalarTower.algebraMap_apply]
   rw[hC_map]
   rw[←mul_assoc,mul_comm (algebraMap (PowerSeries (PowerSeries C)) _ (k5N C 0 (D*w.1))),
    mul_assoc]
   congr 1
   rw[←k6B, ←k6B, ←zpow_natCast, ←k6D, ←k6x]
   congr 1
   dsimp only[k4W.k5g]
   ext
   · change (0:ℤ)+(d:ℤ)*((w.2:ℕ):ℤ)=((d*w.2:ℕ):ℤ)
     push_cast;ring
   · change ((D*w.1:ℕ):ℤ)+(d:ℤ) * -((w.1:ℕ):ℤ)=(((D-d)*w.1:ℕ):ℤ)
     rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd_le];ring
  have hS_coeff:PowerSeries.coeff (D*w.2) (PowerSeries.coeff 0 S)=P.leadingCoeff:=by
   simp only[S,map_sum]
   rw[Finset.sum_eq_single D]
   · rw[Nat.sub_self,zero_mul]
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,k48]
     simp only[and_self, ↓reduceIte,mul_one];rfl
   · intro d hd hdne
     have hd_lt:d<D:=by have:=Finset.mem_range.mp hd;omega
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,k48]
     have hne_a:D*w.2≠d*w.2:=by nlinarith
     simp[hne_a]
   · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hS_ne0:S≠0:=by
   intro h0
   have h:=congr_arg (fun s=>PowerSeries.coeff (D*w.2) (PowerSeries.coeff 0 s)) h0
   rw[hS_coeff,map_zero,map_zero] at h
   exact(Polynomial.leadingCoeff_ne_zero.mpr hP0) h
  have hS_ord:k6r w S≤D*w.1*w.2:=by
   have hle:=k6s w
    (by rw[hS_coeff];exact Polynomial.leadingCoeff_ne_zero.mpr hP0)
   calc k6r w S≤(D*w.2)*w.1+0*w.2:=hle
    _=D*w.1*w.2:=by ring
  have hSg_eq:S*g=k5N C 0 (D*w.1)*f:=by
   apply IsFractionRing.injective (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
   rw[map_mul,map_mul, ←hS_eq,hfg_eq]
   have hg':algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) g≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg0
   field_simp [hg']
  rcases hord_lt with rfl | hord_lt
  · rw[mul_zero] at hSg_eq
    exact(mul_ne_zero hS_ne0 hg0) hSg_eq
  · have hf0:f≠0:=by
     intro hf0
     rw[hf0,mul_zero] at hSg_eq
     exact(mul_ne_zero hS_ne0 hg0) hSg_eq
    have hord_eq:=congr_arg (k6r w) hSg_eq
    rw[k6u (by omega:1≤w.1) (by omega:1≤w.2) hS_ne0 hg0,
     k6u (by omega:1≤w.1) (by omega:1≤w.2) (k5P C 0 (D*w.1)) hf0,
     k6t] at hord_eq
    simp only[zero_mul,zero_add] at hord_eq
    omega
 exact⟨(RingEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩).symm⟩
theorem k5z(C:Type*)[Field C]{n q:ℕ}
  (F:k4W n q)(hn:0<n)(j:Fin (F.r+1))
  (Q:Ideal (k5x C F j))[Q.IsMaximal]
  (hover:∀f:k4V C n q,
   f∈IsLocalRing.maximalIdeal (k4V C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:k5x C F j)∈Q):
  k4t.k4s (Localization.AtPrime Q):=by
 have:IsNoetherianRing (k5x C F j):=k5y C F hn j
 let xj:k5x C F j:=⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:k5x C F j:=⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 have hzmono_ne:∀m:ℤ×ℤ,k6w C m≠0:=fun m=>by
  have hu:algebraMap (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
    (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
   refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
   intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
  have hv:algebraMap (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
    (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
 have hxj_ne:xj≠0:=fun h=>hzmono_ne (F.k5e j) (congr_arg Subtype.val h)
 have hyj_ne:yj≠0:=fun h=>hzmono_ne (F.k5g j) (congr_arg Subtype.val h)
 have hun_Q:xj^(F.ray j.castSucc).1*yj^(F.ray j.succ).1∈Q:=by
  have hmem:=hover ⟨k5N C n 0,k5O (by simp)⟩
   ((k4V.mem_maximalIdeal_iff C n q _).mpr (by
    change PowerSeries.coeff 0 (PowerSeries.coeff 0 (k5N C n 0))=0
    rw[k48];simp[show(0:ℕ)≠n by omega]))
  convert hmem using 1
  apply Subtype.ext
  change k6w C (F.k5e j)^(F.ray j.castSucc).1 *
    k6w C (F.k5g j)^(F.ray j.succ).1 =
   algebraMap (PowerSeries (PowerSeries C)) _ (k5N C n 0)
  rw[←k6B]
  simp only[Nat.cast_zero]
  have hm:k4W.k4Z n q ((n:ℤ),0):=⟨1,by ring⟩
  have hexp:=F.k5n hn hm j
  have hp1:F.pair ((n:ℤ),0) j.castSucc=((F.ray j.castSucc).1:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.castSucc]
   simp[k5d,k4W.k6d]
  have hp2:F.pair ((n:ℤ),0) j.succ=((F.ray j.succ).1:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.succ]
   simp[k5d,k4W.k6d]
  rw[hexp,hp1,hp2,
   k6x C (((F.ray j.castSucc).1:ℤ)*(F.k5e j).1,
    ((F.ray j.castSucc).1:ℤ)*(F.k5e j).2)
    (((F.ray j.succ).1:ℤ)*(F.k5g j).1,
    ((F.ray j.succ).1:ℤ)*(F.k5g j).2),
   k6D,k6D,zpow_natCast,zpow_natCast]
 have hvn_Q:xj^(F.ray j.castSucc).2*yj^(F.ray j.succ).2∈Q:=by
  have hmem:=hover ⟨k5N C 0 n,k5O (by simp)⟩
   ((k4V.mem_maximalIdeal_iff C n q _).mpr (by
    change PowerSeries.coeff 0 (PowerSeries.coeff 0 (k5N C 0 n))=0
    rw[k48];simp[show(0:ℕ)≠n by omega]))
  convert hmem using 1
  apply Subtype.ext
  change k6w C (F.k5e j)^(F.ray j.castSucc).2 *
    k6w C (F.k5g j)^(F.ray j.succ).2 =
   algebraMap (PowerSeries (PowerSeries C)) _ (k5N C 0 n)
  rw[←k6B]
  simp only[Nat.cast_zero]
  have hm:k4W.k4Z n q (0,(n:ℤ)):=⟨(q:ℤ),by ring⟩
  have hexp:=F.k5n hn hm j
  have hp1:F.pair (0,(n:ℤ)) j.castSucc=((F.ray j.castSucc).2:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.castSucc]
   simp[k5d,k4W.k6d]
  have hp2:F.pair (0,(n:ℤ)) j.succ=((F.ray j.succ).2:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.succ]
   simp[k5d,k4W.k6d]
  rw[hexp,hp1,hp2,
   k6x C (((F.ray j.castSucc).2:ℤ)*(F.k5e j).1,
    ((F.ray j.castSucc).2:ℤ)*(F.k5e j).2)
    (((F.ray j.succ).2:ℤ)*(F.k5g j).1,
    ((F.ray j.succ).2:ℤ)*(F.k5g j).2),
   k6D,k6D,zpow_natCast,zpow_natCast]
 by_cases hjr:j.1<F.r
 · by_cases hyQ:yj∈Q
   · obtain⟨e⟩:=k5B C F hn j hjr
     exact k5L yj hyj_ne Q hyQ e
   · have hx_pow:xj^(F.ray j.castSucc).1∈Q:=by
      rcases Ideal.IsPrime.mem_or_mem inferInstance hun_Q with h1 | h2
      · exact h1
      · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h2) hyQ
     have hj0:0<j.1:=by
      by_contra h0
      have h01:(F.ray j.castSucc).1=0:=by
       have hidx:j.castSucc=⟨0,by omega⟩:=Fin.ext (by change j.1=0;omega)
       rw[hidx,F.k5E]
      rw[h01,pow_zero] at hx_pow
      exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q hx_pow isUnit_one)
     have hxQ:xj∈Q:=Ideal.IsPrime.mem_of_pow_mem inferInstance _ hx_pow
     obtain⟨e⟩:=k5A C F hn j hj0
     exact k5L xj hxj_ne Q hxQ e
 · have hj_eq:j.1=F.r:=by omega
   have hj0:0<j.1:=by have:=F.k5D;omega
   have hr2:(F.ray j.succ).2=0:=by
    have:j.succ=⟨F.r+1,by omega⟩:=by ext;simp[hj_eq]
    rw[this,F.k5G]
   rw[hr2,pow_zero,mul_one] at hvn_Q
   have hxQ:xj∈Q:=Ideal.IsPrime.mem_of_pow_mem inferInstance _ hvn_Q
   obtain⟨e⟩:=k5A C F hn j hj0
   exact k5L xj hxj_ne Q hxQ e
noncomputable def k5s(C:Type*)[Field C]{n q:ℕ}(F:k4W n q)
  (idx:Fin (F.r+1)×Fin 3):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
 Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) ''
    (k4V C n q:Set _)) ∪
   Set.range (fun idx':Fin (F.r+1)×Fin 3=>
    k6w C (k5t F idx')*(k6w C (k5t F idx))⁻¹))
noncomputable def k6j
  {R U:Type*} [CommRing R][CommRing U]
  (ι:R →+* U)(hι_inj:Function.Injective ι)
  (sR:R)(hs_unit:IsUnit (ι sR))
  (hsurj_pow:∀z:U, ∃(r:R)(k:ℕ),z*(ι sR)^k=ι r)
  (Q:Ideal U)[Q.IsPrime]:
  Localization.AtPrime (Q.comap ι) ≃+* Localization.AtPrime Q:=by
 let Q':Ideal R:=Q.comap ι
 have hQ'_prime:Q'.IsPrime:=Ideal.IsPrime.comap ι
 have hsR_not_Q':sR∉Q':=fun hmem=>
  Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q hmem hs_unit)
 have hpc:Q'.primeCompl≤Q.primeCompl.comap ι:=fun _ hs=>hs
 let φ:Localization.AtPrime Q' →+* Localization.AtPrime Q:=
  IsLocalization.map (Localization.AtPrime Q) ι hpc
 have hsR_unit_loc:IsUnit (algebraMap R (Localization.AtPrime Q') sR):=
  IsLocalization.map_units (Localization.AtPrime Q') (⟨sR,hsR_not_Q'⟩:Q'.primeCompl)
 have hψ₀_exists:∃ψ₀:U →+* Localization.AtPrime Q',
   ∀r:R,ψ₀ (ι r)=algebraMap R (Localization.AtPrime Q') r:=by
  let:Algebra R U:=ι.toAlgebra
  have hloc_away:IsLocalization (Submonoid.powers sR) U:=by
   refine⟨?_, ?_, ?_⟩
   · rintro ⟨_,k,rfl⟩
     change IsUnit (ι (sR^k))
     rw[map_pow]
     exact hs_unit.pow k
   · intro z
     obtain⟨r,k,hrk⟩:=hsurj_pow z
     exact⟨⟨r,⟨sR^k,k,rfl⟩⟩,by change z*ι (sR^k)=ι r;rw[map_pow];exact hrk⟩
   · intro x y hxy
     refine⟨1, ?_⟩
     simp only[Submonoid.coe_one,one_mul]
     exact hι_inj hxy
  have hmap_u:∀y:Submonoid.powers sR,
    IsUnit (algebraMap R (Localization.AtPrime Q') y.1):=by
   rintro ⟨_,k,rfl⟩
   rw[map_pow]
   exact hsR_unit_loc.pow k
  exact⟨IsLocalization.lift (M:=Submonoid.powers sR) (S:=U) hmap_u,
   fun r=>IsLocalization.lift_eq hmap_u r⟩
 let ψ₀:U →+* Localization.AtPrime Q':=hψ₀_exists.choose
 have hψ₀:∀r:R,ψ₀ (ι r)=algebraMap R (Localization.AtPrime Q') r:=hψ₀_exists.choose_spec
 have hψ₀_units:∀t:Q.primeCompl,IsUnit (ψ₀ t.1):=by
  intro t
  obtain⟨r,k,hrk⟩:=hsurj_pow t.1
  have hr_not_Q':r∉Q':=by
   intro hrQ'
   have hmul:t.1*(ι sR)^k∈Q:=by rw[hrk];exact hrQ'
   rcases Ideal.IsPrime.mem_or_mem inferInstance hmul with htQ | hsQ
   · exact t.2 htQ
   · exact hsR_not_Q' (Ideal.IsPrime.mem_of_pow_mem (inferInstance:Q.IsPrime) _ hsQ)
  have hr_unit:IsUnit (algebraMap R (Localization.AtPrime Q') r):=
   IsLocalization.map_units (Localization.AtPrime Q') (⟨r,hr_not_Q'⟩:Q'.primeCompl)
  have hmul_eq:ψ₀ t.1*(algebraMap R (Localization.AtPrime Q') sR)^k =
    algebraMap R (Localization.AtPrime Q') r:=by
   rw[←hψ₀ sR, ←map_pow, ←map_mul,hrk,hψ₀ r]
  exact isUnit_of_mul_isUnit_left (hmul_eq ▸ hr_unit)
 let ψ:Localization.AtPrime Q →+* Localization.AtPrime Q':=
  IsLocalization.lift (M:=Q.primeCompl) (S:=Localization.AtPrime Q) hψ₀_units
 have hφ_eq:∀r:R,φ (algebraMap R (Localization.AtPrime Q') r) =
   algebraMap U (Localization.AtPrime Q) (ι r):=
  fun r=>IsLocalization.map_eq hpc r
 have hψφ:∀x,ψ (φ x)=x:=by
  intro x
  obtain⟨⟨r,t⟩,hx⟩:=IsLocalization.surj Q'.primeCompl x
  have ht_unit:IsUnit (algebraMap R (Localization.AtPrime Q') t.1):=
   IsLocalization.map_units (Localization.AtPrime Q') t
  have hcalc:ψ (φ x)*algebraMap R (Localization.AtPrime Q') t.1 =
    x*algebraMap R (Localization.AtPrime Q') t.1:=by
   have h1:=congr_arg (fun z=>ψ (φ z)) hx
   rw[map_mul,map_mul,hφ_eq,hφ_eq,IsLocalization.lift_eq,IsLocalization.lift_eq,
    hψ₀,hψ₀] at h1
   rw[h1,hx]
  exact ht_unit.mul_right_cancel hcalc
 have hφψ₀:∀w:U,φ (ψ₀ w)=algebraMap U (Localization.AtPrime Q) w:=by
  intro w
  obtain⟨r,k,hrk⟩:=hsurj_pow w
  have hsk_unit:IsUnit (algebraMap U (Localization.AtPrime Q) ((ι sR)^k)):=
   (hs_unit.pow k).map _
  apply hsk_unit.mul_right_cancel
  have h1:φ (ψ₀ (w*(ι sR)^k)) =
    φ (ψ₀ w)*algebraMap U (Localization.AtPrime Q) ((ι sR)^k):=by
   rw[map_mul,map_mul,map_pow,map_pow,hψ₀,hφ_eq, ←map_pow]
  rw[←h1,hrk,hψ₀,hφ_eq, ←hrk,map_mul]
 have hφψ:∀y,φ (ψ y)=y:=by
  intro y
  obtain⟨⟨z,t⟩,hy⟩:=IsLocalization.surj Q.primeCompl y
  have ht_unit:IsUnit (algebraMap U (Localization.AtPrime Q) t.1):=
   IsLocalization.map_units (Localization.AtPrime Q) t
  apply ht_unit.mul_right_cancel
  have h1:=congr_arg (fun w=>φ (ψ w)) hy
  rw[map_mul,map_mul,IsLocalization.lift_eq,IsLocalization.lift_eq,hφψ₀,hφψ₀] at h1
  rw[h1,hy]
 exact
  { toFun:=φ
    invFun:=ψ
    left_inv:=hψφ
    right_inv:=hφψ
    map_mul':=map_mul φ
    map_add':=map_add φ }
theorem k44(C:Type*)[Field C]{n q:ℕ}
  (F:k4W n q)(hn:0<n)(idx:Fin (F.r+1)×Fin 3)
  (Q:Ideal (k5s C F idx))[Q.IsMaximal]
  (hover:∀f:k4V C n q,
   f∈IsLocalRing.maximalIdeal (k4V C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:k5s C F idx)∈Q):
  k4t.k4s (Localization.AtPrime Q):=by
 obtain⟨j,hUh_eq⟩:=k43 C F hn idx
 let s:FractionRing (PowerSeries (PowerSeries C)):=
  k6w C (k5t F idx)*(k6w C (F.vertex j))⁻¹
 have hUh_eq':k5s C F idx=Algebra.adjoin C ((k5x C F j:Set _) ∪ {s⁻¹}):=hUh_eq
 have hs_mem_R:s∈k5x C F j:=by
  rw[←k45 C F hn j]
  exact Algebra.subset_adjoin (Or.inr ⟨idx,rfl⟩)
 let sR:k5x C F j:=⟨s,hs_mem_R⟩
 have hR_le:k5x C F j≤k5s C F idx:=by
  rw[hUh_eq']
  exact fun x hx=>Algebra.subset_adjoin (Or.inl hx)
 have hsinv_mem:s⁻¹∈k5s C F idx:=by
  rw[hUh_eq']
  exact Algebra.subset_adjoin (Or.inr rfl)
 let ι:k5x C F j →+* k5s C F idx:=(Subalgebra.inclusion hR_le).toRingHom
 have hι_inj:Function.Injective ι:=fun _ _ h=>Subtype.ext (congr_arg (k5s C F idx).val h)
 have hs_ne0:s≠0:=by
  have hz0:∀m:ℤ×ℤ,k6w C m≠0:=fun m=>by
   have hu:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C)))
     (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
    refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
    intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
   have hv:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C)))
     (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
   exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
  exact mul_ne_zero (hz0 _) (inv_ne_zero (hz0 _))
 have hs_unit_Uh:IsUnit (ι sR):=by
  refine isUnit_iff_exists_inv.mpr ⟨⟨s⁻¹,hsinv_mem⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hs_ne0
 have hsurj_pow:∀z:k5s C F idx, ∃(r:k5x C F j) (k:ℕ),z*(ι sR)^k=ι r:=by
  intro z
  have hz:z.1∈Algebra.adjoin C ((k5x C F j:Set _) ∪ {s⁻¹}):=hUh_eq' ▸ z.2
  suffices ∀(w:FractionRing (PowerSeries (PowerSeries C)))
    (hw:w∈Algebra.adjoin C ((k5x C F j:Set _) ∪ {s⁻¹})),
    ∃(r:k5x C F j) (k:ℕ),w*s^k=r.1 by
   obtain⟨r,k,hrk⟩:=this z.1 hz
   refine⟨r,k, ?_⟩
   apply Subtype.ext
   exact hrk
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with hxR | rfl
   · exact⟨⟨x,hxR⟩,0,by simp⟩
   · exact⟨1,1,by simp[inv_mul_cancel₀ hs_ne0]⟩
  | algebraMap c=>
   exact⟨algebraMap C (k5x C F j) c,0,by simp⟩
  | add x y _ _ ihx ihy=>
   obtain⟨r₁,k₁,h₁⟩:=ihx
   obtain⟨r₂,k₂,h₂⟩:=ihy
   refine⟨r₁*sR^k₂+r₂*sR^k₁,k₁+k₂, ?_⟩
   change (x+y)*s^(k₁+k₂)=r₁.1*s^k₂+r₂.1*s^k₁
   rw[add_mul,pow_add, ←mul_assoc,h₁,mul_comm (s^k₁), ←mul_assoc,h₂]
  | mul x y _ _ ihx ihy=>
   obtain⟨r₁,k₁,h₁⟩:=ihx
   obtain⟨r₂,k₂,h₂⟩:=ihy
   refine⟨r₁*r₂,k₁+k₂, ?_⟩
   change x*y*s^(k₁+k₂)=r₁.1*r₂.1
   rw[pow_add]
   calc x*y*(s^k₁*s^k₂)=(x*s^k₁)*(y*s^k₂):=by ring
    _=r₁.1*r₂.1:=by rw[h₁,h₂]
 let Q':Ideal (k5x C F j):=Q.comap ι
 have hQ'_prime:Q'.IsPrime:=Ideal.IsPrime.comap ι
 have hsR_not_Q':sR∉Q':=by
  intro hmem
  exact(Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q hmem hs_unit_Uh)
 have hover':∀f:k4V C n q,
   f∈IsLocalRing.maximalIdeal (k4V C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:k5x C F j)∈Q':=
  fun f hf=>hover f hf
 have hQ'_max:Q'.IsMaximal:=by
  let xj:k5x C F j:=⟨k6w C (F.k5e j),Algebra.subset_adjoin (Or.inr (by simp))⟩
  let yj:k5x C F j:=⟨k6w C (F.k5g j),Algebra.subset_adjoin (Or.inr (by simp))⟩
  have hun_Q':xj^(F.ray j.castSucc).1*yj^(F.ray j.succ).1∈Q':=by
   have hmem:=hover' ⟨k5N C n 0,k5O (by simp)⟩
    ((k4V.mem_maximalIdeal_iff C n q _).mpr (by
     change PowerSeries.coeff 0 (PowerSeries.coeff 0 (k5N C n 0))=0
     rw[k48];simp[show(0:ℕ)≠n by omega]))
   convert hmem using 1
   apply Subtype.ext
   change k6w C (F.k5e j)^(F.ray j.castSucc).1 *
     k6w C (F.k5g j)^(F.ray j.succ).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ (k5N C n 0)
   rw[←k6B];simp only[Nat.cast_zero]
   have hm:k4W.k4Z n q ((n:ℤ),0):=⟨1,by ring⟩
   have hexp:=F.k5n hn hm j
   have hp1:F.pair ((n:ℤ),0) j.castSucc=((F.ray j.castSucc).1:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.castSucc];simp[k5d,k4W.k6d]
   have hp2:F.pair ((n:ℤ),0) j.succ=((F.ray j.succ).1:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.succ];simp[k5d,k4W.k6d]
   rw[hexp,hp1,hp2,
    k6x C (((F.ray j.castSucc).1:ℤ)*(F.k5e j).1,
     ((F.ray j.castSucc).1:ℤ)*(F.k5e j).2)
     (((F.ray j.succ).1:ℤ)*(F.k5g j).1,
     ((F.ray j.succ).1:ℤ)*(F.k5g j).2),
    k6D,k6D,zpow_natCast,zpow_natCast]
  have hvn_Q':xj^(F.ray j.castSucc).2*yj^(F.ray j.succ).2∈Q':=by
   have hmem:=hover' ⟨k5N C 0 n,k5O (by simp)⟩
    ((k4V.mem_maximalIdeal_iff C n q _).mpr (by
     change PowerSeries.coeff 0 (PowerSeries.coeff 0 (k5N C 0 n))=0
     rw[k48];simp[show(0:ℕ)≠n by omega]))
   convert hmem using 1
   apply Subtype.ext
   change k6w C (F.k5e j)^(F.ray j.castSucc).2 *
     k6w C (F.k5g j)^(F.ray j.succ).2 =
    algebraMap (PowerSeries (PowerSeries C)) _ (k5N C 0 n)
   rw[←k6B];simp only[Nat.cast_zero]
   have hm:k4W.k4Z n q (0,(n:ℤ)):=⟨(q:ℤ),by ring⟩
   have hexp:=F.k5n hn hm j
   have hp1:F.pair (0,(n:ℤ)) j.castSucc=((F.ray j.castSucc).2:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.castSucc];simp[k5d,k4W.k6d]
   have hp2:F.pair (0,(n:ℤ)) j.succ=((F.ray j.succ).2:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.succ];simp[k5d,k4W.k6d]
   rw[hexp,hp1,hp2,
    k6x C (((F.ray j.castSucc).2:ℤ)*(F.k5e j).1,
     ((F.ray j.castSucc).2:ℤ)*(F.k5e j).2)
     (((F.ray j.succ).2:ℤ)*(F.k5g j).1,
     ((F.ray j.succ).2:ℤ)*(F.k5g j).2),
    k6D,k6D,zpow_natCast,zpow_natCast]
  have hex_quot:∃u₀:k5x C F j,u₀∈Q' ∧
    Nonempty ((k5x C F j ⧸ Ideal.span ({u₀}:Set (k5x C F j))) ≃+* Polynomial C):=by
   by_cases hjr:j.1<F.r
   · by_cases hyQ:yj∈Q'
     · exact⟨yj,hyQ,k5B C F hn j hjr⟩
     · have hx_pow:xj^(F.ray j.castSucc).1∈Q':=by
        rcases hQ'_prime.mem_or_mem hun_Q' with h1 | h2
        · exact h1
        · exact absurd (hQ'_prime.mem_of_pow_mem _ h2) hyQ
       have hj0:0<j.1:=by
        by_contra h0
        have h01:(F.ray j.castSucc).1=0:=by
         have hidx:j.castSucc=⟨0,by omega⟩:=Fin.ext (by change j.1=0;omega)
         rw[hidx,F.k5E]
        rw[h01,pow_zero] at hx_pow
        exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' hx_pow isUnit_one)
       exact⟨xj,hQ'_prime.mem_of_pow_mem _ hx_pow,k5A C F hn j hj0⟩
   · have hj_eq:j.1=F.r:=by omega
     have hj0:0<j.1:=by have:=F.k5D;omega
     have hr2:(F.ray j.succ).2=0:=by
      have:j.succ=⟨F.r+1,by omega⟩:=by ext;simp[hj_eq]
      rw[this,F.k5G]
     rw[hr2,pow_zero,mul_one] at hvn_Q'
     exact⟨xj,hQ'_prime.mem_of_pow_mem _ hvn_Q',k5A C F hn j hj0⟩
  obtain⟨u₀,hu₀Q',⟨e⟩⟩:=hex_quot
  let π:k5x C F j →+* Polynomial C:=
   e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({u₀}:Set (k5x C F j))))
  have hπ_surj:Function.Surjective π:=e.surjective.comp Ideal.Quotient.mk_surjective
  have hker_π:RingHom.ker π=Ideal.span ({u₀}:Set (k5x C F j)):=by
   ext r
   simp only[RingHom.mem_ker,π,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  let M:Ideal (Polynomial C):=Q'.map π
  have hM_comap:M.comap π=Q':=by
   ext r
   simp only[Ideal.mem_comap,M]
   constructor
   · intro hr
     have himg:(Q'.map π:Set (Polynomial C))=π '' (Q':Set (k5x C F j)):=by
      ext y
      constructor
      · intro hy
        refine Submodule.span_induction ?_ ⟨0,zero_mem Q',map_zero π⟩ ?_ ?_ hy
        · rintro _ ⟨q,hq,rfl⟩;exact⟨q,hq,rfl⟩
        · rintro _ _ _ _ ⟨q₁,hq₁,rfl⟩ ⟨q₂,hq₂,rfl⟩
          exact⟨q₁+q₂,add_mem hq₁ hq₂,map_add π _ _⟩
        · rintro a _ _ ⟨q,hq,rfl⟩
          obtain⟨r',rfl⟩:=hπ_surj a
          exact⟨r'*q,Ideal.mul_mem_left Q' r' hq,map_mul π _ _⟩
      · rintro ⟨q,hq,rfl⟩;exact Ideal.mem_map_of_mem π hq
     have:π r∈(Q'.map π:Set (Polynomial C)):=hr
     rw[himg] at this
     obtain⟨q,hq,hqr⟩:=this
     have hdiff:r-q∈RingHom.ker π:=by rw[RingHom.mem_ker,map_sub,hqr,sub_self]
     rw[hker_π] at hdiff
     have hle:Ideal.span ({u₀}:Set (k5x C F j))≤Q':=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu₀Q')
     have:r=q+(r-q):=by ring
     rw[this];exact add_mem hq (hle hdiff)
   · intro hr;exact Ideal.mem_map_of_mem π hr
  have hM_prime:M.IsPrime:=by
   rw[Ideal.isPrime_iff]
   refine⟨?_,fun {a b} hab=> ?_⟩
   · intro htop
     have h1:(1:k5x C F j)∈M.comap π:=by rw[Ideal.mem_comap,map_one,htop];trivial
     rw[hM_comap] at h1
     exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' h1 isUnit_one)
   · obtain⟨x,rfl⟩:=hπ_surj a
     obtain⟨y,rfl⟩:=hπ_surj b
     have hxy:x*y∈M.comap π:=by rw[Ideal.mem_comap,map_mul];exact hab
     rw[hM_comap] at hxy
     rcases hQ'_prime.mem_or_mem hxy with hx | hy
     · exact Or.inl (Ideal.mem_map_of_mem π hx)
     · exact Or.inr (Ideal.mem_map_of_mem π hy)
  have hM_ne_bot:M≠ ⊥ := by
   intro hbot
   have hQ'_ker:Q'=RingHom.ker π:=by
    rw[←hM_comap,hbot];rfl
   let ps:Polynomial C:=π sR
   have hps_ne0:ps≠0:=fun h0=>hsR_not_Q' (by rw[hQ'_ker,RingHom.mem_ker];exact h0)
   obtain⟨w,hw⟩:=hπ_surj (1+Polynomial.X*ps)
   have hw_not_Q':w∉Q':=by
    intro hwQ
    rw[hQ'_ker,RingHom.mem_ker,hw] at hwQ
    have h0:=congr_arg (fun p:Polynomial C=>p.coeff 0) hwQ
    simp at h0
   have hιw_not_Q:ι w∉Q:=hw_not_Q'
   obtain⟨c,q_u,hq_u,hc⟩:=Ideal.IsMaximal.exists_inv inferInstance hιw_not_Q
   obtain⟨r,k,hrk⟩:=hsurj_pow c
   have hmemQ:ι (r*w-sR^k)∈Q:=by
    have heq:ι (r*w-sR^k)= - (q_u*(ι sR)^k):=by
     rw[map_sub,map_mul,map_pow, ←hrk]
     linear_combination ((ι sR)^k)*hc
    rw[heq]
    exact neg_mem (Ideal.mul_mem_right _ Q hq_u)
   have hmemQ':r*w-sR^k∈Q':=hmemQ
   rw[hQ'_ker,RingHom.mem_ker,map_sub,map_mul,map_pow,hw] at hmemQ'
   have hdiv:π r*(1+Polynomial.X*ps)=ps^k:=sub_eq_zero.mp hmemQ'
   have hcop:IsCoprime (1+Polynomial.X*ps) (ps^k):=
    IsCoprime.pow_right (⟨1, -Polynomial.X,by ring⟩:IsCoprime (1+Polynomial.X*ps) ps)
   obtain⟨a,b,hab⟩:=hcop
   have hunit:IsUnit (1+Polynomial.X*ps):=
    isUnit_iff_exists_inv.mpr ⟨a+b*π r,by linear_combination hab+b*hdiv⟩
   have hdeg0:=Polynomial.natDegree_eq_zero_of_isUnit hunit
   have hdeg_pos:1≤(1+Polynomial.X*ps).natDegree:=by
    have hXps:(Polynomial.X*ps).natDegree=ps.natDegree+1:=by
     rw[Polynomial.natDegree_mul Polynomial.X_ne_zero hps_ne0,Polynomial.natDegree_X];omega
    have hlt:(1:Polynomial C).natDegree<(Polynomial.X*ps).natDegree:=by
     rw[Polynomial.natDegree_one,hXps];omega
    rw[add_comm,Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,hXps];omega
   omega
  have hM_max:M.IsMaximal:=hM_prime.isMaximal hM_ne_bot
  rw[←hM_comap]
  exact Ideal.comap_isMaximal_of_surjective π hπ_surj
 have:Q'.IsMaximal:=hQ'_max
 let eLoc:Localization.AtPrime Q' ≃+* Localization.AtPrime Q:=
  k6j ι hι_inj sR hs_unit_Uh hsurj_pow Q
 have:k4t.k4s (Localization.AtPrime Q'):=
  k5z C F hn j Q' hover'
 exact k4t.k4s.of_ringEquiv (R:=Localization.AtPrime Q')
  { toFun:=eLoc
    invFun:=eLoc.symm
    left_inv:=eLoc.left_inv
    right_inv:=eLoc.right_inv
    map_mul':=map_mul eLoc
    map_add':=map_add eLoc }
end FormalCyclicQuotient
end k4Y
