import ProximityPrize.SubmissionBinaryLower.OuterLoad72
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open u3V LG
local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
def Rel(a b:B):Prop:=IsRelPrime (a.map ι) (b.map ι)
lemma amH.dvd{p r:B}{H:ℕ}(b:amH p H)(c:p≠0)(a:r∣p):amH r H:=by
 obtain⟨t,rt⟩:=a
 have h:TS p<=H:=(uur ..).mpr b
 have m:=rt ▸ c
 rw[rt,ehG (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)] at h
 exact(uur ..).mp ((Nat.le_add_right _ _).trans h)
lemma fTS{a b:B}{H:ℕ}(h:a≠0)(l:b≠0)(n:amH a H)(o:amH b H)
 (f:Rel a b):
 ∃ E:Finset K,E.card<=(a.natDegree+b.natDegree+2)*H /\ ∀ z∉E,
  aq7 a z≠0/\(aq7 a z).natDegree=a.natDegree/\IsCoprime (aq7 a z) (aq7 b z):=by
 let r:=resultant a b a.natDegree b.natDegree
 let d:=a.leadingCoeff*b.leadingCoeff*r
 have y:r≠0:=u8Z a b h l f
 have t:d≠0:=mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr h) (leadingCoeff_ne_zero.mpr l)) y
 have m (p:B)(hp:amH p H):ukp.wdegBi 0 p<=H:=by
  apply(ukp.uoe 0 H p).mpr
  intro j i x
  simpa only[Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero x).trans (hp j)
 have D:r.natDegree<=b.natDegree*H+a.natDegree*H:=
  (ukp.urX 0 H H _ _ a b (m a n) (m b o) le_rfl le_rfl).trans (Nat.sub_le _ _)
 have e:d.natDegree<=(a.natDegree+b.natDegree+2)*H:=by
  have p:=n a.natDegree;have q:=o b.natDegree
  rw[coeff_natDegree] at p q
  have u:=natDegree_mul_le (p:=a.leadingCoeff) (q:=b.leadingCoeff)
  unfold d;rw[add_mul,add_mul]
  exact natDegree_mul_le.trans (by omega)
 refine⟨d.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans e),?_⟩
 intro z v
 have c:d.eval z≠0:=fun C=>v (Multiset.mem_toFinset.mpr ((mem_roots t).mpr C))
 simp only[d,eval_mul,mul_ne_zero_iff] at c
 let j:=evalRingHom z
 have k:a.map j≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero j c.1.1];exact c.1.1)
 have g:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=a) c.1.1)
 have s:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=b) c.1.2)
 refine⟨k,g,?_⟩
 by_contra w
 apply c.2
 change j (resultant a b a.natDegree b.natDegree)=0
 rw[<-resultant_map_map,<-g,<-s]
 exact resultant_eq_zero_iff.mpr ⟨Or.inl k,w⟩
lemma iIg{a b:B}(h:a≠0):∃g u v:B,g≠0/\a=g*u/\b=g*v/\Rel u v:=by
 have d:=IsFractionRing.injective K[X] (RatFunc K)
 let c:=EuclideanDomain.gcd (a.map ι) (b.map ι)
 have j:c≠0:=fun z=>(Polynomial.map_ne_zero_iff d).mpr h (EuclideanDomain.gcd_eq_zero_iff.mp z).1
 obtain⟨g,gp,gn,gd,ga⟩:=u4M c j
 obtain⟨u,au⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
 obtain⟨v,bv⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
 refine⟨g,u,v,gn,au,bv,?_⟩
 intro t l m
 have k:g.map ι*t∣c:=by
  apply EuclideanDomain.dvd_gcd
  ·rw[au,Polynomial.map_mul];exact mul_dvd_mul_left _ l
  ·rw[bv,Polynomial.map_mul];exact mul_dvd_mul_left _ m
 obtain⟨w,e⟩:=k.trans ga.symm.dvd
 have f:g.map ι≠0:=(Polynomial.map_ne_zero_iff d).mpr gn
 apply isUnit_iff_exists_inv.mpr
 refine⟨w,mul_left_cancel₀ f ?_⟩
 rw[<-mul_assoc,mul_one];exact e.symm
lemma pair{a b:B}{H:ℕ}(h:a≠0)(o:amH a H)(p:amH b H):
 ∃ (g:B)(E:Finset K),g≠0/\g∣a/\g∣b/\E.card<=(a.natDegree+b.natDegree+2)*H /\
 ∀ z∉E,∀ (l:A→+*AlgebraicClosure K),
   l (aq7 a z)=0->l (aq7 b z)=0->l (aq7 g z)=0:=by
 by_cases j:b=0
 ·refine⟨a,∅,h,dvd_refl _,j.symm ▸ dvd_zero _,by simp,?_⟩
  exact fun _ _ _ e _=>e
 obtain⟨g,u,v,gn,e,d,c⟩:=iIg (b:=b) h
 have k:u∣a:=e.symm ▸ dvd_mul_left _ _
 have m:v∣b:=d.symm ▸ dvd_mul_left _ _
 have s:u≠0:=right_ne_zero_of_mul (e ▸ h)
 have w:v≠0:=right_ne_zero_of_mul (d ▸ j)
 obtain⟨E,ec,cp⟩:=fTS s w (o.dvd h k) (p.dvd j m) c
 refine⟨g,E,gn,⟨u,e⟩,⟨v,d⟩,ec.trans (Nat.mul_le_mul_right _ ?_),?_⟩
 ·have:=natDegree_le_of_dvd k h;have:=natDegree_le_of_dvd m j;omega
 intro z n l r t
 by_contra f
 unfold aq7 at r t f
 rw[e,Polynomial.map_mul,map_mul] at r
 rw[d,Polynomial.map_mul,map_mul] at t
 have q:=(cp z n).2.2.map l
 unfold aq7 at q
 rw[(mul_eq_zero.mp r).resolve_left f,(mul_eq_zero.mp t).resolve_left f] at q
 exact not_isCoprime_zero_zero q
lemma leave{g d:B}(b:g≠0):
 ∃ h:B,h≠0/\h∣g/\Rel h d/\∀ z:K,∀ l:A→+*AlgebraicClosure K,
  l (aq7 d z)≠0->l (aq7 g z)=0->l (aq7 h z)=0:=by
 induction g using (measure (fun p:B=>p.natDegree)).wf.induction with
 | _ g ih=>
  by_cases a:Rel g d
  ·exact⟨g,b,dvd_refl _,a,fun _ _ _ e=>e⟩
  unfold Rel IsRelPrime at a
  push Not at a
  obtain⟨t,tg,td,non⟩:=a
  have j:t≠0:=by
   rintro rfl
   exact(Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X] (RatFunc K))).mpr b (zero_dvd_iff.mp tg)
  have q:0<t.natDegree:=by
   by_contra! m;apply non
   rw[Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree j,show t.natDegree=0 by omega];rfl
  obtain⟨u,up,un,ud,ua⟩:=u4M t j
  obtain⟨v,e⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans tg)
  obtain⟨w,o⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans td)
  have k:v≠0:=right_ne_zero_of_mul (e ▸ b)
  have n:v.natDegree<g.natDegree:=by rw[e,natDegree_mul un k];omega
  obtain⟨h,hn,dv,rel,safe⟩:=ih v n k
  refine⟨h,hn,dv.trans (e.symm ▸ dvd_mul_left _ _),rel,?_⟩
  intro z l c f
  refine safe z l c ?_
  unfold aq7 at *
  rw[o,Polynomial.map_mul,map_mul] at c
  rw[e,Polynomial.map_mul,map_mul] at f
  exact(mul_eq_zero.mp f).resolve_left (left_ne_zero_of_mul c)
