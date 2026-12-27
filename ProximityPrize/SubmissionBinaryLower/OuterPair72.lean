import ProximityPrize.SubmissionBinaryLower.OuterLoad72
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial B6401ContactKerD B6402SeedCoordinates B6402MixedDegree
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open B6407SmallAlg B6407GradedShear
local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
def Rel (a b:B):Prop:=IsRelPrime (a.map ι) (b.map ι)
theorem peak.dvd {p r:B} {H:ℕ} (hp:peak p H) (pn:p≠0) (dv:r∣p):peak r H:=by
 obtain ⟨t,rt⟩:=dv
 have h:seedDegree p≤H:=(seedDegree_le ..).mpr hp
 have m:=rt ▸ pn
 rw[rt,seedDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)] at h
 exact (seedDegree_le ..).mp ((Nat.le_add_right _ _).trans h)
theorem rel_good {a b:B} {H:ℕ} (an:a≠0) (bn:b≠0) (pa:peak a H) (pb:peak b H)
 (cop:Rel a b):
 ∃ E:Finset K,E.card≤(a.natDegree+b.natDegree+2)*H ∧ ∀ z∉E,
  atSeed a z≠0 ∧ (atSeed a z).natDegree=a.natDegree ∧ IsCoprime (atSeed a z) (atSeed b z):=by
 let r:=resultant a b a.natDegree b.natDegree
 let d:=a.leadingCoeff*b.leadingCoeff*r
 have rn:r≠0:=resultant_ne_zero_of_coprime_ratFunc a b an bn cop
 have dn:d≠0:=mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr an) (leadingCoeff_ne_zero.mpr bn)) rn
 have dx (p:B) (hp:peak p H):B6401KerD2.wdegBi 0 p≤H:=by
  apply (B6401KerD2.wdegBi_le_iff 0 H p).mpr
  intro j i nz
  simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans (hp j)
 have rh:r.natDegree≤b.natDegree*H+a.natDegree*H:=
  (B6401KerD2.natDegree_resultant_le_wdegBi 0 H H _ _ a b (dx a pa) (dx b pb) le_rfl le_rfl).trans (Nat.sub_le _ _)
 have size:d.natDegree≤(a.natDegree+b.natDegree+2)*H:=by
  have p:=pa a.natDegree;have q:=pb b.natDegree
  rw[coeff_natDegree] at p q
  have u:=natDegree_mul_le (p:=a.leadingCoeff) (q:=b.leadingCoeff)
  unfold d;rw[add_mul,add_mul]
  exact natDegree_mul_le.trans (by omega)
 refine ⟨d.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans size),?_⟩
 intro z hz
 have ne:d.eval z≠0:=fun zz => hz (Multiset.mem_toFinset.mpr ((mem_roots dn).mpr zz))
 simp only[d,eval_mul,mul_ne_zero_iff] at ne
 let j:=evalRingHom z
 have au:a.map j≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero j ne.1.1];exact ne.1.1)
 have ad:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=a) ne.1.1)
 have bd:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=b) ne.1.2)
 refine ⟨au,ad,?_⟩
 by_contra no
 apply ne.2
 change j (resultant a b a.natDegree b.natDegree)=0
 rw[←resultant_map_map,←ad,←bd]
 exact resultant_eq_zero_iff.mpr ⟨Or.inl au,no⟩
theorem split_rel {a b:B} (an:a≠0):∃g u v:B,g≠0 ∧ a=g*u∧b=g*v∧Rel u v:=by
 have inj:=IsFractionRing.injective K[X] (RatFunc K)
 let c:=EuclideanDomain.gcd (a.map ι) (b.map ι)
 have cn:c≠0:=fun z=>(Polynomial.map_ne_zero_iff inj).mpr an (EuclideanDomain.gcd_eq_zero_iff.mp z).1
 obtain ⟨g,gp,gn,gd,ga⟩:=exists_prim_associated_ratFunc c cn
 obtain ⟨u,au⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
 obtain ⟨v,bv⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
 refine ⟨g,u,v,gn,au,bv,?_⟩
 intro t tu tv
 have dh:g.map ι*t∣c:=by
  apply EuclideanDomain.dvd_gcd
  ·rw[au,Polynomial.map_mul];exact mul_dvd_mul_left _ tu
  ·rw[bv,Polynomial.map_mul];exact mul_dvd_mul_left _ tv
 obtain ⟨w,e⟩:=dh.trans ga.symm.dvd
 have gn':g.map ι≠0:=(Polynomial.map_ne_zero_iff inj).mpr gn
 apply isUnit_iff_exists_inv.mpr
 refine ⟨w,mul_left_cancel₀ gn' ?_⟩
 rw[←mul_assoc,mul_one];exact e.symm
theorem pair {a b:B} {H:ℕ} (an:a≠0) (pa:peak a H) (pb:peak b H):
 ∃ (g:B) (E:Finset K),g≠0 ∧ g∣a ∧ g∣b ∧ E.card≤(a.natDegree+b.natDegree+2)*H ∧
 ∀ z∉E,∀ (l:A→+*AlgebraicClosure K),
   l (atSeed a z)=0→l (atSeed b z)=0→l (atSeed g z)=0:=by
 by_cases bn:b=0
 ·refine ⟨a,∅,an,dvd_refl _,bn.symm ▸ dvd_zero _,by simp,?_⟩
  exact fun _ _ _ e _=>e
 obtain ⟨g,u,v,gn,e,d,c⟩:=split_rel (b:=b) an
 have du:u∣a:=e.symm ▸ dvd_mul_left _ _
 have dv:v∣b:=d.symm ▸ dvd_mul_left _ _
 have un:u≠0:=right_ne_zero_of_mul (e ▸ an)
 have vn:v≠0:=right_ne_zero_of_mul (d ▸ bn)
 obtain ⟨E,ec,cp⟩:=rel_good un vn (pa.dvd an du) (pb.dvd bn dv) c
 refine ⟨g,E,gn,⟨u,e⟩,⟨v,d⟩,ec.trans (Nat.mul_le_mul_right _ ?_),?_⟩
 ·have:=natDegree_le_of_dvd du an;have:=natDegree_le_of_dvd dv bn;omega
 intro z hz l r t
 by_contra bad
 unfold atSeed at r t bad
 rw[e,Polynomial.map_mul,map_mul] at r
 rw[d,Polynomial.map_mul,map_mul] at t
 have q:=(cp z hz).2.2.map l
 unfold atSeed at q
 rw[(mul_eq_zero.mp r).resolve_left bad,(mul_eq_zero.mp t).resolve_left bad] at q
 exact not_isCoprime_zero_zero q

theorem leave {g d:B} (gn:g≠0) :
 ∃ h:B,h≠0∧h∣g∧Rel h d∧∀ z:K,∀ l:A→+*AlgebraicClosure K,
  l (atSeed d z)≠0→l (atSeed g z)=0→l (atSeed h z)=0:=by
 induction g using (measure (fun p:B=>p.natDegree)).wf.induction with
 | _ g ih=>
  by_cases cp:Rel g d
  ·exact ⟨g,gn,dvd_refl _,cp,fun _ _ _ e=>e⟩
  unfold Rel IsRelPrime at cp
  push Not at cp
  obtain ⟨t,tg,td,non⟩:=cp
  have tn:t≠0:=by
   rintro rfl
   exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X] (RatFunc K))).mpr gn (zero_dvd_iff.mp tg)
  have tp:0<t.natDegree:=by
   by_contra! bad;apply non
   rw[Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree tn,show t.natDegree=0 by omega];rfl
  obtain ⟨u,up,un,ud,ua⟩:=exists_prim_associated_ratFunc t tn
  obtain ⟨v,e⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans tg)
  obtain ⟨w,o⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans td)
  have vn:v≠0:=right_ne_zero_of_mul (e ▸ gn)
  have lt:v.natDegree<g.natDegree:=by rw[e,natDegree_mul un vn];omega
  obtain ⟨h,hn,dv,rel,safe⟩:=ih v lt vn
  refine ⟨h,hn,dv.trans (e.symm ▸ dvd_mul_left _ _),rel,?_⟩
  intro z l hz he
  refine safe z l hz ?_
  unfold atSeed at *
  rw[o,Polynomial.map_mul,map_mul] at hz
  rw[e,Polynomial.map_mul,map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hz)
end
end ProximityPrize.SubmissionBinaryLower.Outer72
