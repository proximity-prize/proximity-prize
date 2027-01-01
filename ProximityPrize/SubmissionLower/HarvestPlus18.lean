import ProximityPrize.SubmissionLower.HarvestStep18
import ProximityPrize.SubmissionLower.DiscCenter18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Disc18
open scoped Classical Pointwise
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {u:ℕ}{H:Form k}{pin msg:ι→k}{μ:ι→ℕ}
theorem nes3(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(d:ℕ):
  ∃t,(u+2)/3≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*((u+2)/3)+2*d*t≤2*altitude d H+262144*t:=by
 obtain⟨ν,hν,hw,h⟩:=max_index hne hH
 let P:=fiber H ν
 let r:=P.natDegree
 let q:=P.coeff r
 have hq:q≠0:=by
  rw[show q=P.coeff P.natDegree from rfl,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h
 have hlt:(u+2)/3≤ν.degree:=by
  rw[ord_eq] at hw
  rw[deg_eq]
  omega
 have hheight:q.natDegree+d*r+d*ν.degree≤altitude d H:=
  (Nat.add_le_add_right (height_le.mp le_rfl _ hq) _).trans (fiber_height h d)
 let z:=fun i=>Polynomial.rootMultiplicity (pin i) q
 have hz: ∑i,z i≤q.natDegree:=
  roots_bound hi hq (fun i _=>Polynomial.pow_rootMultiplicity_dvd q _)
 have hj (i:ι):
   μ i≤ν.degree+z i+r∧μ i+(u+2)/3≤ν.degree+2*z i+r:=by
  have hq':(Polynomial.taylor (Polynomial.C (msg i)) P).coeff r=q:=by
   rw[show r=P.natDegree from rfl,←Polynomial.natDegree_taylor P (Polynomial.C (msg i)),
    Polynomial.coeff_natDegree,Polynomial.leadingCoeff_taylor]
   exact Polynomial.coeff_natDegree.symm
  have hr:=nb1p hu hν hw hH (fiber_coeff H ν) (hm i) (j:=r) (by
   rw[hq'];exact hq)
  dsimp only[P] at hq'
  simp only[hq'] at hr
  exact hr
 have h₁:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).1)
 have h₂:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2)
 simp only[sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←Finset.mul_sum] at h₁ h₂
 refine⟨r+ν.degree,by omega,fiber_degree h,?_⟩
 rw[Nat.mul_add,Nat.mul_add,Nat.mul_add]
 rw[mul_assoc,mul_assoc]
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
theorem na2t[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:3≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+3≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hb:m≤ν.degree+z+j:=(nb1p hu hν hw hH he hm hj).1
 have liftRow (p r:ℕ) (hp:p≤n) (hr:r≤u) (hx:plusRules u z p r=true):
   m+r≤ν.degree+z+j:=
  nB2E hu hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) hx hr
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
theorem nbn3[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)(hmin:∀x∈H.support,ord x=u→3≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(na2t hu hν hw hH he hm hj le_rfl (by decide) hmin).1
 obtain⟨j,hj,h⟩:=attained hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(na2t hu hν hw hH he hm hj le_rfl (by decide) hmin).2.1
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
  have hr:=na2t hu hν hw hH (fiber_coeff H ν) (hm i) (j:=r) (by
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
theorem nqD1(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(d:ℕ)
  (hmin:∀x∈H.support,ord x=u→4≤size (pos x)):
  ∃t,4≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*3+2*d*t≤2*altitude d H+262144*t ∧
   2*(∑i,μ i)+262144*4+3*d*t≤3*altitude d H+2*262144*t:=by
 exact mean_plus_generic hu hH hne hi hc hm d (by decide) (by decide) hmin
theorem nbn5(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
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
