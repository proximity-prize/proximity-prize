import ProximityPrize.SubmissionLower.HarvestStep18
import ProximityPrize.SubmissionLower.DiscCenter18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableFive:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,2,(0,1,1),t=>if t=0 then 20 else if t=1 then 20 else if t=8 then 8 else if t=2 then 8 else if t=9 then 4 else 0
 | 5,0,2,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,2,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,2,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,2,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,2,(0,1,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -16 else if t=9 then -4 else if t=16 then -4 else if t=33 then -4 else 0
 | 5,1,2,(1,2,0),t=>if t=0 then -80 else if t=1 then -40 else if t=8 then -28 else if t=2 then -16 else if t=32 then -28 else if t=9 then -8 else if t=3 then -4 else if t=33 then -8 else 0
 | 5,1,2,(2,0,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=16 then -4 else 0
 | 5,1,2,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -24 else if t=9 then -4 else if t=33 then -4 else 0
 | 5,1,2,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,5,2,(0,1,1),t=>if t=40 then 4 else 0
 | 5,5,2,(1,2,0),t=>if t=17 then -4 else 0
 | 5,5,2,(2,0,1),t=>if t=34 then -4 else 0
 | 5,5,2,(3,1,0),t=>if t=11 then 4 else 0
 | 5,5,2,(5,0,0),t=>if t=5 then -4 else 0
 | 5,0,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,3,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,3,(5,0,0),t=>if t=0 then 4 else 0
 | 5,2,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 8 else if t=8 then 12 else if t=32 then 12 else if t=9 then 4 else if t=3 then -4 else if t=16 then 8 else if t=33 then 4 else if t=4 then -4 else 0
 | 5,2,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 16 else if t=8 then 12 else if t=2 then 12 else if t=32 then 12 else if t=9 then 8 else if t=3 then 8 else if t=16 then 4 else if t=33 then 8 else if t=10 then 4 else if t=4 then 4 else 0
 | 5,2,3,(3,1,0),t=>if t=0 then 60 else if t=1 then 32 else if t=8 then 32 else if t=2 then 12 else if t=32 then 32 else if t=9 then 12 else if t=16 then 12 else if t=33 then 12 else if t=4 then -4 else 0
 | 5,2,3,(5,0,0),t=>if t=0 then 24 else if t=1 then 12 else if t=8 then 12 else if t=2 then 4 else if t=32 then 12 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else 0
 | 5,0,4,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,4,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,4,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -20 else if t=9 then -4 else 0
 | 5,1,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,3,4,(3,1,0),t=>if t=0 then -20 else if t=1 then -16 else if t=8 then -16 else if t=2 then -12 else if t=32 then -16 else if t=9 then -12 else if t=3 then -8 else if t=16 then -12 else if t=33 then -12 else if t=10 then -8 else if t=4 then -4 else 0
 | 5,3,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -12 else if t=8 then -12 else if t=2 then -8 else if t=32 then -12 else if t=9 then -8 else if t=3 then -4 else if t=16 then -8 else if t=33 then -8 else if t=10 then -4 else 0
 | _,_,_,_,_=>0
def fiveRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableFive u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nfg4:fiveRules 5 0 2 2=true :=Kq
theorem nfg7:fiveRules 5 1 2 1=true :=Kq
theorem nfh1:fiveRules 5 5 2 0=true :=Kq
theorem nfg5:fiveRules 5 0 3 3=true :=Kq
theorem nfg9:fiveRules 5 2 3 1=true :=Kq
theorem nfg6:fiveRules 5 0 4 4=true :=Kq
theorem nfg8:fiveRules 5 1 4 2=true :=Kq
theorem nfh0:fiveRules 5 3 4 1=true :=Kq
theorem recover_five{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:fiveRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableFive u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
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
theorem special_bound5[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:fiveRules u l n r=true)(hr':r≤u)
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
 obtain⟨f,hf,hf'⟩:=recover_five hu h₀ hn hr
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
def dcut(n:ℕ):=if n≤3 then 2 else 3
theorem five_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+dcut n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:fiveRules 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  special_bound5 rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+dcut n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 have hb:=liftRow nfh1 hn Dp (by omega)
 have hd:dcut n=2∨(dcut n=3∧n=4):=by unfold dcut;split<;>omega
 by_cases hz:z=0
 · by_cases h4:n=4
   · have h:=liftRow nfg6 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow nfg5 (by omega) Dp (by omega)
     omega
   have h:=liftRow nfg4 hn Dp (by omega)
   omega
 by_cases h4:n=4
 · by_cases h1:z=1
   · have h:=liftRow nfg8 (by omega) Dp (by omega)
     omega
   by_cases hz:z≤3
   · have h:=liftRow nfh0 (by omega) Dp (by omega)
     omega
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow nfg9 (by omega) Dp (by omega)
   omega
 by_cases h1:z=1
 · have h:=liftRow nfg7 hn Dp (by omega)
   omega
 omega
theorem five_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+dcut n≤ν.degree+level α β 2 h ∧
  2*m+n≤2*ν.degree+mid α β h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(five_single hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,h⟩:=attained hne α β 2
   rw[h,←add_assoc ν.degree]
   exact(five_single hν hw hH he hm hj hn hn' hmin).2.1
 obtain⟨j,hj,hh⟩:=mid_attain hne α β
 rw[hh]
 have hz:=(five_single hν hw hH he hm hj hn hn' hmin).2.2
 omega
end Aster71.Contact.Harvest
end
end
