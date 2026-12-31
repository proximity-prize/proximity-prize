import ProximityPrize.SubmissionLower.DiscCenter18
import ProximityPrize.SubmissionLower.HarvestPlus18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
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
