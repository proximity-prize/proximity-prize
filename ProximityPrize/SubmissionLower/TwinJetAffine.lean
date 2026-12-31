import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.QuotaAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{θ x y z x' y' z' R R':ℚ}


def payment(σ:Affine.Scheme)(b u:ℕ):=Affine.fuel σ b u-47000000000

def cutTest(c m n t x y z r:ℕ):=
 decide (1091*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/1091):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:1091*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]

structure Offer(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:1091*k<y
 cap:y≤1091*l
 gain:Cut (payment σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (1091*Affine.both σ b u a w l*47234) y (y-1091*k) y (y/1091)
 bend:Cut (payment σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (1091*Affine.both σ b u a w l*hazard u) y (y-1091*k) e (y/1091)

theorem Offer.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:Offer σ b u a w l e x y)(h₁:Offer σ b u a w l e x' y'):
  Offer σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/1091) (y'/1091)=blend θ y y'/1091:=by unfold blend;ring
 have hD:blend θ (y-1091*x) (y'-1091*x')=blend θ y y'-1091*blend θ x x':=by unfold blend;ring
 constructor
 · exact(blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr

end Aster71.Swell.QuotaAffine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.QuotaAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{μ τ κ y:ℚ}

def nodeTest(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (1091*k<y∧y≤1091*l) &&
  cutTest (payment σ b u) (1091*(m+n)) n (1091*m*47234) y (y-1091*k) y y &&
  cutTest (payment σ b u) (1091*(m+n)) n (1091*m*hazard u) y (y-1091*k) e y

theorem node_sound(he:0<e)(h:nodeTest σ b u a w l e k j=true):
  Offer σ b u a w l e k j:=by
 simp only[nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (1091*(m+n)) n (1091*m*47234) y (y-1091*k) y (y/1091))
  (hd:Cut c (1091*(m+n)) n (1091*m*t) y (y-1091*k) e (y/1091)):
  Affine.Slash c m n k (1091/max 47234 ((t:ℚ)*y/e)) (y/1091):=by
 unfold Cut at hc hd
 have hpay:(((1091*(m+n):ℕ):ℚ))/(y*(y/1091))=((m:ℚ)+n)/((y/1091)*(y/1091)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Affine.Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/1091-k=(y-1091*k)/1091:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-1091*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-1091*k=0
   · simp[hz]
   · push_cast
     field_simp

theorem Offer.slope(he:0<e)(h:Offer σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧1091=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.Slash (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,1091/κ,y/1091,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

end Aster71.Swell.QuotaAffine
end
end

noncomputable section
namespace Aster71.Swell.QuotaAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}

theorem Offer.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:Offer σ b u a w l e i x)(h₁:Offer σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   Offer σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.QuotaAffine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.QuotaAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*1091*t/((38*y+78*1091*x)*z)+(1091/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Turn c m n t x y z R)(h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*1091*x) (38*y'+78*1091*x') =
   38*blend θ y y'+78*1091*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*1091*x by positivity)
  (show 0<38*y'+78*1091*x' by positivity) hz hz' (show(0:ℚ)≤20*1091*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(1091/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound(hi:0< i)(he:0<e)(hj:1091*i<j)
  (h:cutTest c (1091*(m+n)) n (39*1091*t*j) j (j-1091*i) ((38*j+40*1091*i)*e) j=true):
  Turn c m n t i (j-1091*i) e (j/1091):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*1091*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(1091:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((1091:ℚ)*(m+n))/(j*(j/1091))=((m:ℚ)+n)/((j/1091)*(j/1091)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-1091*i)+78*1091*i=38*j+40*1091*i by ring]
 field_simp
<;>ring

structure OfferF(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:1091*k<y
 cap:y≤1091*l
 gain:Cut (payment σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (39*1091*Affine.both σ b u a w l*47234) y (y-1091*k) (38*y+40*1091*k) (y/1091)
 bend:Turn (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l)
  (Affine.both σ b u a w l*hazard u) k (y-1091*k) e (y/1091)

theorem OfferF.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:OfferF σ b u a w l e x y)(h₁:OfferF σ b u a w l e x' y'):
  OfferF σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/1091) (y'/1091)=blend θ y y'/1091:=by unfold blend;ring
 have hD:blend θ (y-1091*x) (y'-1091*x')=blend θ y y'-1091*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*1091*x) (38*y'+40*1091*x')=
     38*blend θ y y'+40*1091*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*1091*x by positivity) (show 0<38*y'+40*1091*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr


def nodeTestF(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (0<k∧1091*k<y∧y≤1091*l) &&
  cutTest (payment σ b u) (1091*(m+n)) n (39*1091*m*47234) y (y-1091*k) (38*y+40*1091*k) y &&
  cutTest (payment σ b u) (1091*(m+n)) n (39*1091*(m*hazard u)*y) y (y-1091*k) ((38*y+40*1091*k)*e) y

theorem node_soundF(he:0<e)(h:nodeTestF σ b u a w l e k j=true):
  OfferF σ b u a w l e k j:=by
 simp only[nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*1091*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

theorem slashF (hk:(0:ℚ)<k) (hp:1091*k<y) (he:0<e)
  (hc:Cut c (1091*(m+n)) n (39*1091*m*47234) y (y-1091*k) (38*y+40*1091*k) (y/1091))
  (hd:Turn c m n (m*t) (k:ℚ) (y-1091*k) e (y/1091)) :
  Affine.AuctionSlash c m n k (1091/max 47234 ((t:ℚ)*y/e)) (y/1091):=by
 unfold Cut at hc
 have hpay:(((1091*(m+n):ℕ):ℚ))/(y*(y/1091))=((m:ℚ)+n)/((y/1091)*(y/1091)):=by
  push_cast
  ring
 rw [hpay] at hc
 unfold Turn at hd
 unfold Affine.AuctionSlash
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/1091-k=(y-1091*k)/1091:=by ring
 have hsmall:(1091:ℚ)/max 47234 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47234:ℚ)≤ max 47234 ((t:ℚ)*y/e):=le_max_left ..
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only [hm]
 rw [show (38:ℚ)*(y-1091*k)+78*1091*k=38*y+40*1091*k by ring] at hd
 have ht:(k:ℚ)<y/1091:=by linarith only [hp]
 have hh':=Gauge.singleWidth_le hsmall ht.le
 have hw:0<Gauge.singleWidth (y/1091) k:=by unfold Gauge.singleWidth; positivity
 have hc':((m:ℚ)+n)/((y/1091)*(y/1091))+n/(y/1091)+
   m/((1091/max 47234 ((t:ℚ)*y/e))*Gauge.singleWidth (y/1091) k*(y/1091-k))<c:=by
  rw [Gauge.singleWidth,hR,max_def]
  split
  · rename_i h
    have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
    have hq':(t:ℚ)≠0:=by
     intro h'
     rw [h',zero_mul,zero_div] at hq
     exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring
 refine lt_of_le_of_lt (add_le_add le_rfl ?_) hc'
 refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
 · exact mul_pos (mul_pos (by positivity) hw) (sub_pos.mpr ht)
 · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by positivity)) (sub_nonneg.mpr ht.le)

theorem OfferF.slope(he:0<e)(h:OfferF σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧1091=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.AuctionSlash (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,1091/κ,y/1091,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]


end Aster71.Swell.QuotaAffine
end

noncomputable section
namespace Aster71.Swell.QuotaAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}

theorem OfferF.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:OfferF σ b u a w l e i x)(h₁:OfferF σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   OfferF σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.QuotaAffine
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.QuotaAffine
open Finset Banner
open scoped Classical
section
variable{a b c d e h i j k l m n p q r s t u v w x y z χ:ℕ}{xs:List Node}
def pairTest(σ:Affine.Scheme)(b u a w l e i x j y:ℕ):=
 (nodeTest σ b u a w l e i x && nodeTest σ b u a w l e j y) ||
 (nodeTestF σ b u a w l e i x && nodeTestF σ b u a w l e j y)

def lineChain(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest (Affine.lane χ) b u a 0 l e i x || nodeTestF (Affine.lane χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest (Affine.lane χ) b u a 0 l e i x j y &&
   lineChain χ b u a w l e j y xs

theorem line_march(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:lineChain χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer (Affine.lane χ) b u a 0 l e s z∨OfferF (Affine.lane χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh

def MixedLin(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer (Affine.lane χ) b u a w l e k y∨OfferF (Affine.lane χ) b u a w l e k y)

def linearPage(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel (Affine.lane χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic(h:linearPage χ b u a w l e z i x xs=true):
  Affine.Basics (Affine.lane χ) b u a w l e∧LinearPermit b u a w z∧lineChain χ b u z w l e i x xs=true:=by
 rw[linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

end
section
variable{σ:Affine.Scheme}{a b c d e f g h i j k l m n p q r s t u v w x y:ℕ}{xs:List Node}
def Suitable(σ:Affine.Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*Affine.stride σ*(k+1)∧y<r+1∧Offer σ b u a w l e k y

def SuitableF(σ:Affine.Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*Affine.stride σ*(k+1)∧y<r+1∧OfferF σ b u a w l e k y


def chainMix(σ:Affine.Scheme)(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*Affine.stride σ)≤ i) &&
   (nodeTest σ b u a w l e i x || nodeTestF σ b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest σ b u a w l e i x j y &&
   chainMix σ b u a w l e j y xs

theorem march_mix(he:0<e)(hk:k≤u*w/(6*Affine.stride σ))
  (h:chainMix σ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer σ b u a w l e s z∨OfferF σ b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh

def Mixed(σ:Affine.Scheme)(b u a w l e q t r:ℕ):=
 Suitable σ b u a w l e q t r∨SuitableF σ b u a w l e q t r

theorem bdr_mix(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix σ b u a w l e i x xs=true):
  Mixed σ b u a w l e q t (march (q*t/(6*Affine.stride σ)) i x xs):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*Affine.stride σ:=by unfold Affine.stride;split_ifs<;>decide
 have hx:q*t<6*Affine.stride σ*(s+1):=by
  rw[Nat.mul_comm (6*Affine.stride σ)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)


def checked(σ:Affine.Scheme)(b u a w l e x:ℕ):List Node→Bool
 | []=>false
 | ⟨i,y⟩ :: xs=>
  decide (l/180≤ i∧x=y) &&
   (nodeTest σ b u a w l e i y || nodeTestF σ b u a w l e i y) &&
   chainMix σ b u a w l e i y xs

theorem checked_march(he:0<e)(hk:k≤u*w/(6*Affine.stride σ))
  (h:checked σ b u a w l e x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧l/180≤ s∧z<(march k 0 x xs:ℚ)+1 ∧
   (Offer σ b u a w l e s z∨OfferF σ b u a w l e s z):=by
 cases xs with
 | nil=>simp[checked] at h
 | cons p xs=>
  rcases p with ⟨i,y⟩
  rw[checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain⟨⟨⟨hi,rfl⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hki=>
   refine⟨i,x,hki,hi,?_,hj.imp (node_sound he) (node_soundF he)⟩
   rw[Nat.sub_self,mul_zero,Nat.zero_div,Nat.add_zero]
   linarith
  next hki=>
   obtain⟨s,z,hs,hz,hh'⟩:=march_mix he hk hh
   exact⟨s,z,hs,by omega,hz,hh'⟩

def pageMix(σ:Affine.Scheme)(b u a w l e x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧a≤38*(l/180+1)∧(b=18→a≤37*(l/180+1))∧w≤15*(l/180+1)) && checked σ b u a w l e x xs

theorem page_basic(h:pageMix σ b u a w l e x xs=true):
  Affine.Basics σ b u a w l e∧checked σ b u a w l e x xs=true∧a≤38*(l/180+1)∧(b=18→a≤37*(l/180+1))∧w≤15*(l/180+1):=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hu,h18,hv⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn,hu,h18,hv⟩

end
end Aster71.Swell.QuotaAffine
end
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Tests
variable{μ τ:ℚ}
theorem Slash.tollReduced{C₀:ℕ}(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (C₀) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((C₀:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

theorem AuctionSlash.tollReduced{C₀:ℕ}(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:AuctionSlash (C₀) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.auctionCost l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((C₀:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

end Aster71.Swell.Affine
end
