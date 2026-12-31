import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
namespace Aster71.Swell.MixedAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{θ x y z x' y' z' R R':ℚ}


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
 gain:Cut (Affine.fuel σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (1091*Affine.both σ b u a w l*47234) y (y-1091*k) y (y/1091)
 bend:Cut (Affine.fuel σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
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

end Aster71.Swell.MixedAffine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MixedAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{μ τ κ y:ℚ}

def nodeTest(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (1091*k<y∧y≤1091*l) &&
  cutTest (Affine.fuel σ b u) (1091*(m+n)) n (1091*m*47234) y (y-1091*k) y y &&
  cutTest (Affine.fuel σ b u) (1091*(m+n)) n (1091*m*hazard u) y (y-1091*k) e y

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
   Affine.Slash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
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

end Aster71.Swell.MixedAffine
end
end

noncomputable section
namespace Aster71.Swell.MixedAffine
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

end Aster71.Swell.MixedAffine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.MixedAffine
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
 gain:Cut (Affine.fuel σ b u) (1091*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (39*1091*Affine.both σ b u a w l*47234) y (y-1091*k) (38*y+40*1091*k) (y/1091)
 bend:Turn (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l)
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
  cutTest (Affine.fuel σ b u) (1091*(m+n)) n (39*1091*m*47234) y (y-1091*k) (38*y+40*1091*k) y &&
  cutTest (Affine.fuel σ b u) (1091*(m+n)) n (39*1091*(m*hazard u)*y) y (y-1091*k) ((38*y+40*1091*k)*e) y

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
   Affine.AuctionSlash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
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


end Aster71.Swell.MixedAffine
end

noncomputable section
namespace Aster71.Swell.MixedAffine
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

end Aster71.Swell.MixedAffine
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.MixedAffine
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

def pageMix(σ:Affine.Scheme)(b u a w l e i x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix σ b u a w l e i x xs

theorem page_basic(h:pageMix σ b u a w l e i x xs=true):
  Affine.Basics σ b u a w l e∧chainMix σ b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end
end Aster71.Swell.MixedAffine
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}

def grantMixed(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩

theorem grantMixed_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(1091-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantMixed M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantMixed]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(1091-h) by omega)
 have hh:=Nat.mul_le_mul_right (1091-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

theorem mixedVaultCheck_sound(h₀:vaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  VaultSlide (grantMixed M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantMixed]
 omega
end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem mixedHeightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

/-- The left endpoint moves with the minimum available height N. -/
theorem mixedTiltLine(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem mixedChanging(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132162*b≤ i)(hj:max i (132162*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132162*b)) 1091)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1091)
  (hh:h≤1091)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1091-N)*R) (δ+(1091-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1091).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=mixedHeightDown hs hn (hh₀.trans hr) hh
 have hy:=mixedHeightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (mixedTiltLine hn hh hq hi) hq hx₀
  (mixedHeightDown hs le_rfl hleft (hn.trans hh)) hx
  (mixedHeightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (mixedHeightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (mixedHeightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (mixedHeightDown hs hn hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}
variable{δ M B C Z₀ R:ℕ}
variable{T:Stipend}
def Window.mixedGuard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.mixedFund(x:Window)(h:ℕ):=
 grantMixed x.order x.wage x.rebate x.decay h
def Window.mixedBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay

theorem Window.mixedLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.mixedGuard T b a d=true)(hl:L≤x.upper)(ht:T.tallMet L h μ):
  (x.mixedFund h).paid μ:=by
 simp only[mixedGuard,decide_eq_true_eq] at hx
 exact grantMixed_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.mixedBasic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.mixedGuard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.mixedBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.mixedBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.mixedBasic_sound{x:Window}
  (hx:x.mixedBasic T b u g a w z p t r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.mixedGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  VaultPlan (x.mixedFund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.mixedBound h) c:=by
 simp only[mixedBasic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[mixedGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.mixedHeightDown ha hn hr hh,mixedVaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.mixedChanging (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical

def Sheet.mixedQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 MixedAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.mixedQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.mixedQuadPage k (k.prefix g true false) s.fast && s.mixedQuadPage k (k.prefix g true true) s.fast &&
  s.mixedQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.mixedQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.mixedQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.mixedQuadPage k (Affine.lane k.lane) s.fast &&
 s.mixedQuadPage k (k.seven true) s.slow &&
 s.mixedQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.mixedQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.mixedQuadSeven k else s.mixedQuadBase k g

def Sheet.mixedLinearPage(s:Sheet)(k:Info):=
 MixedAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.mixedLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.mixedLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.mixedSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 MixedAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   5 5 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w 5 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w 5 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w 5 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w 5 6 s.c &&
   s.fast.test (ordinaryPlan s.a s.w k.b k.u 7) s.w 5 7 s.c else true)

def Sheet.mixedTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.mixedQuad k g else if k.family=1 then s.mixedLine k g else s.mixedSimple k g

end Aster71.Step14
end
end
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def mixedEmpty:Stipend:=⟨fun _=>0,fun _=>0⟩

def Sheet.mixedCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.mixedTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.mixedBasic mixedEmpty k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def MixedCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.mixedCheck k g x=true

def mixedScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.mixedCheck k g x && mixedScan k g (x.upper+1) j rest

theorem mixedScanned{xs:List (Sheet×Window)}(hx:mixedScan k g i j xs=true):
  MixedCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[mixedScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[mixedScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem MixedCovered.join(ha:MixedCovered k g i j)(hb:MixedCovered k g j l):MixedCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

theorem Sheet.mixedTerms(hc:s.mixedCheck k g x=true):
  s.mixedTest k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (x.mixedBasic mixedEmpty k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[mixedCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end
