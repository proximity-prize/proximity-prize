import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.JetInlet
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
namespace Aster71.Swell.UpperSingleAffine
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

end Aster71.Swell.UpperSingleAffine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.UpperSingleAffine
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

end Aster71.Swell.UpperSingleAffine
end
end

noncomputable section
namespace Aster71.Swell.UpperSingleAffine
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

end Aster71.Swell.UpperSingleAffine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.UpperSingleAffine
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


end Aster71.Swell.UpperSingleAffine
end

noncomputable section
namespace Aster71.Swell.UpperSingleAffine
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

end Aster71.Swell.UpperSingleAffine
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.UpperSingleAffine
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
end Aster71.Swell.UpperSingleAffine
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
def Sheet.upperSingleQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 UpperSingleAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.upperSingleQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.upperSingleQuadPage k (k.prefix g true false) s.fast && s.upperSingleQuadPage k (k.prefix g true true) s.fast &&
  s.upperSingleQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.upperSingleQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.upperSingleQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.upperSingleQuadPage k (Affine.lane k.lane) s.fast &&
 s.upperSingleQuadPage k (k.seven true) s.slow &&
 s.upperSingleQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.upperSingleQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.upperSingleQuadSeven k else s.upperSingleQuadBase k g

def Sheet.upperSingleLinearPage(s:Sheet)(k:Info):=
 UpperSingleAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.upperSingleLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.upperSingleLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.upperSingleSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 UpperSingleAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else if k.u=7∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-7≤ s.a-k.b-(s.w-7) ∧
   2*(s.cut+g-7)≤ s.w-7∧7≤ s.cut+g) &&
  s.fast.test (SlopeTrim.TailOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 6 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.upperSingleTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.upperSingleQuad k g else if k.family=1 then s.upperSingleLine k g else s.upperSingleSimple k g

end Aster71.Step14
end
end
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
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
theorem auctionSelectDF{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<auctionCost l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*stride σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem auctionSelectSevenF(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<auctionCost l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu₀':Banner.width H*n<6*stride σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

end Aster71.Swell.Affine
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
theorem auctionSelectSFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr


end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
section
theorem mid_selectMExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.widthLin H*n<2*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
open Aster71.Step14
theorem mid_selectSExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
theorem mid_selectPairExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
end
section
theorem mid_auctionSelectMFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.widthLin H*n<2*2*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr

theorem mid_auctionSelectPairFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:DoubleCut.spanIndex 2 H=4)(hu:n<k+1)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=linearPrice hp hB permit.2.1
 have hC:=linearPrice hp hB permit.2.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr
open Aster71.Step14

theorem mid_auctionSelectSFExtra(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr
end
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
def UpperSingleAffine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (UpperSingleAffine.Offer (Affine.lane χ) b u a w l e k y∨UpperSingleAffine.OfferF (Affine.lane χ) b u a w l e k y)

def UpperSingleAffine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (UpperSingleAffine.Offer (Affine.lane χ) b u a 0 l e k y∨UpperSingleAffine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem UpperSingleAffine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:UpperSingleAffine.lineChain χ b u a w l e 0 i xs=true):
  UpperSingleAffine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=UpperSingleAffine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)









end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell.UpperSingleAffine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Affine.Scheme}
open Plane
theorem rejectWide{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (page:Affine.Basics σ b u₁ a w l e)(hRule:r₂=2∨r₂=3)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1091)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (page:Affine.Basics σ b u₁ a w l e)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1091)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectSeven hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectSevenF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell.UpperSingleAffine
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
theorem doubleSelect(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hM:∀η:Derivation ℤ Φ Φ,Follows φ H g.d η→ Plane.Multiplicity φ η 2)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<12*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 have hv:=hM δ hd
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 hsum




end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Affected(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)
  (h:Polynomial Φ)(k:ℕ)(v:Scale Φ)(μ:ℚ)(z:Φ):Prop:=
 ∃f∈parts h,coeffDer δ f=0∧k<copies h f ∧
  (¬ ∀i,IsAlgebraic E (f.coeff i))∧0<lift v μ z f

theorem Local.eval_zero_of_gain(hv:Local v φ.toRingHom u)
  {P:Polynomial (MvPolynomial Coord E)}{s:E}(hμ:0<μ)
  (hf:f∣P.map φ.toRingHom)
  (hpos:0<lift v μ (algebraMap E Φ s) f):
  (P.map (MvPolynomial.eval u)).eval s=0:=by
 let Q:=P.eval (MvPolynomial.C s)
 have hr:(P.map (MvPolynomial.eval u)).eval s=MvPolynomial.eval u Q:=by
  simpa only[MvPolynomial.eval_C] using Polynomial.eval_map_apply
   (p:=P) (MvPolynomial.eval u) (MvPolynomial.C s)
 rw[hr]
 by_contra hn
 have hQ:φ.toRingHom Q≠0:=by
  intro hzero
  have hq:Q∈thick u 1:=hv.marked.incident (RingHom.mem_ker.mpr hzero)
  rw[thick_one,aeval_eq_eval] at hq
  exact hn hq
 let t:=algebraMap E Φ s
 have ht:φ.toRingHom (MvPolynomial.C s)=t:=φ.commutes s
 have hz:(P.map φ.toRingHom).eval t=φ.toRingHom Q:=by
  simpa only[ht] using Polynomial.eval_map_apply (p:=P) φ.toRingHom (MvPolynomial.C s)
 have hP:P.map φ.toRingHom≠0:=by
  intro h
  exact hQ (hz.symm.trans (by rw[h,Polynomial.eval_zero]))
 have hlow:0≤ score v 0 (P.map φ.toRingHom):=by
  refine le_score hP fun i=> ?_
  rw[Polynomial.coeff_map,zero_mul,sub_zero]
  exact hv.positive _
 have hhigh:score v μ (Polynomial.taylor t (P.map φ.toRingHom))≤0:=by
  have hi:(Polynomial.taylor t (P.map φ.toRingHom)).coeff 0≠0:=by
   rw[Polynomial.taylor_coeff_zero,hz]
   exact hQ
  have hcost:=v.le_cost μ hi
  rwa[Polynomial.taylor_coeff_zero,hz,hv.unit hQ hn,Nat.cast_zero,mul_zero,add_zero] at hcost
 have hp:0<gain v μ t f:=by
  rw[←gain_eq hμ]
  exact mul_pos hμ hpos
 obtain⟨g,hg⟩:=hf
 have hsum:gain v μ t (P.map φ.toRingHom)≤0:=sub_nonpos.mpr (hhigh.trans hlow)
 rw[hg] at hP hsum
 rw[gain_mul v μ t (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at hsum
 exact hsum.not_gt (add_pos_of_pos_of_nonneg hp
  (gain_nonneg (show Holds v t 0 by rw[←ht];exact hv.positive _) hμ.le (right_ne_zero_of_mul hP)))

theorem Local.clean_combined(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:¬ Affected E δ h a v μ z)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   (a:ℚ)<τ→1≤x/(μ*τ*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
 have h₂:=mul_pos ht ht
 by_cases hy':τ*τ≤y
 · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
 have h₃:=hv.sloped hz hh hu hs
 let A:= ⌈τ⌉₊
 have hA:τ≤(A:ℚ):=Nat.le_ceil _
 have hy₀:=(trial_sum hd hz hc hμ hu hh hl A hn₂).trans hyx
 have hx₀:=(collision_diagonal hz hμ hh hl hn₁).trans hxy
 have hsup:=supporting hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
  (by rw[gain_eq hμ,gain,add_sub_cancel];exact h₃)
 apply charge_joint hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
 rw[lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun f hf=> ?_
 have hg:=lift_nonneg hz hμ (good hh hf).1.ne_zero
 rcases hg.eq_or_lt with hz₀|hp
 · simp[←hz₀]
 have hpos:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) (copies h f)) hp.le
 rcases le_or_gt (copies h f) a with hba|hb
 · have hb':=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba:(copies h f:ℚ)≤a) ht.le
   have hq:=mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
    (Nat.cast_nonneg (α:=ℚ) (quota δ h A f)) hpos)
   linarith only[mul_le_mul_of_nonneg_right hb' hpos,hq]
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (by
   by_contra nh
   exact hm ⟨f,hf,hd₀,hb,nh,hp⟩))
 have hb':(copies h f:ℚ)≤τ:=by
  by_contra! hbig
  have hm':=(moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
  rw[Nat.cast_min] at hm'
  exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
   (ht.le.trans (le_min hA hbig.le))).trans hm')
 rw[quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
 have hq:=mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
 linarith only[mul_le_mul_of_nonneg_right hq hpos]

theorem Local.clean_auctionFacet(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:¬ Affected E δ h a v μ z)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*auctionWidth μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (auctionWidth_pos μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(auctionRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<copies h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (copies h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (copies h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (by
   by_contra nh
   exact hm ⟨f,hf,hd₀,hb',nh,hg⟩))
 have hm':=(moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(auctionRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=auction_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ)≤x/(μ*auctionWidth μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))

end Aster71.Gauge
end
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
theorem Setting.clean_combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₁.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(show I⊆I₁ from filter_subset ..).trans hsub
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₁.card:=
  card_filter_add_card_filter_not (s:=I₁) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*τ*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ₁,hne⟩:=mem_filter.mp hI
  have hZ:=hsub hZ₁
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.clean_combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   (hguard z hZ₁) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 rw[←hsplit,Nat.cast_add,shared,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)

theorem Setting.clean_auctionFacet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₁.card:ℚ)≤auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(show I⊆I₁ from filter_subset ..).trans hsub
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₁.card:=
  card_filter_add_card_filter_not (s:=I₁) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*auctionWidth μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hZ₁,hne⟩:=mem_filter.mp hI
  have hZ:=hsub hZ₁
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.clean_auctionFacet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   (hguard z hZ₁) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=auctionWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,auctionCost,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)


theorem Setting.mid_clean_auctionFacet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₁.card:ℚ)≤auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.clean_auctionFacet hf hd hi hz ha hs ht hh hp hl hμ hk₀ hk hτ hsub hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold auctionCost ticket
   ring
  _≤_:=sub_le_self _ (by positivity)

theorem Setting.mid_clean_combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hsub:I₁⊆I₀)
  (hguard:∀z∈I₁, ¬ Affected E δ h k (v₀ z) μ (algebraMap E Φ (ζ z)))
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₁.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.clean_combined hf hd hi hz ha hs ht hh hp hl hμ hk hτ hsub hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold shared ticket
   ring
  _≤_:=sub_le_self _ (by positivity)
end Aster71.Deck
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
private theorem quota_count_mid{a b c d:ℕ}
  (hx:47000000000≤d)
  (hs:1000/1003*(a:ℚ)≤1000000*(((d-47000000000:ℕ):ℚ)+18))
  (ht:1000000*((d:ℚ)+18)<1000/1003*(b:ℚ))
  (hc:c+a=b):47000000000000000<c:=by
 rw[Nat.cast_sub hx] at hs
 subst b
 rw[Nat.cast_add] at ht
 have hh:(47000000000000000:ℚ)<c:=by
  push_cast at hs
  linarith only[hs,ht]
 exact_mod_cast hh

private theorem quota_floor(a:ℕ):47000000000≤floorCash a:=by
 unfold floorCash
 split<;>decide

def BadLedger(φ:MvPolynomial Coord E →ₐ[E] Φ)(d₀:Derivation ℤ E E)
  (H:MvPolynomial Coord E)(J:K→ Coord→E)(I₀:Finset K)(ζ:K→E)
  (h:Polynomial Φ)(k:ℕ):Prop:=
 ∃(δ:Derivation ℤ Φ Φ) (μ:ℚ) (v:K→ Scale Φ) (B:Finset K),
  Follows φ H d₀ δ∧0<μ∧47000000000000000<B.card∧B⊆clearSet H J I₀ ∧
  ∀z∈B,Local (v z) φ.toRingHom (J z)∧Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))

theorem affectedSelect(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hpay:shared l k μ τ (price b u₁ a w) (price b u₁ (b-1) (u₁-2)) ≤
   1000000*((QuotaAffine.payment (Affine.lane χ) b u₁:ℚ)+18))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 let bad (z:K):=Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))
 let clean:=(clearSet H J I₀).filter fun z=> ¬bad z
 let badSet:=(clearSet H J I₀).filter bad
 have hsub:clean⊆clearSet H J I₀:=filter_subset ..
 have hsum:=hSet.mid_clean_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hsub (fun z hz=>(mem_filter.mp hz).2)
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 have hpart:badSet.card+clean.card=(clearSet H J I₀).card:=
  card_filter_add_card_filter_not (s:=clearSet H J I₀) bad
 refine⟨δ,μ,v,badSet,hd,hμ,?_,filter_subset ..,?_⟩
 · exact quota_count_mid ((quota_floor _).trans hx) (hsum.trans hpay) (Affine.mid_clear_price hh g hinc hx).1 hpart
 · intro z hz
   obtain⟨hz₀,hz₁⟩:=mem_filter.mp hz
   exact⟨hSet.points z hz₀,hz₁⟩

theorem affectedSelectF(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hpay:auctionCost l k μ τ (price b u₁ a w) (price b u₁ (b-1) (u₁-2)) ≤
   1000000*((QuotaAffine.payment (Affine.lane χ) b u₁:ℚ)+18))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_regular hh g hn hgate hp hr hφ hf
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 let bad (z:K):=Affected E δ h k (v z) μ (algebraMap E Φ (ζ z))
 let clean:=(clearSet H J I₀).filter fun z=> ¬bad z
 let badSet:=(clearSet H J I₀).filter bad
 have hsub:clean⊆clearSet H J I₀:=filter_subset ..
 have hsum:=hSet.mid_clean_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hsub (fun z hz=>(mem_filter.mp hz).2)
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 have hpart:badSet.card+clean.card=(clearSet H J I₀).card:=
  card_filter_add_card_filter_not (s:=clearSet H J I₀) bad
 refine⟨δ,μ,v,badSet,hd,hμ,?_,filter_subset ..,?_⟩
 · exact quota_count_mid ((quota_floor _).trans hx) (hsum.trans hpay) (Affine.mid_clear_price hh g hinc hx).1 hpart
 · intro z hz
   obtain⟨hz₀,hz₁⟩:=mem_filter.mp hz
   exact⟨hSet.points z hz₀,hz₁⟩


private theorem quota_lane(b u a w χ:ℕ):Affine.cost (Affine.lane χ) b u a w=price b u a w:=rfl

theorem rejectAffected(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:∃(k:ℕ)(y:ℚ),Banner.width H*n<12*(k+1)∧l/180≤k∧y<r+1 ∧
    (QuotaAffine.Offer (Affine.lane χ) b u₁ a w l e k y ∨
    QuotaAffine.OfferF (Affine.lane χ) b u₁ a w l e k y))
  (hd:d≤1091)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  ∃k:ℕ,Banner.width H*n<12*(k+1)∧l/180≤k ∧
   BadLedger φ g.d H J I₀ (fun z=>lifted E (ρ z)) h k:=by
 obtain⟨k,y,hu,hstep,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk
   rw[quota_lane,quota_lane] at hpay
   refine affectedSelect (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hpay ?_
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine⟨k,hu,hstep,?_⟩
   have hpay:=hcost.tollReduced hp page.bound hμ hk₀ hk
   rw[quota_lane,quota_lane] at hpay
   refine affectedSelectF (χ:=χ) hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hpay ?_
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
