import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Structural107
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
namespace Aster71.Swell.JetAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{θ x y z x' y' z' R R':ℚ}


def cutTest(c m n t x y z r:ℕ):=
 decide (2118*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/2118):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:2118*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]

structure Offer(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:2118*k<y
 cap:y≤2118*l
 gain:Cut (Affine.fuel σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (2118*Affine.both σ b u a w l*47234) y (y-2118*k) y (y/2118)
 bend:Cut (Affine.fuel σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (2118*Affine.both σ b u a w l*hazard u) y (y-2118*k) e (y/2118)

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
 have hY:blend θ (y/2118) (y'/2118)=blend θ y y'/2118:=by unfold blend;ring
 have hD:blend θ (y-2118*x) (y'-2118*x')=blend θ y y'-2118*blend θ x x':=by unfold blend;ring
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

end Aster71.Swell.JetAffine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.JetAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{μ τ κ y:ℚ}

def nodeTest(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (2118*k<y∧y≤2118*l) &&
  cutTest (Affine.fuel σ b u) (2118*(m+n)) n (2118*m*47234) y (y-2118*k) y y &&
  cutTest (Affine.fuel σ b u) (2118*(m+n)) n (2118*m*hazard u) y (y-2118*k) e y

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
  (hc:Cut c (2118*(m+n)) n (2118*m*47234) y (y-2118*k) y (y/2118))
  (hd:Cut c (2118*(m+n)) n (2118*m*t) y (y-2118*k) e (y/2118)):
  Affine.Slash c m n k (2118/max 47234 ((t:ℚ)*y/e)) (y/2118):=by
 unfold Cut at hc hd
 have hpay:(((2118*(m+n):ℕ):ℚ))/(y*(y/2118))=((m:ℚ)+n)/((y/2118)*(y/2118)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Affine.Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/2118-k=(y-2118*k)/2118:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-2118*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-2118*k=0
   · simp[hz]
   · push_cast
     field_simp

theorem Offer.slope(he:0<e)(h:Offer σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧2118=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.Slash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,2118/κ,y/2118,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

end Aster71.Swell.JetAffine
end
end

noncomputable section
namespace Aster71.Swell.JetAffine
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

end Aster71.Swell.JetAffine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.JetAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(11*2118*t/((20*y+42*2118*x)*z)+(2118/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Turn c m n t x y z R)(h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (20*y+42*2118*x) (20*y'+42*2118*x') =
   20*blend θ y y'+42*2118*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<20*y+42*2118*x by positivity)
  (show 0<20*y'+42*2118*x' by positivity) hz hz' (show(0:ℚ)≤11*2118*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(2118/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound(hi:0< i)(he:0<e)(hj:2118*i<j)
  (h:cutTest c (2118*(m+n)) n (21*2118*t*j) j (j-2118*i) ((20*j+22*2118*i)*e) j=true):
  Turn c m n t i (j-2118*i) e (j/2118):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(20*j+22*2118*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(2118:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((2118:ℚ)*(m+n))/(j*(j/2118))=((m:ℚ)+n)/((j/2118)*(j/2118)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(20:ℚ)*(j-2118*i)+42*2118*i=20*j+22*2118*i by ring]
 field_simp
<;>ring

structure OfferF(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:2118*k<y
 cap:y≤2118*l
 gain:Cut (Affine.fuel σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (21*2118*Affine.both σ b u a w l*47234) y (y-2118*k) (20*y+22*2118*k) (y/2118)
 bend:Turn (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l)
  (Affine.both σ b u a w l*hazard u) k (y-2118*k) e (y/2118)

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
 have hY:blend θ (y/2118) (y'/2118)=blend θ y y'/2118:=by unfold blend;ring
 have hD:blend θ (y-2118*x) (y'-2118*x')=blend θ y y'-2118*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (20*y+22*2118*x) (20*y'+22*2118*x')=
     20*blend θ y y'+22*2118*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<20*y+22*2118*x by positivity) (show 0<20*y'+22*2118*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr


def nodeTestF(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (0<k∧2118*k<y∧y≤2118*l) &&
  cutTest (Affine.fuel σ b u) (2118*(m+n)) n (21*2118*m*47234) y (y-2118*k) (20*y+22*2118*k) y &&
  cutTest (Affine.fuel σ b u) (2118*(m+n)) n (21*2118*(m*hazard u)*y) y (y-2118*k) ((20*y+22*2118*k)*e) y

theorem node_soundF(he:0<e)(h:nodeTestF σ b u a w l e k j=true):
  OfferF σ b u a w l e k j:=by
 simp only[nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<20*j+22*2118*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

theorem slashF (hk:(0:ℚ)<k) (hp:2118*k<y) (he:0<e)
  (hc:Cut c (2118*(m+n)) n (21*2118*m*47234) y (y-2118*k) (20*y+22*2118*k) (y/2118))
  (hd:Turn c m n (m*t) (k:ℚ) (y-2118*k) e (y/2118)) :
  Affine.AuctionSlash c m n k (2118/max 47234 ((t:ℚ)*y/e)) (y/2118):=by
 unfold Cut at hc
 have hpay:(((2118*(m+n):ℕ):ℚ))/(y*(y/2118))=((m:ℚ)+n)/((y/2118)*(y/2118)):=by
  push_cast
  ring
 rw [hpay] at hc
 unfold Turn at hd
 unfold Affine.AuctionSlash
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/2118-k=(y-2118*k)/2118:=by ring
 have hsmall:(2118:ℚ)/max 47234 ((t:ℚ)*y/e)≤1/22:=by
  have hm:(47234:ℚ)≤ max 47234 ((t:ℚ)*y/e):=le_max_left ..
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only [hm]
 rw [show (20:ℚ)*(y-2118*k)+42*2118*k=20*y+22*2118*k by ring] at hd
 have ht:(k:ℚ)<y/2118:=by linarith only [hp]
 have hh':=Gauge.auctionJetWidth_le hsmall ht.le
 have hw:0<Gauge.auctionJetWidth (y/2118) k:=by unfold Gauge.auctionJetWidth; positivity
 have hc':((m:ℚ)+n)/((y/2118)*(y/2118))+n/(y/2118)+
   m/((2118/max 47234 ((t:ℚ)*y/e))*Gauge.auctionJetWidth (y/2118) k*(y/2118-k))<c:=by
  rw [Gauge.auctionJetWidth,hR,max_def]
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
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧2118=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.AuctionSlash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,2118/κ,y/2118,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]


end Aster71.Swell.JetAffine
end

noncomputable section
namespace Aster71.Swell.JetAffine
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

end Aster71.Swell.JetAffine
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.JetAffine
open Finset Banner
open scoped Classical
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

end Aster71.Swell.JetAffine
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
set_option maxHeartbeats 3200000
def Sheet.jetLinearPage(s:Sheet)(k:Info):=
 JetAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.jetLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.jetLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.jetSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 JetAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.jetTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.quad k g else if k.family=1 then s.jetLine k g else s.jetSimple k g

end Aster71.Step14
end
set_option maxHeartbeats 2600000

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.jetCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.jetTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.tallBasic (k.tallFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def JetCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.jetCheck k g x=true

def jetScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.jetCheck k g x && jetScan k g (x.upper+1) j rest

theorem jetScanned{xs:List (Sheet×Window)}(hx:jetScan k g i j xs=true):
  JetCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[jetScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[jetScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem JetCovered.join(ha:JetCovered k g i j)(hb:JetCovered k g j l):JetCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

theorem Sheet.jetTerms(hc:s.jetCheck k g x=true):
  s.jetTest k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (x.tallBasic (k.tallFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[jetCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
section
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def JetAffine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (JetAffine.Offer (Affine.lane χ) b u a w l e k y∨JetAffine.OfferF (Affine.lane χ) b u a w l e k y)

def JetAffine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (JetAffine.Offer (Affine.lane χ) b u a 0 l e k y∨JetAffine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem JetAffine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:JetAffine.lineChain χ b u a w l e 0 i xs=true):
  JetAffine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=JetAffine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

theorem rejectMJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:Banner.widthLin H=3)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.MixedLin χ b u₁ z₀ 0 l e n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectPairJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:DoubleCut.spanIndex 2 H=4)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.MixedPair χ b u₁ z₀ 0 l e n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectPairExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hW hu ?_)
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
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectPairFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectSJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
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
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
section
theorem n0ay(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:mid_cost 250219999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSpare14 hb ht))

theorem JetTrace.plain14{gap p:ℕ}(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.jetCheck (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.jetTerms hc
 let f:=data14 H r 0 gap p
 change sheet.jetSimple f j=true at htest
 rw[Aster71.Step14.Sheet.jetSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.tallBasic (f.tallFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.tallBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 obtain⟨f₁,f₂,hFit⟩:=Jet.exists_fits τ.clean
 have hqD:D.natDegree<2130706433:=τ.tight.trans_lt (by decide)
 have htime:D.natDegree+D.roots.toFinset.card≤2118:=τ.toll
 have hpay:=Bevel.Window.tallLicensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:mid_cost 250219999999999998<(hits fam jets H).card:=by
    have h:mid_cost (Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H))<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact n0ay g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ (z:=sheet.z) (q₀:=sheet.p) (w:=sheet.w)
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hV
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (JetAffine.simpleOffer he hq hn hchain)
    htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hcase;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=Bevel.jet_full_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ (z:=sheet.z) (q₀:=sheet.p) (w:=sheet.w)
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
  hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hV
 exact rejectSJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (JetAffine.simpleOffer he hq hn hchain)
  htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hcase;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
end
section
theorem JetTrace.lin14{gap parity:ℕ}(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hpair:Bevel.topPair H=r)(hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 1 gap parity))
  (hE:parity=1→H.totalDegree≤13∧summit H%2=0)
  (hO:parity=2→H.totalDegree≤13∧summit H%2=1)
  (hc:sheet.jetCheck (data14 H r 1 gap parity) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 1 gap parity
 have htop:Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans ht
 have hz:Clipped.endWeight (toE H)=1:=le_antisymm htop (mixedIndex14 hmix).1
 have hz':Clipped.endWeight H=1:=(Clipped.base_top (E:=E) _).symm.trans hz
 obtain⟨htest,hcut,hpad,hwin⟩:=Aster71.Step14.Sheet.jetTerms hc
 change sheet.jetLine f j=true at htest
 rw[Aster71.Step14.Sheet.jetLine,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩:=htest
 obtain⟨page,permit,hchain⟩:=JetAffine.linearPage_basic hpage
 have hwin':x.tallBasic (f.tallFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.tallBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (fun _=>hpair) (fun _=>⟨hu,ht⟩) (by intro h;cases h) hE hO hμ
 obtain⟨f₁,f₂,hFit⟩:=Jet.exists_fits τ.clean
 have hqD:D.natDegree<2130706433:=τ.tight.trans_lt (by decide)
 have htime:D.natDegree+D.roots.toFinset.card≤2118:=τ.toll
 have hpay:=Bevel.Window.tallLicensed hguard hr hdue
 have ht₀:Clipped.endWeight H≤sheet.tip f ∧
   (Clipped.endWeight H=sheet.tip f∨sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
   Bevel.topPair H≤sheet.edge f ∧
   (Bevel.topPair H=sheet.edge f∨sheet.w-Raw.index H≤sheet.p-sheet.edge f):=by
  unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
  by_cases he:sheet.z=sheet.w
  · rw[if_pos he,if_pos he,he,hpad he]
    exact⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
  rw[if_neg he,if_neg he]
  exact⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
 obtain⟨ht₀,hz₀,hp₀,hp₁⟩:=ht₀
 have allowed (d:ℕ) (hd:d≤x.trim):
   SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
  exact⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
   plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
 have hp':Bevel.topPair (toE H)=r:=(SlopeTrim.base_pair _).trans hpair
 have hs':Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
 have hi':idx (toE H)=6:=(base_index _).trans hu
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 obtain⟨table⟩:=g.table
 have hpage':Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  hu.symm ▸ page
 have hpermit:LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt:=hu.symm ▸ permit
 by_cases hzero:sheet.cut=0
 · rw[if_pos hzero] at hrest
   rw[Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
   have hA:SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H):=
    allowed 0 (Nat.zero_le _)
   have hand:=SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
    (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
   have charge:=Nodes.double_bound hand (by decide:0<9) hrest.2
   obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9)
    hμ IRSProfile.card_index hpay hφ plan charge
   rw[hoff] at hV
   have ho:JetAffine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
     (sheet.fast.cost 5 9 n):=by
    rw[hu]
    have hk:3*n/4≤6*sheet.w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
    obtain⟨s,y,hs,hy,hO⟩:=JetAffine.line_march page.positive hk hchain
    rw[Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
    exact⟨s,y,by omega,hy,hO⟩
   exact rejectMJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
    htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hu;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
 rw[if_neg hzero] at hrest
 simp only[Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
 obtain⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
 have hA:=allowed sheet.cut hcut
 rw[hz₂,hp₂] at hA
 have hp₂':Bevel.topPair (toE H)=2:=hp'.trans hr₂
 have hand:=SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
  hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
 have charge:=Nodes.bound hand (by decide:0<6) hnodes
 let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
 have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
   (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t≤ sheet.c:=by
  unfold A
  rw[hz₂,hp₂]
  exact charge
 obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ ht₀ hz₀ hp₀ hp₁ hs
  (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6)
  hμ IRSProfile.card_index hpay hφ plan charge'
 rw[hoff] at hV
 rw[hz₂,hp₂] at hroof
 have ho:JetAffine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
   (sheet.fast.cost 6 6 n):=by
  rw[hu]
  have hk:6*n/(6*radius 6)≤6*sheet.w/(6*radius 6):=
   Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
  obtain⟨s,y,hs,hy,hO⟩:=JetAffine.line_march page.positive hk hchain
  rw[show 6*radius 6=6 by decide] at hs
  exact⟨s,y,by omega,hy,hO⟩
 have hW:DoubleCut.spanIndex 2 (toE H)=4:=(SlopeTrim.span_two _).trans (by rw[hp₂'])
 exact rejectPairJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
  htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hu;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
end
end
end Aster71.Swell
end
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive JetReady14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.JetCovered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.JetCovered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.JetCovered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.JetCovered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.JetCovered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.JetCovered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.JetCovered ⟨b,u,r,t,2,2⟩ g i j)

theorem JetReady14.get(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (h:JetReady14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,MidMeans ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.JetCovered (data14 H r t gap parity) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,MidMeans ρ fam E H (data14 H r t gap p):=by
  by_cases hg:twoSpare14 ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised,fun _=>hg⟩⟩
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,MidMeans.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:summit H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄

theorem JetTrace.routeLin14(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:JetReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 v i j):False:=by
 obtain⟨gap,p,hm,hE,hO,_,hc⟩:=hc.get g hh
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.lin14 g hh hd hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂

inductive PlainJetReady14(b u g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.JetCovered ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.JetCovered ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:Aster71.Step14.JetCovered ⟨b,u,3,0,2,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→ Aster71.Step14.JetCovered ⟨b,u,3,0,0,d⟩ g i j)

theorem JetTrace.routePlain14(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:PlainJetReady14 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:MidMeans ρ fam E H (data14 H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
   (cv:Aster71.Step14.JetCovered (data14 H 3 0 gap p) v i j):False:=by
  obtain⟨sheet,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.plain14 g hh hd hgate hcase ht hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (MidMeans.standard hh rfl) (Or.inl rfl) (by omega) cv
 | pair h₁ h₂=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=topSlope H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':Contact.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>Contact.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[slope_eq] at ht'
   rw[Contact.ord_eq] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (MidMeans.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end Aster71.Swell
end
end
