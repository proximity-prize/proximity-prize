import ProximityPrize.SubmissionLower.PeakVariableHalt7114
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Use the same upper height U in both the fee curve and the interpolation
trapezoid. This reduces the charge for a trace shorter than 980. -/
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{U:ℕ} [NeZero U]

variable{θ x y z x' y' z' R R':ℚ}
def localCutTest(U c m n t x y z r:ℕ):=
 decide (U*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem local_cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:localCutTest U c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 simp only[localCutTest,decide_eq_true_eq] at h
 have he:U*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]

structure LocalOffer(U b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:U*k<y
 cap:y≤U*l
 gain:Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
  (U*both b u a w l*47234) y (y-U*k) y (y/U)
 bend:Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
  (U*both b u a w l*hazard u) y (y-U*k) e (y/U)

theorem LocalOffer.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:LocalOffer U b u a w l e x y)(h₁:LocalOffer U b u a w l e x' y'):
  LocalOffer U b u a w l e (blend θ x x') (blend θ y y'):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=lt_of_le_of_lt (by positivity) hy
 have hp':0<y':=by exact lt_of_le_of_lt (by positivity) hy'
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/U) (y'/U)=blend θ y y'/U:=by unfold blend;ring
 have hD:blend θ (y-U*x) (y'-U*x')=blend θ y y'-U*blend θ x x':=by unfold blend;ring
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

def localNodeTest(U b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (U*k<y∧y≤U*l) &&
  localCutTest U (cash b u) (U*(m+n)) n (U*m*47234) y (y-U*k) y y &&
  localCutTest U (cash b u) (U*(m+n)) n (U*m*hazard u) y (y-U*k) e y

theorem local_node_sound(he:0<e)(h:localNodeTest U b u a w l e k j=true):
  LocalOffer U b u a w l e k j:=by
 simp only[localNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=local_cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=local_cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem local_slash(hp:0<y)(he:0<e)
  (hc:Cut c (U*(m+n)) n (U*m*47234) y (y-U*k) y (y/U))
  (hd:Cut c (U*(m+n)) n (U*m*t) y (y-U*k) e (y/U)):
  Slash c m n k ((U:ℚ)/max 47234 ((t:ℚ)*y/e)) (y/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 unfold Cut at hc hd
 have hpay:(((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)):=by
  push_cast
  field_simp<;>ring
 rw[hpay] at hc hd
 unfold Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/U-k=(y-U*k)/U:=by field_simp
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-U*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-U*k=0
   · simp[hz]
   · push_cast
     field_simp

theorem LocalOffer.slope(he:0<e)(h:LocalOffer U b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧U=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Slash (cash b u) (both b u a w l) (drift b u l) k μ τ:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,U/κ,y/U,hk,by positivity,by rw[lt_div_iff₀ (by positivity)];simpa only[mul_comm] using h₀,by rw[div_le_iff₀ (by positivity)];simpa only[mul_comm] using h₁,
  ?_,?_,?_,local_slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

def LocalSuitable(U b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧LocalOffer U b u a w l e k y

def LocalTurn(U c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*U*t/((38*y+78*U*x)*z)+(U/2:ℚ)*t/(y*z))<c

theorem LocalTurn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:LocalTurn U c m n t x y z R)(h₁:LocalTurn U c m n t x' y' z' R'):
  LocalTurn U c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*U*x) (38*y'+78*U*x') =
   38*blend θ y y'+78*U*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*U*x by positivity)
  (show 0<38*y'+78*U*x' by positivity) hz hz' (show(0:ℚ)≤20*U*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(U/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem local_turn_sound(hi:0< i)(he:0<e)(hj:U*i<j)
  (h:localCutTest U c (U*(m+n)) n (39*U*t*j) j (j-U*i) ((38*j+40*U*i)*e) j=true):
  LocalTurn U c m n t i (j-U*i) e (j/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have hs:=local_cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*U*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(U:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold LocalTurn
 have hsize:0<(38:ℚ)*j+40*U*i:=by positivity
 rw[show((U:ℚ)*(m+n))/(j*(j/U))=((m:ℚ)+n)/((j/U)*(j/U)) by field_simp<;>ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-U*i)+78*U*i=38*j+40*U*i by ring]
 field_simp
<;>ring

structure LocalOfferF(U b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:U*k<y
 cap:y≤U*l
 gain:Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
  (39*U*both b u a w l*47234) y (y-U*k) (38*y+40*U*k) (y/U)
 bend:LocalTurn U (cash b u) (both b u a w l) (drift b u l)
  (both b u a w l*hazard u) k (y-U*k) e (y/U)

theorem LocalOfferF.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:LocalOfferF U b u a w l e x y)(h₁:LocalOfferF U b u a w l e x' y'):
  LocalOfferF U b u a w l e (blend θ x x') (blend θ y y'):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=lt_of_le_of_lt (by positivity) hy
 have hp':0<y':=by exact lt_of_le_of_lt (by positivity) hy'
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/U) (y'/U)=blend θ y y'/U:=by unfold blend;ring
 have hD:blend θ (y-U*x) (y'-U*x')=blend θ y y'-U*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*U*x) (38*y'+40*U*x')=
     38*blend θ y y'+40*U*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*U*x by positivity) (show 0<38*y'+40*U*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=LocalTurn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr


def localNodeTestF(U b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (0<k∧U*k<y∧y≤U*l) &&
  localCutTest U (cash b u) (U*(m+n)) n (39*U*m*47234) y (y-U*k) (38*y+40*U*k) y &&
  localCutTest U (cash b u) (U*(m+n)) n (39*U*(m*hazard u)*y) y (y-U*k) ((38*y+40*U*k)*e) y

theorem local_node_soundF(he:0<e)(h:localNodeTestF U b u a w l e k j=true):
  LocalOfferF U b u a w l e k j:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 simp only[localNodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=local_cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*U*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,local_turn_sound hk he ha h₁⟩

theorem local_slashF (hu:U≤980) (hk:(0:ℚ)<k) (hp:U*k<y) (he:0<e)
  (hc:Cut c (U*(m+n)) n (39*U*m*47234) y (y-U*k) (38*y+40*U*k) (y/U))
  (hd:LocalTurn U c m n (m*t) (k:ℚ) (y-U*k) e (y/U)) :
  SlashF c m n k ((U:ℚ)/max 47234 ((t:ℚ)*y/e)) (y/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 unfold Cut at hc
 have hpay:(((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)):=by
  push_cast
  field_simp <;> ring
 rw [hpay] at hc
 unfold LocalTurn at hd
 unfold SlashF
 have hh:0<y:=lt_of_le_of_lt (by positivity) hp
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/U-k=(y-U*k)/U:=by field_simp
 have hsmall:(U:ℚ)/max 47234 ((t:ℚ)*y/e)≤1/46:=by
  have hm:(47234:ℚ)≤ max 47234 ((t:ℚ)*y/e):=le_max_left ..
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only [hm,show (U:ℚ)≤980 by exact_mod_cast hu]
 rw [show (38:ℚ)*(y-U*k)+78*U*k=38*y+40*U*k by ring] at hd
 rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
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

theorem LocalOfferF.slope(hu:U≤980)(he:0<e)(h:LocalOfferF U b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧U=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,U/κ,y/U,hk,by positivity,by rw[lt_div_iff₀ (by positivity)];simpa only[mul_comm] using h₀,by rw[div_le_iff₀ (by positivity)];simpa only[mul_comm] using h₁,
  ?_,?_,?_,local_slashF hu h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]


def LocalSuitableF(U b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧LocalOfferF U b u a w l e k y


section
variable{x y:ℕ}{xs:List Node}
theorem LocalOffer.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:LocalOffer U b u a w l e i x)(h₁:LocalOffer U b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   LocalOffer U b u a w l e s z:=by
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
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOffer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

theorem LocalOfferF.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:LocalOfferF U b u a w l e i x)(h₁:LocalOfferF U b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   LocalOfferF U b u a w l e s z:=by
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
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

def localPairTest(U b u a w l e i x j y:ℕ):=
 (localNodeTest U b u a w l e i x && localNodeTest U b u a w l e j y) ||
 (localNodeTestF U b u a w l e i x && localNodeTestF U b u a w l e j y)

def localChainMix(U b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (localNodeTest U b u a w l e i x || localNodeTestF U b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && localPairTest U b u a w l e i x j y &&
   localChainMix U b u a w l e j y xs

theorem local_march_mix(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:localChainMix U b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (LocalOffer U b u a w l e s z∨LocalOfferF U b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[localChainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (local_node_sound he) (local_node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[localChainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[localPairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=LocalOffer.segment he hi hx hkj (local_node_sound he h₀.1) (local_node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=LocalOfferF.segment he hi hx hkj (local_node_soundF he h₁.1) (local_node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh

def LocalMixed(U b u a w l e q t r:ℕ):=
 LocalSuitable U b u a w l e q t r∨LocalSuitableF U b u a w l e q t r

theorem local_bdr_mix(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:localChainMix U b u a w l e i x xs=true):
  LocalMixed U b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=local_march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)

def localPageMix(U b u a w l e i x:ℕ)(xs:List Node):=
 decide (floorCash u≤cash b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && localChainMix U b u a w l e i x xs

open Banner
theorem local_page_basic(h:localPageMix U b u a w l e i x xs=true):
  Basics b u a w l e∧localChainMix U b u a w l e i x xs=true:=by
 rw[localPageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure LocalCard(U b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,LocalMixed U b u a w l e q t (r t)

theorem local_card(h:localPageMix U b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  LocalCard U b u a w l e c:=by
 obtain⟨ha,hc⟩:=local_page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>local_bdr_mix ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv

theorem localPlainCard(hp:localPageMix U b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→ quickCheck a w b u q i x c xs=true):
  LocalCard U b u a w l e c:=by
 have hp':=hp
 simp only[localPageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine local_card hp ?_
 intro q hq hk
 refine quickBound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩

end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T V W A B:Submodule E Φ}{f g h:Polynomial Φ}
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

variable{U:ℕ} [NeZero U]

theorem local_rejectB(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:LocalMixed U b u₁ a w l e (Banner.width H) n r)
  (hd:d≤U)(hlim:U≤980)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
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
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hlim page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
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
noncomputable section
namespace Aster71.Bevel
open Swell
variable{M b u h:ℕ}
def LocalPlan(M b u:ℕ):=
 ∃a w l d c,LocalCard M b u a w l d c ∧
  ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178305+1) 0 u

def LocalAt(M b u h:ℕ):= ∀L g,(131071+h)*b≤L→ L≤(b+u)*178305→ g≤u →
  ∃a w l d c,LocalCard M b u a w l d c∧FundsB b u a w w w u u l d c g L h

theorem LocalPlan.apply(p:LocalPlan M b u)(hm:M≤980)(hh:h≤M):LocalAt M b u h:=by
 obtain⟨a,w,l,d,c,hc,hp⟩:=p
 intro L g hd hl hg
 exact⟨a,w,l,d,c,hc,hp h L g hm hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩

end Aster71.Bevel
end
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

theorem Trace.haltLocal{U:ℕ} [NeZero U](hlim:U≤980)(ht:D.natDegree≤U)(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:LocalAt U H.totalDegree (Raw.index H) D.natDegree):False:=by
 let d:=131071+D.natDegree
 have hd:d≤132051:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178305:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp (altitude d H) (topSlope H-H.totalDegree)
   (altitude_degree d hh.prime.ne_zero) hL (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact local_rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) ht hlim he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end
namespace Aster71.Bevel
set_option autoImplicit false
open Swell
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
section
section
private def n2V9:List Node:=unpackNodes 1 0 7 17 64 1 3580664 0x845ae3824d63323e264dec3c7defe361dace19c3147932e376ae631641925dce507155e342a5bb2cf1286b8563676de201078065476361fa63254aa639443c5b046345514e120894538fe34fa6630eae923cef50477663282a3a1b05a83ecbe33a4b631608271549a714892713c7a71303a7123ea711782710afa70fe6270f1ba70e4ea70d81a70cb2270be2a70b11270a3f27096c2708982707c2a705daa700002700002700002700002700002700002700002725f62725bea7249726 (unpackNodes 18 13095 8 18 42 3602 5018848 0x33f4fdfce8537b386cdecdaab7b34cedecd9cb7f30b7decb9ef7b2c18deca63b7b26d6dec9dfb7f20cfdec75eb7b19e5dec58337b1561dfc35a77b0894dec0d6f7afdb2debde377af434dfba6477ae1a2deb63d77acf79deb20e37eb99bdeab4337a9f38dea3fef792b16673b7154c0000002d22d00e45c521c090a43d98173751148d6d251 ([]))
private theorem n0oU:Card 15 5 61000 28822 475452 956 153413188635082001306:=by
 have hp:pageMix 15 5 61000 28822 475452 956 0 3580185 n2V9=true:=by decide+kernel
 refine plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange0:=ShortCoverage 620 15 5 61000 28822 28822 28822 5 5 475452 956 153413188635082001306
private theorem n1Oy:pageRange0 1966065 3566101 0 0:=
 shortAgree (xs:=ticketRows 60985 956 60 14 0 9 0x4e1a0af30cf05011b2003b66a145221f73ef15255fec18113389735bcde3a2393b65819941fb0ad0662a9d005ef92546518c2f2dd09968e9be6dbf9a47d8560402b3d6a6be9acdda1a1d225f285228aa3b73059b8b61858f3c7cc65a621597b398c3b7b9f2447e8c7b23e09088557ce5df757da9b3092219fc7) Kq
private theorem n1Oz:pageRange0 1966065 3502048 1 1:=
 shortAgree (xs:=ticketRows 60985 956 60 14 0 9 0x4b9a0425c390f64a36400b56fdf5019f0869ba1c4fa89822327a7456c9dcecc24a1b6ad9831af9e075d59cad49c5754404f430ad0ad864a5b91ea325e3c2ec83daa77a9698da7cb2d8fbf920244fa7eec77795986b2561ee1dfa064a5adfe7d218918453ce22a6bc79a36d358aad7b8a6505519deb891216c82) Kq
private theorem n1OB:pageRange0 3502048 3566101 1 1:=
 shortAgree (xs:=[⟨64223,956,3566100,588767938753639097,5034⟩]) Kq
private theorem n1OC:pageRange0 1966065 3452978 2 2:=
 shortAgree (xs:=ticketRows 60985 956 59 14 0 9 0x22dfff8c7400a974ff014b4b03147d3d7ec697cf478a304563a788a4a76162ef6a5a7e830c8bbdd5d59ce36889e0983f268219632142f93b5405016a5bd0a05529d0f968df4a27124654845889f4f0e10e98654b42605e083d618a94d0e5f8dc392a719d54a1b43c5191c0c6d1791e4b5feaf199c8fa112c9) Kq
private theorem n1OD:pageRange0 3452978 3566101 2 2:=
 shortAgree (xs:=[⟨64365,963,3566100,588879632034117483,4415⟩]) Kq
private theorem n1OE:pageRange0 1966065 3386529 3 3:=
 shortAgree (xs:=ticketRows 60985 956 59 14 0 9 0x1c97f8613d857eda78011b3aca03d6fc9924b609ab71083f61a0668d3744ec3453a460910bcb7cf193aedfd438474b9e3c82015b04baca7ae1307233e5b6945228cd6864ab3d1297fe1bc92e0cc4d06eee6e63b0a31aeda177c1ec90c2a619fc0c3a257ecbad3e3ad12a68cc9174e5be5783fb2fc8d2078f9) Kq
private theorem n1OF:pageRange0 3386529 3566101 3 3:=
 shortAgree (xs:=[⟨64365,963,3566100,588934553779892457,3379⟩]) Kq
private theorem n1OG:pageRange0 1966065 3262279 4 4:=
 shortAgree (xs:=ticketRows 60985 956 59 14 0 9 0x137febb18068f9ea1f822b1c7462d2bb0348d7d0dcc678635dd5b268d71a4cd8728ae00210ab15ea8f8fda840ed0aa684e82a54e23da551a46efac9365e4544da76a3b594f2c743f2d8402098c54aa5cae956200272d435225a1e08cee3e59ebd7c165a188f5d63910afda60f771a662d183f50b08a2005a0) Kq
private theorem n1OH:pageRange0 3262279 3566101 4 4:=
 shortAgree (xs:=ticketRows 60985 956 60 12 0 2 0x85e82c64fa9716bbc700ed9a85226dff446cf9b7d967c1434a3b3) Kq
private theorem n1OI:pageRange0 1966065 3426180 5 5:=
 shortAgree (xs:=ticketRows 60985 956 59 14 0 9 0x1fcb17dd29fcff84133447830003d23df0fae8ecbd84362d62c00075623d02c1d6e270c2ba3aa4000e1ffb264df3a19a20d5fdbd0001b289effe9008b4c53a96a7d0003463997bc7714bf0cf4e44fe00064c0245b550d285184936a042d0c2a0aa2d4008b363b5169b3709178b299f8e3dccd888a105f8) Kq
private theorem n1OA:pageRange0 3426180 3566101 5 5:=
 shortAgree (xs:=[⟨64365,963,3566100,588960297966567027,0⟩]) Kq
theorem n4SQ:ShortPlan 620 15 5:=⟨61000,28822,475452,956,153413188635082001306,n0oU,((n1Oy.stack ((n1Oz.join n1OB).stack (n1OC.join n1OD))).stack ((n1OE.join n1OF).stack ((n1OG.join n1OH).stack (n1OI.join n1OA))))⟩
end
section
private def n2Wi:List Node:=unpackNodes 1 0 9 18 64 1 5476236 0x93da251c03d715bc757690e3e54493992ecd43bb58ba97722a309317bbcb2af72bb32a9cdf43b812d4c15dda8b5cbb00372009f6a6ed378bdd8f3514a2d876e194226eee549ca872b425c54f176859d6ec337f1259b8896bd51376466b9be5c74a59b941bb33cfd7627c192c4cad25494a94a91fbe9522bfd2a4293a5000e000101f4951ef552a3b4da54714b4a8d7ca95199b12a306ea545b3d4a8ab1095141192c24f1254438b4a000de000f8112a1bffa5431ee4a857a0950969d2a016f25400004a8000095000012a0000254b5734a9655694 (unpackNodes 1 518 10 20 44 13132 9800316 0x216be3848594de12154a383855a6e12145238385184e1213cfb8484a73e0e128db8484513e0e111c38483ee3e0e0f71b8483a0ce120cec783831abe120aa7f83827d0e12088e784819d0e0e055cb8480bd6e0e01853847faeee0dfcd8b847e87ee11f6893837cedbe11ef607837aeaee11e653b83785b5e10ee745c2315d45dc26504492739a4b0c270d761cd3537c4d47896300a85dcbd9f97500000000bc84976 ([]))
private theorem n0o3:LocalCard 620 2 6 122000 45029 407796 1686 1149869202775538838460:=by
 have hp:localPageMix 620 2 6 122000 45029 407796 1686 0 5475930 n2Wi=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange11:=ShortCoverage 620 2 6 122000 45029 45029 45029 6 6 407796 1686 1149869202775538838460
private theorem n1QN:pageRange11 262142 699394 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 5 0xa373662988948ce1508aac01a2b41dcd3a1927617c8a72efa046739dea0cd9c57c09c7b99d116548167707e17b08e37299614648c6c9ed59a807d5aa) Kq
private theorem n1QO:pageRange11 699394 845492 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 5 0xab70ed56d228a269540ce6b3aaff8463a3fce551540cc792a9173329b90fe66d530c40ada7582da6be00f961528bc429a551761f23796561518b32e5) Kq
private theorem n1QQ:pageRange11 845492 951748 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 4 0xb130417ed388e6112c0e85c3afcf982830d72dc52b0e232fae70aa6cebd277ad2a8dc09bacb924d0a8f53bb1298d4416) Kq
private theorem n1QR:pageRange11 951748 1028785 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 4 0xb56c29abd83ba1f5048fb2b0b5370cc673bf12452e0fa31fb3f6cbc26d03f8ad2d8f4aebb26cf5bbe399f88d2c8eddf7) Kq
private theorem n1QS:pageRange11 1028785 1101029 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 4 0xb9522c239bf492a10710cce4b85149c33b861361069084d0b774afbd2da64bf10610468eb646758f74ccfbd1050ff0f3) Kq
private theorem n1QT:pageRange11 1101029 1179389 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 5 0xbd9decf3ca8ff5e50991fefcbd49c2ce1a6e90e90991e7cdbc1bceca303e22c50891942abb402a3c44236e31081156ffba468cf0d1957d4107911182) Kq
private theorem n1QU:pageRange11 1179389 1217723 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 3 0xbfb51ac49c7b9110e29294babf473bd5973caec4e2927593be9ad7be91043b750a9244b7) Kq
private theorem n1QV:pageRange11 1217723 1277052 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 4 0xc2e8f0d63b2d6a98e5137c7bc221acd4f4cd6514e4934434c16e509570b91bb8e41311dcc07b103db88f17ece392ccc9) Kq
private theorem n1QW:pageRange11 1277052 1342832 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 5 0xc68341488de7c400e7947d6fc5e0977e8bfdc590e714504ec527fec79389dec4e6941cf6c4720cfe73bbbd48e613ea7bc3a8a58b08a4fd60e593b1fe) Kq
private theorem n1QX:pageRange11 1342832 1378311 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 3 0xc8787dafa5f049d8e9150806c80ea6a389929464e894eac1c74bb483037082d8e814b4d7) Kq
private theorem n1QP:pageRange11 1378311 1426441 0 6:=
 shortAgree (xs:=ticketRows 121998 1686 62 0 0 3 0xca94afe45f9fc9900015c408c9b1e8323e5420d00015747ec8feb3d732718d18001535ed) Kq
theorem n4SZ:LocalPlan 620 2 6:=⟨122000,45029,407796,1686,1149869202775538838460,n0o3,(((n1QN.join n1QO).join (n1QQ.join (n1QR.join n1QS))).join ((n1QT.join (n1QU.join n1QV)).join (n1QW.join (n1QX.join n1QP))))⟩
end
section
private def n2Wj:List Node:=unpackNodes 1 0 9 18 64 1 4548468 0x18d83de13ab94abb4eee2c3bbef136284b09beb25e021778be54ef04b3e92a5a8c96dd03b786de45c09378a5ed428bc58e3f7700780015e79de2aff1bc21bbe9565011c54958de2022d96100304b9c20af12ea8de0746f24ba84d2e8c8c6f0a212380d5e94bc001d7878b7eee5cd3258b4b54b15f48962a9b92c52022549fa74b13412962512d2c46be254886f4b10494961ecd92a006680074d94a8de40961a1ed2c30db2585ad74b0a6a695133492c22d1a583e5f4b06d5e9508a752c000025800004b0000095000012c0000258b7294b165b094 (unpackNodes 1 546 10 20 43 13570 9553642 0x87134e221c02b8886ecde221ac6b8786c16e221aa638886900e22193ab8786578e2218e0f8886169e221731f8785cb6e221684f888573ae221472787850c9e221348b8884926e22109cb8784001e220eafb88834efe220b0d38782764e2207dcf888144ae1e0327f8880167e21fd2d7887e40ce1df5747883e404710ce2cd780a1eb128a43a92d330ff5e079b9ce1143bd258ca11978321595dc0000000 ([]))
private theorem n0o4:LocalCard 620 3 6 122000 45237 592948 1709 1147963974304597623226:=by
 have hp:localPageMix 620 3 6 122000 45237 592948 1709 0 4548162 n2Wj=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange22:=ShortCoverage 620 3 6 122000 45237 45237 45237 6 6 592948 1709 1147963974304597623226
private theorem n1QY:pageRange22 393213 728404 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xa65f6a40faef85194a8b1d53a48a3d5e6c31a53d760a966f9e44d80872456c297488e009) Kq
private theorem n1QZ:pageRange22 728404 847608 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xacfe1fae0f107e054a0ceef7ac7c9590c01ee6754d0ccbf1a9731feb99240ccd4b8bf739) Kq
private theorem n1Q7:pageRange22 847608 933942 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xb1b489c1534043b5240e4035b063b50f91929891238de2d1aea589cd41f75aa1228d664c) Kq
private theorem n1Q8:pageRange22 933942 1017620 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xb65c540a42062fb1268f8713b58afc9bc524d911260f4e00b39e726afacfc6ad250ec71b) Kq
private theorem n1Q9:pageRange22 1017620 1058466 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 2 0xb897b17c958d9580fe1026a1b79ded6595053a40fd8fe096) Kq
private theorem n1Ra:pageRange22 1058466 1142804 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 4 0xbd3bd99de4fa8bad01117013bccaa796015c495d009150f2bb52f261251ac3f0ff90e92fb9dcb0405d0a668cfe90816c) Kq
private theorem n1Rb:pageRange22 1142804 1196266 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xc0384c020289d041029240e9bfa3f4aacd4fb289029218b2be73e886018700c50191c5ae) Kq
private theorem n1Rc:pageRange22 1196266 1223998 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 2 0xc1bbb19bb57b2100db12ad3dc12370a26e3b2940da92826e) Kq
private theorem n1Rd:pageRange22 1223998 1285980 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xc520883cd4f16a78dd939f5bc3e90ae3195206c4dc9348e4c2da922b82c85ff0dc12fda9) Kq
private theorem n1Re:pageRange22 1285980 1350306 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 4 0xc8b288e69eb4be04e0149aa1c8695554aafc72ece01486d0c778574d9ab12ff8df1444a7c656d3986b5d4d98de93f4f1) Kq
private theorem n1Q0:pageRange22 1350306 1379979 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 2 0xca5c090ddbfe760ce1150e8ac9b975f6a4c69a4ce094e253) Kq
private theorem n1Q1:pageRange22 1379979 1404819 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 2 0xcbb4f83b7f126f14bb156f92cb2e6f80050072d8ba9549bb) Kq
private theorem n1Q2:pageRange22 1404819 1455741 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xce7e91c1d9bd05e4bd16367ccd868c1a99628dc0bc95f1c2cca742c0a6fcb820bb95b37f) Kq
private theorem n1Q3:pageRange22 1455741 1512282 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 4 0xd19fdf2673428650bf971359d15341540a464628bf16fe65d074fe5bdb3b7430be96c136cf7a7fb1def3bb1cbe167c60) Kq
private theorem n1Q4:pageRange22 1512282 1547402 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xd3962dc8e8e1c620c1179c89d34a731cf3cd3190c09787e1d2873f46924b7710c01752a3) Kq
private theorem n1Q5:pageRange22 1547402 1582848 0 6:=
 shortAgree (xs:=ticketRows 121997 1709 62 0 0 3 0xd55151bd079f8df0001826ffd4b4701ee70783f00017f30fd448b3f82d4749d0c197ccff) Kq
private theorem n1Q6:pageRange22 1582848 1604746 0 6:=
 shortAgree (xs:=[⟨105523,1709,1604745,3860932647147511204,0⟩]) Kq
theorem n4S0:LocalPlan 620 3 6:=⟨122000,45237,592948,1709,1147963974304597623226,n0o4,((((n1QY.join n1QZ).join (n1Q7.join n1Q8)).join ((n1Q9.join n1Ra).join (n1Rb.join n1Rc))).join (((n1Rd.join n1Re).join (n1Q0.join n1Q1)).join ((n1Q2.join n1Q3).join (n1Q4.join (n1Q5.join n1Q6)))))⟩
end
section
private def n2Wk:List Node:=unpackNodes 1 0 9 18 64 1 3822463 0x11a0033acbbbe6d0377512bd28f5863872cf5bbd09a92b28b2c9790edddf1987bb13bd64a9dc025986cf5ddcffb7026b7096bf466ef78ddddae98dbbdbcd7774869d2ad84cb86c315bb456992b22c7c97533b5de94f6bb8ffc249800d65936625dd6891701da3a968f186ef0fa4dd8d26a4b1980c9531b792a6167258bbfd4a96c94952c6452c5526a54a40b4a93b349525fcd2c480d25489184a9057c961e9e92a3977a546be64b0c68c9516ce92a29852544b2c4b0845c950aa612a000025800004a8000095000012c0000254b67f4a9661294 (unpackNodes 75 43173 10 19 41 13903 9420743 0xf973f9dfcacacefe4f3e77f23d73bf8feb9dfc6e3cefe2dee77f12133bf81a39d7c1cdcefe024e77efaa33bf79cd9dfbb00cefdc79677edad73bf63d39d7b1a4cefd75fe77eae4f3bf50319dfa441cefd001e77e6d433bf277b9d7903ccefc4d7677e093b3bef3e99df7079cefb2d1677d64cb3b6a60abc2a6824b400000007ec08e2541329694afd25454db09aa5e952c ([]))
private theorem n0o5:LocalCard 620 4 6 122000 45094 419791 1350 1137041761521060624709:=by
 have hp:localPageMix 620 4 6 122000 45094 419791 1350 0 3822157 n2Wk=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange39:=ShortCoverage 620 4 6 122000 45094 45094 45094 6 6 419791 1350 1137041761521060624709
private theorem n1Rf:pageRange39 524284 892646 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xae7014fbc5c961d5d28d9ee5ac4bd7732e62c1c9e58d033fa9de21cfd085f035fb0c5809a631a5f68abfa52a1c0b4a41) Kq
private theorem n1Rg:pageRange39 892646 1024135 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xb5ab86a518a881d1d60fa086b3f841385bcd0c89d50f2931b25bf14f0de38431d48eb70db077169a0231d135d38e3029) Kq
private theorem n1Rq:pageRange39 1024135 1111133 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xba612a01507a70c9af90f45cb9b9f6d5809902f9af10c5aab87ff025e6957f61ae906d76b6fc84a3df0a6c19ad900082) Kq
private theorem n1Rr:pageRange39 1111133 1194810 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xbeff282b3325c6a9b2123b39be25f0ade244e6c5b191ff8ebcca3f35cb1a4679b1119f93bbb0c0640c5b36f1b09151c0) Kq
private theorem n1Rs:pageRange39 1194810 1236652 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 3 0xc142cd3a0e73aded8c12deabc09e5358f377cfc18b92aff9bfdd6fd188d88a858b12797e) Kq
private theorem n1Rt:pageRange39 1236652 1314350 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 5 0xc57f72cfddd996e98e940e2dc4a00e708b3810d18e13cfebc3c15bf649501e758d9391a9c2e20c44723037d18d135367c204c713431e87998c131525) Kq
private theorem n1Ru:pageRange39 1314350 1370468 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xc899f12a7865fcd99094e963c7fe55a4fddfeea99014be94c71c67082bef2c298f948051c6571b9a3d021dd98f1449d7) Kq
private theorem n1Rv:pageRange39 1370468 1393386 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 2 0xc9da1e98cc4c2a056b1542e9c952226379c934698c951bfd) Kq
private theorem n1Rw:pageRange39 1393386 1440208 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xcc628344c4521c156c95f9cfcbbcc3635abee8496c95cb1dcb297d9296f1da396c15a19bca71adb20a888e056b956db8) Kq
private theorem n1Rx:pageRange39 1440208 1504932 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 5 0xcfee60c2ad98d7b96f96f6a3cf47b50bf05501f96f16c89ece92ecdeb92e1c756e96964bcdd612bc78e88c796e1661bdcd1abb5854ae3e896d962d6c) Kq
private theorem n1Rh:pageRange39 1504932 1545040 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xd2267d653e2ae7a17117934fd1fe68a1f0523c6570978845d143ac37c584e169709754e8d086937f41eaa23d6f9720b5) Kq
private theorem n1Ri:pageRange39 1545040 1560735 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 2 0xd303f368a72271454c17d09ed2c5bcf04629a5b17197befd) Kq
private theorem n1Rj:pageRange39 1560735 1580554 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 2 0xd414c13af90ee6854d181e09d38af9dcc8ba9b114c97f6f7) Kq
private theorem n1Rk:pageRange39 1580554 1620486 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xd63f3288723dbfe54e98ba05d5ff007dacc201c94e98a822d544ee806514784d4e1873aad49c41067093c4814d984418) Kq
private theorem n1Rl:pageRange39 1620486 1672682 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 5 0xd91a5bfd4016bea5511985e9d88b7da5bbf9d6e150995e39d7f697c800997521501934fcd75e2a8b255efb2d4f990a69d6cae22a8d8c45b14f18e12a) Kq
private theorem n1Rm:pageRange39 1672682 1711431 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 4 0xdb3d4f3641ba5971529a1d46dae9ac9ca2076fe9529a05f9da4dcacd735bd0715219db21d99d1682aa05bf0d5199aa42) Kq
private theorem n1Rn:pageRange39 1711431 1730469 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 2 0xdc4c94b94ed3cc95539a67a4dbc57ec33d1538f9531a42bf) Kq
private theorem n1Ro:pageRange39 1730469 1748715 0 6:=
 shortAgree (xs:=ticketRows 121996 1350 62 0 0 2 0xdd13ba2d3b5c4ad0001aaeeadcaf7cdad80b1d11539a829e) Kq
private theorem n1Rp:pageRange39 1748715 1783051 0 6:=
 shortAgree (xs:=[⟨103547,1350,1783050,4005534267945119356,0⟩]) Kq
theorem n4S1:LocalPlan 620 4 6:=⟨122000,45094,419791,1350,1137041761521060624709,n0o5,((((n1Rf.join n1Rg).join (n1Rq.join n1Rr)).join ((n1Rs.join n1Rt).join (n1Ru.join (n1Rv.join n1Rw)))).join (((n1Rx.join n1Rh).join (n1Ri.join (n1Rj.join n1Rk))).join ((n1Rl.join n1Rm).join (n1Rn.join (n1Ro.join n1Rp)))))⟩
end
section
private def n2Wl:List Node:=unpackNodes 1 0 9 18 64 1 5788576 0x94b7a5dbdb9725bded7c910da5e4906932cb29bdd867b7c2280c951765cc6abeebdb298ce3434b5314ab35f2865dbd8035e009e0cef73563df0f26e4bad08ee49268af8e26b4b8712f264488b7c83f5af832b292994cb98bc4157b45705c65ab1261b19ebe32b717b26e09304af425c913e4b91ad29821e952e40f1a5800d8000fb7c971e5cd3039be25c6e434b8d1e89718e552e00518005e194b8b1289714c012e26ec260479d4b883b2970f1a5301b10a5c30374b8548697091f530046f25c00004b80000970000130000025cb7aa4b969dc96 (unpackNodes 1 512 10 20 44 13324 10074127 0x21d9d391874a0e461cac391870a0e461b04f9086c19e461a67791866f3e46187079086110e46177339185a49e46150b79085271e4613833918494be461074f9083e8be460e1d391831cee460a1079082295e46067539181030e4600d2b907f9bee45fb283917ddffe45f3693917b91ee41e9a7f9178f3ee44ef395c83180c5f026f244b275154c0c358d7c1ce033884d638983017d5f0be4057b00000000bd0897c ([]))
private theorem n0o6:LocalCard 620 5 6 122000 45688 860658 1516 1335079406164948707599:=by
 have hp:localPageMix 620 5 6 122000 45688 860658 1516 0 5788270 n2Wl=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange58:=ShortCoverage 620 5 6 122000 45688 45688 45688 6 6 860658 1516 1335079406164948707599
private theorem n1Ry:pageRange58 655355 863054 0 6:=
 shortAgree (xs:=[⟨101905,2394,863053,3188718845263872638,0⟩]) Kq
private theorem n1Rz:pageRange58 863054 1021771 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 4 0xb9fa7069d791a1a1900f974ab92ce50b1f5f28558f8f60d0b683abfb95805da58e8eab3ab3f4242b0a2b2be58d0dfad4) Kq
private theorem n1RD:pageRange58 1021771 1125370 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 4 0xbfce61973ca8fec969112bf9be0049aecfbf441d6810af75bc6dcdd5b597091167104281bb3ddb4376b9c7fd668fef7e) Kq
private theorem n1RE:pageRange58 1125370 1215688 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 4 0xc4f3a67f17948fc543128cc7c410ba02eadfbc7d6b924e84c2c3ed8cdec139a56a91f651c1783a434e4e74cd6a119e1d) Kq
private theorem n1RF:pageRange58 1215688 1325265 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 6 0xcb22c279d2c97a39471438d0ca74ea80d7abdca947140a1ec9051f5d94038bb94613a78ac845fe6a190ec415459373a8c6ec3c7bbcb2606544931644c5ce8d5d782cd8694412c871) Kq
private theorem n1RG:pageRange58 1325265 1400973 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 5 0xcf71e436ab57fef52295608cceb4919d7704aa5922152caace1bef1dce5d0edd49150328cd580090665f2ec94894cf46cc5a8aab4c348d7948148bd4) Kq
private theorem n1RH:pageRange58 1400973 1503246 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 7 0xd53891a7033fcc552696f00dd49df3c3654b973d2696c68bd4033efd03422af926169d09d3552501b888202d25966e57d2a74efaa2acb0b125163fa5d174c7037c05d75d2415eca1d0565dcc339f847d23959ece) Kq
private theorem n1RI:pageRange58 1503246 1580281 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 6 0xd99a9629bdc2f38904181cf8d932c6be407963290398006fd88022ce7e0a9b5d2917cf25d7c50ab48e647a8928979ddbd6e4ec4e090f241128176231d5d396085e6b70492717198f) Kq
private theorem n1RJ:pageRange58 1580281 1678250 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 9 0xdf22eec983bfbc9508199ba9de8c723d1ec7f89507997352ddf10d8dd6125c2d07194982dd4f80661461b8d506991e2ddcbc217f72e038310618f66adc24823f0c8cda7d0618cd5edb8b1f2715b501310598a3dcdb04c10360a8169105187f8bda7e894cdec3fbfd04985b3a) Kq
private theorem n1RK:pageRange58 1678250 1754112 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 7 0xe3751bb841dae1e4e69ac3ffe2c0fec8ad7dfc40f81a9250e20fb4b81792bc410a1a6313e13e9ed9bb438815099a2b74e0c8d30f421642f5099a0c60e0411c00d181daa50919e824dfb47e4922de76190899c296) Kq
private theorem n1RA:pageRange58 1754112 1847383 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 10 0xe8b7eec1f367d35cea9c3056e82a9ee50a1db238ea9c0a80e7915f88c9b92348ea1be175e6fec950a81e86f0e99bb9bae672d6c6991c2ddce91b940ee5ddfc65809482c0e89b6bdfe554f17d9ee8006ce81b46aee4cec691998d91f0e79b224ce44df3a1f89ffc40e71aff0fe3dd6ee7528076dce71ae080) Kq
private theorem n1RB:pageRange58 1847383 1932246 0 6:=
 shortAgree (xs:=ticketRows 121995 1516 62 0 0 9 0xed5617274f189adc001d7bd5ecd075f4dd0d2a00ee1d4794ec7691022a0654f4ed9d2fb0ebb9b818fad5842ced1cfddeeb4ae95505987a34ed1ce047eacdb4282fee85f4ec9cbf0eea5731bd5a50d720ec1c9fa2e9d6455741e6f1f8eb9c7cf6e947061fb06e9124eb1c56b4) Kq
private theorem n1RC:pageRange58 1932246 1961356 0 6:=
 shortAgree (xs:=[⟨106767,1516,1961355,4298599127979195043,0⟩]) Kq
theorem n4S2:LocalPlan 620 5 6:=⟨122000,45688,860658,1516,1335079406164948707599,n0o6,(((n1Ry.join (n1Rz.join n1RD)).join (n1RE.join (n1RF.join n1RG))).join ((n1RH.join (n1RI.join n1RJ)).join ((n1RK.join n1RA).join (n1RB.join n1RC))))⟩
end
section
private def n2Wm:List Node:=unpackNodes 1 0 8 17 64 1 2660874 0x2525925cb9ce576a2bc933fca9308c9adcbd7969d2bc23231247ac65ebf9378cde16f462fa65515ef2988b7601c000a3a1de5002af0f67892bd167298085e3ac4e5478584d1dd3bc89e35e0cd588dab7330fda5bc4850b79838931c94578d5e4bb293b25940552c994a944b344b23dda5114e12801d000429f4a206d258f8852c752e9438924b1a82a50cb5d2c5e90942cf04b14f4a5899692846aa94007300101ea5076152c34009417254b099025800012800009600004a0000258000128b7d89658b249 (unpackNodes 1 524 9 19 44 6613 4881459 0x86c5dc586acdc586463c48675dc5860bdc486379c586153c585a51c485c97c585541c485727c584f6bc4850dfc584d59c5844dfc484571c583c51c483c21c5836d7c582c71c482abfc581f39c481c31c580f35c480a73c580019c57f013c47e7b3c57d4d3c47c8ffc57b245c47a1c7c53ca62e331edebc0988e2427d8e9731546bc1cf9c6f13c5a4c30a82bc3008abb00000002fe62bc ([]))
private theorem n0o7:LocalCard 620 6 6 61000 22679 379596 697 82491731951783842757:=by
 have hp:localPageMix 620 6 6 61000 22679 379596 697 0 2660568 n2Wm=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange71:=ShortCoverage 620 6 6 61000 22679 22679 22679 6 6 379596 697 82491731951783842757
private theorem n1RL:pageRange71 786426 1064496 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xb9dc46fa7a70890ce103e2fb90e6be48d38f04ce10051db762edfff18f648e20f8dc8b2b0b6267b7c3a8ea0e41be) Kq
private theorem n1RM:pageRange71 1064496 1198641 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 5 0xc158559d931f1a4d0124a30c10be31c9e715f4d012356fbf8c3b6986374a4cf91cdabbdd6f3f06cf40c0cf115657bbc5f9fff779e74ce90c513) Kq
private theorem n1RW:pageRange71 1198641 1267045 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xc51c67e1fa3abe0bd935564c3dc5a7efcc20ccbd12fd30c2ea11c0a0b9138bd12b9bec23018344387f40bc9285dc) Kq
private theorem n1RX:pageRange71 1267045 1367325 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 6 0xcab834c8e1f7b04bf14dd1cca5fee4360b7f20bf14c5c3c98e46363f26690be948cb1c8714acdd1bd0ecbe943edec72c6059ecd51c0be13e6aac6703ecb98ec77cbe13b2c8) Kq
private theorem n1RY:pageRange71 1367325 1407507 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xccef68113855a38ac957a12cc9b701d596ce00ac9562b9cc1076ea2a162c4ac953bcfcb85abd0a07ec30bf1514e4) Kq
private theorem n1RZ:pageRange71 1407507 1493173 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 8 0xd1ae1fbbbd725d4ae16c8b4d12a48f90c3944cae16a463d0a4ecd53dfd108ae168012d020a4b1a917788ad965bc1cf9d69822752600ad963770cf18af7f959fb70ad96131fce94983ff1fc404ad15eececdb453e6d9b9138ad15b08c) Kq
private theorem n1R0:pageRange71 1493173 1553607 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 5 0xd514b9c2712d328af17b4c6d4aaea3d885a080af17983cd423b8150cf89b4af1773ead36e12bec24adacae9742a0d2918be183d5808ae9706f6) Kq
private theorem n1R1:pageRange71 1553607 1589805 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xd710fdb955251bc9d98422cd6842148ee512a09d981b42d60b2d12f1133349d17f988d58606ea762bf0c9d17d3e9) Kq
private theorem n1R2:pageRange71 1589805 1663519 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 8 0xdb26ab7d4cba8109f19621edab565cfe7c63409e9942fdda41eeffc867d549e9923dcd9d15f36f74d1a09e9904bbd9617afbe9dacc49e98e59ad8efb93f5bf10a89e18c679d886f9ff7f9eb389e18a9f0d7c32a6c477f4209e187376) Kq
private theorem n1R3:pageRange71 1663519 1722625 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 7 0xde760e97cf322a8a01a4900de3e6097cd175b8a01a396fddc01e22020dbe4a01a17b5dd1e4377c4131089f99eb9bdc68ee0d971fb3c9f99ba51dc015abcf98ed389f199dc8db97a1a715109549f19813f) Kq
private theorem n1RN:pageRange71 1722625 1751519 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xe010d81adeeb8808f1ab9dedfb59b6732ec2108e9a9fecdf4ae2d345c013ca09a8215dedb5ba3e678368a01a643e) Kq
private theorem n1RO:pageRange71 1751519 1803985 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 7 0xe2f62dde4d2b994901b86d0e297ad1574783e8901b6cdfe2413acc4bea8508f9b5586e1ecbaba85c97548f9b3e2de1989e0db2c57ac8f9b26d4e105400f169ef688f1afd52e080a7373a1e1a88f1ad900) Kq
private theorem n1RP:pageRange71 1803985 1870661 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 10 0xe6acedc49501de0911c8b44e6574fee8478280911c742be601c0b1f05a92c911c5c90e59fa84372e7a78911c4231e53cec8117ffeac909c2730e4d80993e7aa78c909c0b89e478963391e592c909bf1a1e419cb9f00500f8909bd727e3b6c2069431fb4901bbc19e352323019c6fbc901ba073) Kq
private theorem n1RQ:pageRange71 1870661 1910834 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 7 0xe8ee5f1fc46659c921d2831e8c7463fec275e8921d1d93e8714d3fdb93e94921d0620e809a21653565b8921cea49e7918491bd01d3c919cc9b2e748bdb960bbfe8919cb5fbe7000f2b6f2ee48919ca1df) Kq
private theorem n1RR:pageRange71 1910834 1939526 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 5 0xea830ec06f34cf8819d9845ea17e4100a35cb8819d7a61e9bf3fcdb2a90cc811d6206e97363a1604dd8c811d4c59e9322aea37d12ec921d3a75) Kq
private theorem n1RS:pageRange71 1939526 1992020 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 10 0xed697d50a4b1e68829e6553ed12620772e1548829e4dd3ecbbb2559aa8adc829e355eec6877592581f40821e1e8fec1bb85ac211c48821e09a0ebccf0e5308ca3c821df404eb88cd9324e6c80821de094eb3f7665293b284821dcc98eb00efd5e4f5790819dbb0eeabf36a81a73018819da918) Kq
private theorem n1RT:pageRange71 1992020 2051047 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 10 0xf0b27a443b188b8841f4be6f06a2c6a578ab84839f37ccf01a2d66065f2a8839f2288efc7904aeb549ac839f0c09ef72bcf541d19b8839ef43def1d2a06a1a31ec831edcf5eecab418209eb1c831ec669ee72fa5082dca2c831eaec1ee196858e69f00c831e95efedc3b2664737f68829e7e2a) Kq
private theorem n1RU:pageRange71 2051047 2088263 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 8 0xf2cba99ef3a121c849fdd46f2a62926efd65d0849fd355f253282212e5350849fbcfff1ed7a308326bb8841fa116f1b55160cfeaecc841f91e9f17a82313d211b0841f81dbf13a61a31b6a9a0841f70dff0fa48b0a2b3310841f5ee8) Kq
private theorem n1RV:pageRange71 2088263 2139661 0 6:=
 shortAgree (xs:=ticketRows 60994 697 58 0 0 4 0xf4f752c3de2913c0020a60cf3e53f05cdd4c3c00204045f3545c7fc418d7000200a40f30ea7b656984ec849fef07) Kq
theorem n4S3:LocalPlan 620 6 6:=⟨61000,22679,379596,697,82491731951783842757,n0o7,((((n1RL.join n1RM).join (n1RW.join n1RX)).join ((n1RY.join n1RZ).join (n1R0.join (n1R1.join n1R2)))).join (((n1R3.join n1RN).join (n1RO.join (n1RP.join n1RQ))).join ((n1RR.join n1RS).join (n1RT.join (n1RU.join n1RV)))))⟩
end
end
section
section
private def n2Wn:List Node:=unpackNodes 1 0 9 18 64 1 4449977 0x197745f3277ebda82e29778a11c98ef0df277fb9793ec64cc394af7846edf09a0425ccd8530bd84af6e13338d2c474c5c90d7cb5eaaf600f3002cbd7bdd81d37c455a52ececeb92a3f9be41f752f208ec974104df26ee3be0f3a44b7813e6121165ed50df721b51a97844b2f8f9cbdecc0b94c174ea972d5592e589a260aa9d4b94a1e9728189304cbba5c937a4b91aae9721fbd30404da5c7a0d4b8e832981b2052e32c725c5f164c0ae849713fd92e2448a5c41794c072de9708dc92e000026000004b80000970000130000025cb8644b96a6496 (unpackNodes 76 42804 10 19 42 13707 9582074 0x1f8da746fc49da37e121d1beff168df7a3746fb57fa2fdb9fd1bed0068df611346facd1a37d468d1be7f1e8bf3fc746f9ae1a37cabad1be3e568df08f745f8241a37bd53d1bdc9668ded27746f5f31a37a7bcd17d1f8e8de748746f2b1ba378d10d1bc0a0e8bde33746ed949a375ecbd1ba77c68cd34e97d5424a9880000000fb2b1caa66d93128e404b8a52213548a6262a2a0d30 ([]))
private theorem n0o8:LocalCard 620 7 6 122000 45691 742890 1480 1331730350483485853242:=by
 have hp:localPageMix 620 7 6 122000 45691 742890 1480 0 4449671 n2Wn=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3cD:=ShortCoverage 620 7 6 122000 45691 45691 45691 6 6 742890 1480 1331730350483485853242
private theorem n1R4:n3cD 917497 1184586 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 3 0xc33a438bfa481cc97b921349c0a39e0f5d2f2a917a1162e4bd1d332d2d68db49969069dc) Kq
private theorem n1R5:n3cD 1184586 1313419 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 6 0xca8011e7d718a08957940a8ac9712da73350b4455713c1e8c863a4e6b9fdb4c556137946c757169044304dd1559330a4c5b32d8177321de15492be80c4aeb04ebfb7baf97c1275dd) Kq
private theorem n1R8:n3cD 1313419 1417682 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 7 0xd06b0a7e8bfb7f953495a1d1cfd2d1bef1c8e1853415784fcedc1103a41ed4b1339534ddce274fbf4348473559950393cd1484e4e2d777755914baf0cc520d550dfcd5fd5894870ecb683342ac666ec9581448cc) Kq
private theorem n1R9:n3cD 1417682 1546517 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xd7be05105e98a12d39179914d734dcd9aa41e3d9389774c3d697f53444408b7538974b41d5e8a1631c3248f538171c8fd526f7b2367bd1553796e8add451f7acac053cfd3716af9bd37d6e5a50cc940536967689d2a94cb66198de7536163d77d1d6cbff04b0a65535960465d11700bf0c03fd713515d083) Kq
private theorem n1Sa:n3cD 1546517 1640155 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xdd030895784982b5179906dadc43585d69d7a6151718d2f8db96d6be09e836d91698a446daea95ac5d0e25e116187594da516731ef010c9515984c12d9cc7950cc96e8d1151827c1d95aa9cf2c39cfa1149808a0d8f29934b7eb8a351497ec17d894d0219ca3ede53997d226d8335b664ec748513997b835) Kq
private theorem n1Sb:n3cD 1640155 1741098 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xe2c846d144856251189a9129e270c80048e24e891b1a79d0e204c8c91a9786551b1a5d47e18e9c52f3bb2a711a9a3e26e1069857ec2c62bd1a1a19d5e07d73275e77aa551999f584dfe294464bf1bd5d1999cc02df3376ec081325f119199d50de849a56ab9b639518996e9eddc44b8c18bf812518193abc) Kq
private theorem n1Sc:n3cD 1741098 1840714 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xe8614f390e071ed8fb9c1649e7b2fb1c9a3b72acfb1be797e7062fedb4eb1624fa9bb8e5e659a08ab89f5200fa1b8a33e5bf6dfe7db19890f99b60b1e526b6a33e8b08f0f91b372fe48e2ea5c6dd5d20f89b0dade409312cdc1677d8f81ae95ce39664697899b580f81aca3be324fc7d054895a4f79aab1a) Kq
private theorem n1Sd:n3cD 1840714 1929703 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xed7324a0226b03a4dc1d71e6ed0bae12b8fda4b4dc1d555decadacdfa6d292c4fe9d3b6cec413086ed068328fe1d1ee3ebcb8b33c385657cfe1cffc2eb5752c0a91fce3cfd9ce0a1eace1ac4656fb5fcfd1cbc50ea4658eae3cd7d28fc9c97ffe9a9ca3f010a9eb8fc9c6e7de90e9207ce51ab9cfc1c44fb) Kq
private theorem n1Se:n3cD 1929703 2028716 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xf30939f549511e70e09ef4abf26f47a8e1c26060e01ecb72f1d01d1cf071cf44df9ea0b8f12bbf3e6c0f28a8df1e7470f0950727a3109170de9e4bceeffbca2c0911ba5cde1e224cef62b9c6e48a81f8dd9df8caeedd629256b147e8dd9dd479ee588a49e1d432f0dd1db028ede5127db5618e14dc9d9107) Kq
private theorem n1Sf:n3cD 2028716 2112561 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xf7cffa32ddfa7f74c2a03c30f764571b2fbbc2ecc2201ee5f705089fbe8ad6e8e3a00404f6a9df256b5477f0e39febd7f63e7524e3a95308e31fcf51f5cf0d107ee4c674e29fb1dff54e17c4bcd70f70e29f8f8bf4c7d4c67f720ff8e21f6bf6f43da2d24aad5a50e19f4715f3ae2ac326156c40e11f20dc) Kq
private theorem n1R6:n3cD 2112561 2212382 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 62 0 0 10 0xfd72b3ac54056274c721c21dfcd307b079a74dacc6a1974bfc32254b33a8f874c6216c5bfb9597a71261aebcc5a14202fafd5b6f21ad6ff8c5211903fa6d92a14968c2e0c4a0f224f9d444c6b7030f90c420c8aef94628e79be2b168c3a0a24ef8c758ce078d2e14c3207fcbf842841eadbf1504c3205b96) Kq
private theorem n1R7:n3cD 2212382 2317966 0 6:=
 shortAgree (xs:=ticketRows 121993 1480 63 0 0 10 0x205e072d894846a900046bd1b025a41b849b01db000232c0c80aba83424fb0a8000116ab6403aeabffcd0cd1f3228aba7600fa9c64b4036d919345232b000f06126050b554c92274177fc80b994bf60fae645129313fc4aa1fc742689032088c511fd0ed3312ba096319044182cfe033ff7c830107cc7a1e8eb) Kq
theorem n4S4:LocalPlan 620 7 6:=⟨122000,45691,742890,1480,1331730350483485853242,n0o8,(((n1R4.join (n1R5.join n1R8)).join (n1R9.join (n1Sa.join n1Sb))).join ((n1Sc.join (n1Sd.join n1Se)).join (n1Sf.join (n1R6.join n1R7))))⟩
end
section
private def n2Wo:List Node:=unpackNodes 1 0 9 18 64 1 4943749 0x18e315fd39794bbb8e6e7c3c1aff355bcc49cef26dff857fbdd46fe4a9d12e590999dc91f7f6da81ca91c2a66cef5bfd823d7e0074c015b02dfea821bfa15c69863931cd448ddfdfa91990fa7c4c994d6ff289adfc72e825b91a533892aefe9e74b94cf0d4cbe30b7f75522fe59ed264aee64c951749829299324f27a6099eb4c928b69923709304473a6482274c0f9fa991d8593000608006fde4c0d4829918ca5302ea126456974c89eac98124213220da2603b274c8682a9908c1530000026400004c000009900001320000260ba7a4c96c7e97 (unpackNodes 1 537 10 20 43 13824 9882165 0x895fbe662528f9989336e6623d439889015e66239779988c86e66220c39888876e66218db998816ce62204c79987e63e661ed7399875bce621d22f99870b2e661a8ab98867f1e6618bc79985d78e661548b98850d2e66125fb9983f12e620e1579982e3ce6608bb799813f7e6201f6f997f792e65f940f993e9ae730cff718009fe2128a5e1d34335135fc79a50e4147af268cad657f323eb5f80000000 ([]))
private theorem n0o9:LocalCard 620 8 6 122000 46086 745420 1276 1436094022101246742678:=by
 have hp:localPageMix 620 8 6 122000 46086 745420 1276 0 4943444 n2Wo=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3bT:=ShortCoverage 620 8 6 122000 46086 46086 46086 6 6 745420 1276 1436094022101246742678
private theorem n1Sg:n3bT 1048568 1258165 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 4 0xcaab6a5380cd8669c29332b4c973817575f5cc59c212dfb1c88986d212f76d21c192a16fc78e27666853cf81e9925dfc) Kq
private theorem n1Sh:n3bT 1258165 1429499 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xd49cb00dc15a6ae1a195cffad3b256f5f4d418e9a11591b8d2eed062eb1064e9a0955dd6d25323c49cc544c9a0153454d1e06165e4efe2d5c6951533d1402b19e38d41a9c694ebb1d063f561be531e89c614b29fcf4c4e391ccb9addc59469fdcde6cfecd2140bb9c4940c9acc34d301710f7369c3939a77) Kq
private theorem n1Si:n3bT 1429499 1586224 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xddb69a591ebf21ed8198342fdd06bc969f4232398118057ddc6f4bce4a0d4a29a617dbfbdbcde44e8f0ffe2da617b279db19b0a01d19448da59783c7da2a47b3ac5c20ada5174585d9143b1ac7942a5da416fce3d7fd99c8d931938da396b441d6c1fad57020b561a296613ed5ae1a6a55ab9ee9a216189c) Kq
private theorem n1Sj:n3bT 1586224 1740292 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xe6adb45b3c0998cd879a8e03e60cc1f52eccba7d871a6481e544d891a0543835869a309fe46867575d8e468d8619f78de37a5f27e3cf89658599b94be28c59b1524dfafd84997b09e176ffe41da9797d84193267e0634e8e2abebfed8318e9c5df771a57d66ba7798298ab83de8d0e9b9b5e80d982186d41) Kq
private theorem n1Sk:n3bT 1740292 1887720 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xef32d855220fa821691ccde7ee56dc54a2758bbd689c94d5ed68b05b605dba0d681c5693ec7a99c259933e25671c1851eb8e74d789c5e519669bda0feaa1f71356dfe8fd661b9bcde9b623077bf385e1651b5d8be8cba33bd8a70ebd649b1f49e7f578e5f6c3ca4d641ae637e745aea462eac8c5639ab785) Kq
private theorem n1Sl:n3bT 1887720 2027180 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xf7449841bc4ab7e14c1eeeabf656e03d45a124714b1eb069f569b3196e2ac52d4a9e7227f47e30a4c2938305499e33e5f393241a5222f745491df5a3f2bc10c776aa2db1489dbc91f1f99313283bbce9481d88aff14f9ff825cf49c16a9d59fdf0af507f7ce832216a1d307beffb06e982779989699d01c9) Kq
private theorem n1Sm:n3bT 2027180 2154686 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 62 0 0 10 0xfea9db26838ddd012fa0e0bdfe34e0a9aa0bb3a92fa0c19cfdbe9a0ec53862812f20a27bfce72b6b175225992e206969fc24dc5e6e57ce712da03587fb7a5cdb7e2891c14f2006d5fac4ff83803699454e9fd823f9fc8503c35b35b14e1fa441f9211be24f29bc894d9f6b2ff8328f452bddac014c9f2ced) Kq
private theorem n1Sn:n3bT 2154686 2170624 0 6:=
 shortAgree (xs:=[⟨113123,1884,2170623,4604227076133305976,0⟩]) Kq
private theorem n1So:n3bT 2170624 2299333 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 63 0 0 10 0x20e24057c0d445f2a2a462b8906502d53de9e580114a2e25f82d08a784757e3089a915966c14fd52703aa3d304d48a669209bc95d23797009a694500f70410666eb90e7f5933a24b3f819bb9c649f57f8499910977c094e87d3698a6f44ca875d7602c659862e4e6f62634330b30077b708b42e959131215ab3) Kq
private theorem n1Sp:n3bT 2299333 2313208 0 6:=
 shortAgree (xs:=[⟨113942,1832,2313207,4753414550253323570,0⟩]) Kq
private theorem n1Sq:n3bT 2313208 2421608 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 63 0 0 10 0x21c53ca87d68718ea3549e6cf0db3f7e0e5d9d2e91aa4d4f9869fca75f0353d8c8d125b45c3185394d1a316a946691f26617009119aa64e0ba314883770aa400b0770bfd45182407e685150d7d3860cb9c8c11f3b7c26b800ed56a2f9d45c8f1bde118b30ada88821622d47131b0851cbde5f646da516a36ac2) Kq
private theorem n1Sr:n3bT 2421608 2463918 0 6:=
 shortAgree (xs:=ticketRows 121992 1276 63 0 0 4 0x8831730db5d19a8a0112cc56c3f1a5bb3f480223470957a0a1ec3be1b8a9c192a384a88e70efd3722e0e6e4cd1ba52a63) Kq
private theorem n1Ss:n3bT 2463918 2496271 0 6:=
 shortAgree (xs:=[⟨107892,1276,2496270,4930657696286971246,0⟩]) Kq
theorem n4S5:LocalPlan 620 8 6:=⟨122000,46086,745420,1276,1436094022101246742678,n0o9,(((n1Sg.join n1Sh).join (n1Si.join (n1Sj.join n1Sk))).join ((n1Sl.join (n1Sm.join n1Sn)).join ((n1So.join n1Sp).join ((n1Sq.join n1Sr).join n1Ss))))⟩
end
section
private def n2Wp:List Node:=unpackNodes 1 0 10 19 64 1 13117818 0x78903ebbbc5875cbdf79788dee31af54cfebae743de25ca44bce5825d7715a4eb8b36117765bbaf2dc839d7413fd8d15a63af3aae23aed1887d766acfebb2382f5c9df9578751a71adf7c1eba53165e24970cbcb3a35d756b12eb887d8179097f6f19f98bd72e17b8d4ef5baf11ff57ae87731d719e515e4c8b4af061575782f224bc16c855e0afdc2f0003ac002a546bc145585e09be7af04a8257823986bc90dc15e07fa6af03c281781c380bc0d3365e461aeaf02cfa97814898bc094845e042762f21d1f5780bbacbc000005e000002f0000017900000bc000005e0e3f1af070a1577 (unpackNodes 188 102179 12 21 42 33949 24768836 0x137e0481c9bbe840dcdcf0a06e6e3a503936adb81b9b2fbc0dcd830206e6bb150393553581b9a76840dcd294207268127037338a381b99808c0dcca4960726398f037311e781b98432c0e4be4b606e5d6330372dbaf81b96687c0e4ae08606e5472503728ccf81b93ae5c0e495d7606e46fc1037216c381c8f65fc0dc6ff0e06e3195f0367ea803b0325e697a00000000095e3446e632222f31881f0bc8617b02f8c2f5e5e66072e2f2 ([]))
private theorem n0pa:LocalCard 620 9 6 298000 113164 1911096 4409 54413439584413527124502:=by
 have hp:localPageMix 620 9 6 298000 113164 1911096 4409 0 13117513 n2Wp=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange115:=ShortCoverage 620 9 6 298000 113164 113164 113164 6 6 1911096 4409 54413439584413527124502
private theorem n1St:pageRange115 1179639 1546440 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 67 15 0 10 0xc981ed0c5cfefb2e0e98d8c9798c7c64dea6c38d6f4d691c798a974b28c3b5e6eea3c4c03fce9118816e3a9d217e2e9ee3632a1be68586166d61d7a5def2e3edf7c287a6d8395f719da81db73d95be44053ee981958df5d867d8bd2806e74847f8de01539d8ce77d57d48548add61df9dd94d9b6d115cefc0ecc89eddd349db141973dc03c67ee8184a42dd59a07131919) Kq
private theorem n1Su:pageRange115 1546440 1744952 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2fb2c0e2e07237c3f471ea8135406f798205409d7ce45b232fd409a6a3cbc2f0166f9c242290b6569f8d1121dfed8000a1a7fc86a485f4f467400721e3f9a4adddd3841d98a7832e3fd8cb5f9ac713de00c61ba9381913fbc714fb4400f33a12fe0ac9b0c5afc65767cefc173b09595acc4d061899f2453e2957d70dc8dadaf26430303f962def5b27ae257d740198e17dcb2) Kq
private theorem n1SI:pageRange115 1744952 1926924 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2cae43ddc91539fd2c74e1f23ace1762f61cf571f0b5301f8e8f91d2d20b0c30d5ab550876dd473a7b8e75775909861d9e60766cadf033d672a2f2b9bc2bd4de55351319f19e638ba2b6e9a1358441406939c140f19c116eb213083b40e0b24881df877cddd7c5f9183772e810deadf0963b66db876fc6c169dfc829cab2e881d73642857e0a090c6ae0b17bc4894e99adcf1) Kq
private theorem n1SW:pageRange115 1926924 2102787 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2a12c6be930d315ee604496d402c054e5a34139b44d87df61f4b49fdec5a5e118f6c10716c1a7a94598fcfd1d35b8bdebff600997988e2c47d5df296fc5a1812f97ab02a8d95e3e1eab59262a9b208ac44c55d34ad1ec72ea95713ecdfeadeb74582c558f3a5c59cf895809fe50a3e83a12a478adaece0c45e294cbce71fd0d14e3bc43d66c620c8090b38e6298e4a59da0f6) Kq
private theorem n1Ta:pageRange115 2102787 2280946 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x27a9c9a91b1d7f8c7b67b8ec459be33c064b3add238357e85d4742291bb9cd92497a3006c367d6b239512ac2ce0c91b6ce25bf020ea8a1c28842d6789c890d7c552c3957cf8dd4397cb549641dc923a3cc93ec4c6e217d40a1111f9f229dc8139611034d0974dd4158f269d3bd8bd713281a6837fda855c74947fab95703fc48cb41341d47b637f8d22e63a0f14e863a05426) Kq
private theorem n1TB:pageRange115 2280946 2443204 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2552cc4fc51cddbee3bd906e4a8f87293e603a9c3ca28f6050435250517935b2efc22d02cdf624ee19926135c9ad972c37243055bad920cc92714a8574b6bda98a126cc06886448ec7140fe58d0a6628f9921b0430242a059dcd2b21ff1181892f6e81651eee9501594edc17b9eed293c10aa8e467e5cdca2f8d8602b690de3050469bc73e824f3978c6ff21f23b026a30a27) Kq
private theorem n1TC:pageRange115 2443204 2458138 0 0:=
 shortAgree (xs:=[⟨282619,4523,2458137,176535585201095858756,19249⟩]) Kq
private theorem n1TE:pageRange115 2458138 2607472 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x26caceff33ae24b526f2d8004f92df354675c4a08c873091b44002787cf9a1539c78eab9a49be1940013a317ccc29c56f299e9138074d0009c123e63dcde4fddea7d86d7f70004d85df30c66cf646af30ec160c80026814f97cd35620d65f1a14405c00131fd7cb999a25085679055dd6f00097f83e5ccccef73dae50bf276e8004bba7f2e0666636cd97035717100025bc6f) Kq
private theorem n1TF:pageRange115 2607472 2624272 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 2 0x26ed4f4618f270ad83deb00050161f376a7914ecd87375bdec00027ea3f) Kq
private theorem n1TG:pageRange115 2624272 2674576 0 0:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 6 0x2470d01d186933ee37a98000519f1f20ba7fe69791d4b01ad780028b200905d3f812595791d9a40c00144bfa47c99f87a1ac042581044000a1f79e3e4cfa46022131387ffa80050c26339327c209171f7266b0e00028447b) Kq
private theorem n1TH:pageRange115 1179639 1531278 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 67 15 0 10 0xc955eb100a8110dea6dd58a975d8dc92fe7ecef849c8fc0935889700e8d5c7e455644705347cadd86169706d659e047ef87b6152018183961e03de01dcae732b75ecba6a98195b272dfebd9d4f56eca0b227097f955c64dc53d7cd97865cb267ae5de951dced9c1d465dbcb52d8ccaa1dc94b9abe57bcef3cdb73c11e8839d9941973e5e5c67fb389b9c83ef6205931919) Kq
private theorem n1TI:pageRange115 1531278 1721974 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2ebfc082013d5d4371dfc27e348ceb75fe01a2582757665abe13d99fedfbadeff6ed1390e66b8a909dccd687e1ff7f05f22721315d0514e4656cff1573f1ec4715073a3ce7a7231fb7f8a69f62ea1d84e724e0453518aaa2cbaaf9b49291cb787d2fa998c2bc2e6b47c4d301186e0a64b84c660541f31f3defa7d5c8aaae04a31b2fbfab9701ed6a68ee5c48ed2c58c17a309) Kq
private theorem n1Sv:pageRange115 1721974 1897643 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2b67436227e836dc166491ee39e955591a18e5e6b7db1838948f51cb4a9ac0b0b363c26b3935b298798e35c1d65684fda328dbf54faf83c8708976d2b42245cd63e061ca959de379d87772e0e5433658c14934a8ed1b7b29bcad05ed88affdc67724e758d986cde75826ab31c6661a1d963a66bbb2af6040f7295a5c491902a1d035682578020631785da7a229451411a8518) Kq
private theorem n1Sw:pageRange115 1897643 2065585 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x29b6c620e84c68aa48a669643f096144022eb6759016db54bd4b01f4003aefd163040be2217f2ed857cf7dab53438a70161953df7e9a92ae7ab366bc0c4e3aaf9c9ec79c261573cbcb95c2e24c8ddf9c06e7addca79e1897af23113b47e302429d856530ee96957a3881a2f2e4553f0372290765336bd1c3d470903bfe488251f33abb595d021cf858ecd3137c164f89d2cab) Kq
private theorem n1Sx:pageRange115 2065585 2228221 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x258848ca49860f5c017a10e143fff92b2e450db2a3e8a7da0746ea1da8ea3f7214126f55aa321ee63710c7d9d21c90000231ca2ca35791b08513627b1c7b0283f3f412b1f18d041f3fb466a3b003ed0f5b4da2746620af22a3471c660899851603bd23210364c51ab8db5c3cd6b92f826618a80c5caa20c6a3b25a0dd55478e16b3ff9bd440e331443a4c06aa9edcb39fc0c7) Kq
private theorem n1Sy:pageRange115 2228221 2237802 1 1:=
 shortAgree (xs:=[⟨278451,4634,2237801,168206504726734294713,19216⟩]) Kq
private theorem n1Sz:pageRange115 2237802 2391187 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2661cb739ed3e6c37898706148f925339e592e58dac4f5548643024340b99e72b5f6c5f61d4918f21711f5c24c739514a1c567b296d7d0aa8e8bf6639ca3d20099547d745705146b4ed14524fcd534847c23f2b0262319fe8a29275ddac06ebb7d0b613117ce14c37936d242c32438d2cb1d88b661a6394977fdfaf03159b188e945406f2e5249cd0c7c6aec5672c72a266e8) Kq
private theorem n1SA:pageRange115 2391187 2409754 1 1:=
 shortAgree (xs:=[⟨281226,4511,2409753,174692364525470018268,18045⟩]) Kq
private theorem n1SB:pageRange115 2409754 2552407 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2450ce18c813c39c1addb0004de4ad21c66eaed4c5b7cb814580026b3df9085364b67abfa70d0df400133ab448119aa03a4071940d56f00098dbc63efcd0d4da7900aac6fc0004bf0f51eb266560ff3f451dd0480025ba038f5932a5b46303e43c3800012cd64479c9911eeba083d2f9e70e295ee32455cc4c5b0056b80c32506e4a880b1dea603ac2ff674eca8ac3525048f) Kq
private theorem n1SC:pageRange115 2552407 2568398 1 1:=
 shortAgree (xs:=[⟨283744,4409,2568397,180684180681114672116,18640⟩]) Kq
private theorem n1SD:pageRange115 2568398 2674576 1 1:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x22a1501de3ac3d13ee01d000519f1f10ce7fe4c04888efbb8d40028b10987db3f8478d40af2980f400144bfcc3ed9f866ba53fecb906d000a1f2961ddcfa5570f0d39093e080050c2a3260a7b4ac4a8fb459c00800282aa993053d1e28488bf1db92a001405b749559e4b8e4be64eb498a0009fb0ca4954ee278f67f3e0c6f00004f5b7723f274f8bbb6b2981702800276f44) Kq
private theorem n1SE:pageRange115 1179639 1511614 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 67 16 0 9 0xcbe5e87beb1768f1ca6d9881710bd6e38f27bac42e1312b4f2c40b549db63ef85fe335a99f7559960e5906e5c4a7bc0c609fbb2c1d6bb032bb46ee54fdaf7ae0863b1b49617f957e357268ec690954275cd4e8ceeca9da537af7511a60d9e9155b0676e52d5d1dedf9c69ba2d11d2c7f6bb12806070637c5959edbcae82af1a0592ff76) Kq
private theorem n1SF:pageRange115 1511614 1697369 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2e2d401a980dd56ded557a7833ccb171ddfe26f2947237fcbe53a199704c858fdb98145727dfdf1e9c4ca3d865447e1a3f3aa581412424da63b41f2eb3eb72a87d43a4715a2693138e19971f357d589843efc49d329854cdce4cf89db24782dcc4bba990c0a8fe7247be5c97271947f8f26345f88b738ebdbb3d5b35348c458b182f5e779881eb8ce4680b64c6b898a176b4e) Kq
private theorem n1SG:pageRange115 1697369 1863568 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2be542d25b9aea06c93a71e638df1f5d1e142726b49f4bb12e4f11c27c0b80308b2174b1c83ea6aa788dead75c0383bc54585776308883b46e32eae2fc190850ce5ff32dd59d636878d72da0a5d10af0738f08b0e99b02edb645043b9714c7a9ff04873cd64a45d3881b30bc32b4ee45ce5026a582ae65c0a7c3a490c94983c27f34d0fb725a032eaa346afb2eb293e1a2bc1) Kq
private theorem n1SH:pageRange115 1863568 2028371 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2656c58533a4d5fbb2eec1583de6a53e62298faad46e52cae18ab1ea647a813137c824a3998713e6558f2c9e53aa892bd01fdddb7de1c29c785302a3b444d0664c7a771a7414b3ba08952be20640620f3d9c2580a39d9364a9a90f53ac571ff14e7207bceaea3d4a08740d1647361ec27c3e074b4b6a32c3648dfa61d3b5b469ed39ec675c621901079b44d9b8c68f51cb75e) Kq
private theorem n1SJ:pageRange115 2028371 2192220 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x26da4832eb89d996b84420da42e6b7269e3f225b3b9843d1d64692129e19af51e56cb2538f65eab434907033cd8f8e9fd304434e5149f194827c5e6dc470a9a0aff454cf268c740bb8f377a366a483d3b42564c864a023b89b331a5bd15adc5b0f68c5a4ff80e4e3e8cad7cc8e9821ba1b2cc7ed4826a14616a406d344485d91623ef44934ba2e6d66955ba4aa804af1f36bb) Kq
private theorem n1SK:pageRange115 2192220 2344206 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x23f54aafc5da59bdd7001059478a1b1ec2531df3ade30d0fa1029237ddc8f6128f77e8949240c4e81491ad2247ce94302159b6a9f0e7909c8cdaae3fe49d4eff912795f29b84a45eec71f324cd4afdadddee6c6c7522bf2396592573947129f144fb639d14371c828922e795802e5e6dd91c6891a6638b48d1aad45c973de2d8df440c9f367a440e068ee886e91f86d21bcd5) Kq
private theorem n1SL:pageRange115 2344206 2362431 2 2:=
 shortAgree (xs:=[⟨279866,4499,2362430,172900502233595819057,18409⟩]) Kq
private theorem n1SM:pageRange115 2362431 2510044 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x217ecd6870936c8e9ca048004c99b70b9e69360474f5e431cb000260f8a85a333954dec02bdc22a80012e91cc2d1998949e93b82ac0d300096ce46170cca3fb18f987f3c230074b29d10fae634f014b1b74a197037a55e6784e93098949996ed2e0d41ad2900e421d97c52ed79de4cbbef0ce93874618acb9555da302569d2e0634935411d065a423ae29bc2bda542f24536f) Kq
private theorem n1SN:pageRange115 2510044 2525741 2 2:=
 shortAgree (xs:=[⟨282689,4409,2525740,179081595859637237821,17170⟩]) Kq
private theorem n1SO:pageRange115 2525741 2662183 2 2:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x1f5dcfe9a4328f19b2e7f000513e4cfa3e7d96cccd9fbb56ac800286d0a873f3de03aef281675dfc00141bb1c39f9eadd6600f68e636b000a062ee1c6cf35cf07c92d632ac0004ff4250dea779d336cd357181500027bcc186cd3ac6541198de0f3580013bfb843549cdf353aa80b00c7c0009d087e19f4e2d8c63d04b319b50004e099d0ca26f5e08263f039cb000026c77d) Kq
private theorem n1SP:pageRange115 2662183 2673407 2 2:=
 shortAgree (xs:=[⟨286341,4409,2673406,184699260609710558122,16114⟩]) Kq
private theorem n1SQ:pageRange115 2673407 2674576 2 2:=
 shortAgree (xs:=[⟨286370,4409,2674575,184743943570506874562,16318⟩]) Kq
private theorem n1SR:pageRange115 1179639 1499846 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 67 16 0 10 0x1c1d3cdd4e272334186a6b0d2dc58adc53e3776f6212dd6d0fd84167bda6d94f003f1a16a38d58c2c0cb0a77b7e0f73ed1e7ec30559c95fe56e5cddcc3b50b71e53dd755222fc2ae086f3e7d893b9df33332cdbd7d1535b6795deba65dc7b10aa40d8ee4a8756bcaf7510dd35787431e5d76c52d5d207a79c644f570aafd0c03af2806071489c5966cbec8c8d1bae0192ff76) Kq
private theorem n1SS:pageRange115 1499846 1672021 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 67 15 0 10 0xbe1bfd8051a828996bd3539998354bfdbfacbba890ea339e25379932fec899f817d9c0cd2d630113598e2a8cad3f56a2221a49f3a58133989252cd3bf30a6bcc932302aa931984ae9cf2ff1264aaaf16b46c35301811c8d0f1efad62b2fb04a6aed8c97e414d081ee4b54b3bd1c2ae958b97bb74d19bec47fdd8f2403c6f98a17805cd225e9fcad6248256b01988973cd2) Kq
private theorem n1ST:pageRange115 1672021 1832816 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2a824251c99e362ec34d39df37eedf60ea1012f83ae3318e074ed9bad8db1dd06ce276c43f3cec2075cdb1d5d99382db13f9203e7e7913a66c87fad15412fa162fd994646b9d035cf3b6ab607c6a1632d58af8d8e69ab3b8b60103219a31b68aae9449fcd42cbdaf6812c4e7b8a637a13b4fa695ddad9bc05349d8753dcf2fea7a3433eb7a3e00365673500c127e93b99d3aa) Kq
private theorem n1SU:pageRange115 1832816 1991372 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x276e44ea35f3d9a8571679523cc5973d9224f75e2fbeba0b9bca71e1c559e2b1171ee814d34b14f4528eeed9cb4e8834a1b0a46d84e9c290767c4683843df32521ba04d3459503acec9428e1d57740cfc7be98a0f79d35e6a1630dd39611814bd8c7a7b4e8234514d866ef49e24ec0308a3d4732f629d5c2f13c703f4b7d4cf1e739166750a6150b88e09ad0448d8f19c4151) Kq
private theorem n1SV:pageRange115 1991372 2153751 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x23b5c792dde36e2f5b8700cd41ba2d1f0a3a5231114eaea8bec64a098d08c8d1c27fbd2052c302e031502e1048398da17d15ae9f40d7418a8098ba4274697fa085189871b69683fe079211632e9d7a0164fef5f0b29fba4a968f1868533fb385ced60588fbe51ca898b9ba46fe0dbc35982bc7cd8b656b4581c98a4d7d81e3f95a3ddf6f2c9629af3bd25d9a4e868ab1ea941) Kq
private theorem n1SX:pageRange115 2153751 2317095 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x1e084a3fe81e1ff9a2dd584f46b64cf10a4fcde5c64c1a5c8d425a31900834526ed542fa3766862814916f19c180930896c4cdb1ab54c1d08aa7ba0c949432dba3a754f56d8e444dc6305de4812b1ea5665a485070a23274831922e12e51bab6f03763750f717437a90dd30c30db2202961b286a7a23384824f3308a9da3dce8d542cb451d763edfee439faf7b6386aa1215c) Kq
private theorem n1SY:pageRange115 2317095 2441183 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x1deecc496a282c74002e886c4a7fbcef766131311628e0b3bc436251f5077c9300a58ecf2f3b73be1a127f613bea9778136acc0c96a980c892f69a0024b758a29c17f3b20006048f91500125a6ba830e9f84e30430245755818f2c954c6373162f598171219103d8695ab4e2dcf565aede0b08f9ed9ec34aae10b7a763eb55685847850304e654307f5f005cb0af029a39d4c) Kq
private theorem n1SZ:pageRange115 2441183 2484935 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 3 0xefe66802d6ff8eb4dce840025eac6f00a661c1d376a7d5e31c0025b1cef006643b6ecaff8aeec2c382578d6) Kq
private theorem n1S0:pageRange115 2484935 2599784 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0xee7e770e3c13674a1a4f40027ab67ee7e75f9a736b7969851800278b5cee9e74e54181cefd8a76800276b50eebe72be6e90f54cff5b000272b39eede70970bb37014f3b400026eb22eefe6e707619f939646d40026ab0bef226c4aae16b7ace711800266af4ef226b3819922a80575a400264ae9ef426a25b54f41667aee400262addef426914e2151256f605c00260ad2) Kq
private theorem n1S1:pageRange115 2599784 2644903 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 4 0xeeb27d0241650d2daab3c00285ba6eece7b1ccc54b0beaefd000282392ee627938011a60519cdf00027eb7eee62782306e508fbed8440027cb73) Kq
private theorem n1S2:pageRange115 2644903 2674576 3 3:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 3 0xdfb280fb590305a622ec40028cf8fde7e8028edc050a1cceb80028b78ede0a7eb1e2fc5b9a6536400288cb7) Kq
private theorem n1S3:pageRange115 1179639 1498706 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 67 16 0 10 0x1cb7fcd93705bcc102442b0b2dbca2ee81e3be53fb85d079a69839684447bc7f024cbaf44cb21ba8c0cb0eacc005f74e4763c5c75a6855fc5707760f57b58ea96518b04cc7afb2af15b0dedd8d4bcfb8fcd72d397c953e2087e1ebc7814d5c65db21aedca8b8bc4f7f54be732ce888f3817685346ca5a1f9f7fe657a849eebabaf28662b4761c811ec8483fb86c11fa934c5e) Kq
private theorem n1S4:pageRange115 1498706 1654371 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 67 15 0 10 0xc055fb337acae3748b79d37193e62c3edf8af1327de2b151313518f344c317f62df00a79895773d3318a826cbb5f3f2da46449913ce532186560cf3ff1fac536bc099e46d30182a05cf8df069c4064e9bd40653097fa89d47def2b8779fab05f9d98b17d48cd841edddca9d2d54158ed8a97ae8fd9e9ec24f90cb20a1987989177be8de85e9d7abc5a2cd8cb818797385e) Kq
private theorem n1S5:pageRange115 1654371 1803218 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x277241d73029e4597b70d1d73707a3456e0c7c3354b78bc67acea9b40a8a4f905402824b6f907306748d827ad537822f472586bdf3b1f3a26b3f92b3dc0e71f36128948feb2803541715c5e05ee62ed547bf41b13f1a7afbb0d1023b02764581d801a9f0d27ed597980a05b7d39119a0994f2685962e7ac008afa761e3c98bea7633a93d79b9fdbbbf18f0d04026539198980) Kq
private theorem n1S6:pageRange115 1803218 1959740 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x23b2c467668ebd512c42214a3bce772092212ab876113af6d48a39da8f590010fabc1dd2b77cb19451ceb8cd49f2877932b6dd43d05fb3e07515464d9438577156b033d8a49ed3a256934361a327b1a541592934f51cd8dc9cf30bfa8695e6a958c0479ce4b604c9b856e6de37484dfc6f3c6715292654c2702aafc2fb4971b9df382511455210f57960d6b103150ed9bc6fa) Kq
private theorem n1S7:pageRange115 1959740 2118059 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x1e2fc6ffb1e02373a0fa90c540a354fd3e363ecd8fddf46dce066a01ce07efd1a59a8ef8c6601c6459cff6f9c32b8cb74a420bfd8e5d02ca7ee146019c619562cd59c7eba01613ef60b02322eb695c4cb46e6f8cae9f3db98739162c73580dbc0a9f6564f7bd5c4d18a7f4e0916904afcc2ac7ac676168c4f4ce3fe6fdcb3751523cd71f1b12254e5aad50fd3b204a71e2581) Kq
private theorem n1S8:pageRange115 2118059 2267948 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0xe2d24ba603e47ab5bef6c73a29b2be05649a93511591c0e7f071a260b6e056488888f5c5f3ac97871a23f4fe19647651a51c4af4d0ec6fa21de7e2de45234c991d4ae79686da1db18f08e42e1a5a1063d863946c219849f43e40a2e7ad228e7eca86a21557af5963e66a531226c18168682112abed923c2d717ca75e9320c66a0cfdcf5ee39f529e7ad2bedc4c65a08d0d) Kq
private theorem n1S9:pageRange115 2267948 2281042 4 4:=
 shortAgree (xs:=[⟨279679,4642,2281041,169881490385794086920,14293⟩]) Kq
private theorem n1Tb:pageRange115 2281042 2419793 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0xc8e65f798921ab586287c33a4ec50c9065d516602080c60f3431a4ac99c9065c17936c297bcc04c31a48830d06e5adc2626443eb7cf82f2463c7d11e5869bdfe0056b4ea42d241af5d9ea55f94406ebebea9442b23d223d9ea54c2cb27317a60a182b23adbadb62538bb4c2ada0254d029238951dc9651644611e26e8249027234896de024f3f0b3565b5f5fc8252307db) Kq
private theorem n1Tc:pageRange115 2419793 2450376 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 2 0xc80263892281e3fe2b2a0372563c7c82661a28ecd3681342b435a52c07) Kq
private theorem n1Td:pageRange115 2450376 2591312 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0xc22675f6bc55defd0ae7800278a4fc2ba73da5658a56c0fdd000274b97c35671bd575d8c7e164f800270cdfc3e26fa279630d08d971c0026ce27c48e6d885e31ba567815c00268f6fc5326b6f08c98824fcb4c002650b7c5d669567969bf393bda0002611ffc5d66849d422bb9b9ecc00025f2a3c6e2673eaad15f11908080025d347c77e6562eabefe44b234000259b87) Kq
private theorem n1Te:pageRange115 2591312 2607368 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 2 0xc19a7813e44ba9db296c80027c907c19a77048d9b5f6f8773c0027a9ab) Kq
private theorem n1Tf:pageRange115 2607368 2674576 4 4:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 6 0xb63280ff849760dc46f880028cf8fb46a80d76cc3314b89d180028cb08b45e7f593b1fa9c09398400289f76b46a7da57acb3bfdf77a000286daac0fe7bc90e36411ef81a4002836c9c17a79ed7ddddb42efc900027ffe8) Kq
private theorem n1Tg:pageRange115 1179639 1518496 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 67 16 0 8 0x82d5f4af3726a86c71e1ac2cb95cfc194f9b2937ce85e4078a6105b7ce22383c7a9e73c68a25decb042d0fcd2193e075029cac9e8145d8016241a93faeebe594d955a726c2bf4ae5b24a06f6b847489eb7274185f255f2267c4fb197a329d594d491bb32a7ae7a975d3b85743ac97871a9db94b342) Kq
private theorem n1Th:pageRange115 1518496 1651229 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 67 15 0 10 0xb7bffad337e506a0820cd3699321cb7f3f87e2650c4c2d18253498ec6bc03bf629728eed50e772d3298a6bac879f41779c32fa99c37d311868c7d003f242898254a2044592f9831b6d68ff0cb2ad3dd279e5a52e9805a8dc2defa1ca531bac587753c17e269e27feeb07123137458d558a17c636ebdded64ea45785b480758917a09cfa33eba9126a4fe801e2587976e79) Kq
private theorem n1Ti:pageRange115 1651229 1788932 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x2325c19c86a580818c7d71d536980723de0af52b5e60445be3ce91b11db922d049fb0afb16f9702a738d6f14cabd81ee9ad84136e22063966ac0d6624c0cc86acb7215175727e350eb9383604ff101b402ce96493d9a5e83a07901b3d8f7f4872488c9e4d17ea52f680660f95b9cb3b6304ec67e9e69cfbff0f4abadf18dd1aa74337afd5f99fd2bb6ebefa0543d1381977cd) Kq
private theorem n1Tj:pageRange115 1788932 1942626 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 15 0 10 0x1be44421705b14273352e1463b48c2e3421f43248ee23927d9ca19d6e7473490eed889b133cf39ae7bcea1a83aab870b31a705c515fa83d8744809df943484e801d5b25ada9e939b352f3be1813e0c36ade4ee00f31c99437e5b0af308237947fb6a0788e2c6ec05284eeb237f31fe05df3be7061de0e2422865ff99f8a57a91db379dbb16660f120c1d3123cbe90eb9b8d70) Kq
private theorem n1Tk:pageRange115 1942626 2101408 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0xb87635e6fe29a5f571d00b4a0109fba763457c4091ce6aa03cb31fe2e7bce2329105a6b5a86de38b19faea7bfce308a1b46950a93960b01f72f0c38a2e3a73ad8ba70a2ccae1f2eb1c9662bed194923246a60cac1eea72ce3e29a2506d49875763caa9ea633d2522759acbd003083790a89e61f4d692251227cdcf7799644a69e1db5daba230dbbc64a2a29f14a51de10b) Kq
private theorem n1Tl:pageRange115 2101408 2249670 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0x9d86493ca1a354d6e1080712253c59f76471184cc312c160b86f2213b3a36a44e5f8d888b6bd2b06da1d3a1a36a43ac157bcf738caa06da1af05a3e64270002a7859ae90c6b218a68a6e63ffb2a4468ddc010c6921412fad9e3dcd636da5a93078867210018b0c63ba23bc3ff169d74c65a0bf01b3863978d7a7b98912efc63a07deab626378f010be311116d86220440e) Kq
private theorem n1Tm:pageRange115 2249670 2264021 5 5:=
 shortAgree (xs:=[⟨279184,4638,2264020,169232408353974615997,9983⟩]) Kq
private theorem n1Tn:pageRange115 2264021 2415821 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0x875a5ef4fae4b8088d34c3324dccc875a5dc302693d447672c3324b95389fe5c8f6a82a96cdb6ac312495da8a325a2c481ef08801c442ea44ee88c1657ca2c3795efefdb42ca407f69392556a59b1f3ae8b3ac2aa3c1049576530d2be5f86eeb07028a37a12971a50f46888164d4ccfc26a33b0298f64edf48ddc3eb5ae4424a2fbf29a664d0e8732d44e3cb7c74a2c3e3) Kq
private theorem n1To:pageRange115 2415821 2431712 5 5:=
 shortAgree (xs:=[⟨281837,4515,2431711,175550616775394486861,8977⟩]) Kq
private theorem n1Tp:pageRange115 2431712 2553621 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 14 0 10 0x7e967104dcd68988c81d80026f7147f7e6ef92b1e5190ee2680026b9fa806a6cecd8c10b143aeac00267ce0815e6ae141e4d9ba75a9400263fc6826268d6671087d494948002602ac826267d095b53a8b75be00025e41f839666cc486a595043ea80025c592848a64fcccb6dcc0c328002258f42853e632c8ff3ea6cc1e0036a558f2853e621f717dfac5cfb9436a539e9) Kq
private theorem n1Tq:pageRange115 2553621 2584905 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 13 0 2 0x3e713a9092227d665156c0013b8a47dba7312a3c361f5efc2c0027342e) Kq
private theorem n1Tr:pageRange115 2584905 2674576 5 5:=
 shortAgree (xs:=ticketRows 297991 4409 68 13 0 10 0x39dd4080efd8693d796a4001467c7f32a7fbdc6a955b216e100028aaaae6ecfde76086d00577fa000512705cdd9f827988c04a20558000a1e31fd053e8fa348c264a73f400142f067a867b50f8347760cda5c00282896f50cf48fbe82d4cccafe000501413ed29e5013c980bbe54db0009fadf3da53c1bc913da228a9f80013e677fc1277305da008e63d5940027ae62) Kq
private theorem n1Ts:pageRange115 1179639 1560133 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 67 16 0 9 0x117efeee5a48377a3485818717ce448de5f6e67e252b9c543a2c34bd72a48587b15d78d07236463d6165e0efe591fd4c6826ad71c437ab092e95f13c63e7ca2501bbd5413c58316ff44a6e2f22d10b21220ec644c08b4d2a5818f81c499c5f13bb6f05fc589be2f6cbb90e2ddbc98c59e12f92b67399957d91b9faa49a65f2f1cf154d11) Kq
private theorem n1Tt:pageRange115 1560133 1701892 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 16 0 10 0x8063503e4087433824ec67e00c0001ff816dd714f4ff3313999bb9400007f4b6d85a7a97eb074e065da0dd80dfac2b4c32ba7d71a93499317200007e2327ce42bc7c1764d263b185d185f62807fad283105113118a75000057d0d0e367ea4e128e4c461a7ae2435f268b5d8a2816f8e52e1838cd86107c3ef2d62293f35b84ba60349221f9efd1edb752bc2faa92c17ea36) Kq
private theorem n1Tu:pageRange115 1701892 1837581 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x84d0d587f2b54b0943bc70283210e3a396a6fcd90eced1bc32283a14e7a43fb5b67f3ac6df0e20c6c7ec7c3d650810e99b3d2f82a422bf3ba17d8d63a06c149e08eaecc4c136adad0e69ad35881dd18755ed3096693966a9c46064bc31aaac6258d53e9a83a5813ab890c40e8ba634f6696ca60357f92eb131040353c9a2ce4) Kq
private theorem n1Tv:pageRange115 1837581 1981828 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x898941ea22415294d29e78f60e23ed339983e28eeeca59dfaf1887d7a2ed48f9307f29076ff1220389f79e0fcb5b10a29d8b2a87ae838fb158fb9dc3e07571a21d4e92f3963756060f71d32d886ec31569a9dc87913d8740d6219d9717b2229e5a30f41ccd0e85efc00837777b93c3ca723c0a15a6c732052bece2cf11c50f6) Kq
private theorem n1Tw:pageRange115 1981828 2135266 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x8e8f525bf1107f3fd1908253863856be56ba2558bdc62a05b8c8d9ca165de6258d971908088de34c4931b62f969fc4b39fef408cc24ce70f16e2c422c87ef126310ee27cfbb25fdb4b09f820a8bc55850b0c5fa5c42bc7d1f2e2cd5be3734b0b6a70ad1f05398aa66ca32d5790c202ac7b0a9e285d722a2d449bd98a91e8015) Kq
private theorem n1Tx:pageRange115 2135266 2294851 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x93c95cee63ca930d60948c110a4d6367868c27e448073a2cd9592eeb518abf962b6a1cc8a73ee49d7ee35fe08cfff071a2656f91ec20fbae374a0b51be8897ce458a00bc5ba1b28786e21e67790d9bfe699ba41e8c1b0869bee40f6f3c30de19f7b06a215e6d8fa20f1361a0cdf491a084577e3c62de7c64c9a9a306620d560) Kq
private theorem n1Ty:pageRange115 2294851 2459472 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x99308aa652511a4700e0961d3e62f4b34cfe0f842e836a5525698392bd558c65a03c0d294572e5ed6c7e9e333c413c3324d940972001d2b84499a800c292503a5a2b9dc6d5ea556542ea44edc95f662a31ce5c46d10b29026aa558877dffa624a38c2aa3c47894ce6ebca3d49339b0a28dfd1a512faf68c10c8a4d826a341c4) Kq
private theorem n1Tz:pageRange115 2459472 2596776 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 10 0x9dac87cf6bc388b350009e7e9e74af53e24c8e0b5240027640f9caba54508c2ca6630009ca1de70ae8692e835fd5a40026ecdf9bab737ef7f0db6970009ac51e6caf2266e0f71c180002675af9aac4a3d668de453a00098e85e68b288ac47869a3400025fe7f99ad7d71ddaa6d362000970b9e65b7435537174f7c00025a51b) Kq
private theorem n1TA:pageRange115 2596776 2612032 6 6:=
 shortAgree (xs:=[⟨284823,4409,2612031,182364528999764460519,0⟩]) Kq
private theorem n1TD:pageRange115 2612032 2674576 6 6:=
 shortAgree (xs:=ticketRows 297991 4409 68 0 0 6 0xa04091dfb6a0eadc2000a33e3e7fd5b5de8cb495d440028ad549f9067aa8fa9cce6a000a1fc867c7b9501b8e828d8400284afc9eadc267cd742c99a000a05b5e79b63c736fb5747bc0027f90b) Kq
theorem n4S6:LocalPlan 620 9 6:=⟨298000,113164,1911096,4409,54413439584413527124502,n0pa,(((((n1St.join n1Su).join (n1SI.join n1SW)).join ((n1Ta.join (n1TB.join n1TC)).join ((n1TE.join n1TF).join n1TG))).stack ((((n1TH.join n1TI).join (n1Sv.join n1Sw)).join (((n1Sx.join n1Sy).join (n1Sz.join n1SA)).join ((n1SB.join n1SC).join n1SD))).stack (((n1SE.join n1SF).join (n1SG.join n1SH)).join ((n1SJ.join (n1SK.join n1SL)).join ((n1SM.join n1SN).join ((n1SO.join n1SP).join n1SQ)))))).stack (((((n1SR.join n1SS).join (n1ST.join n1SU)).join ((n1SV.join n1SX).join ((n1SY.join n1SZ).join ((n1S0.join n1S1).join n1S2)))).stack (((n1S3.join n1S4).join (n1S5.join n1S6)).join ((n1S7.join (n1S8.join n1S9)).join ((n1Tb.join n1Tc).join ((n1Td.join n1Te).join n1Tf))))).stack ((((n1Tg.join n1Th).join (n1Ti.join n1Tj)).join ((n1Tk.join (n1Tl.join n1Tm)).join ((n1Tn.join n1To).join ((n1Tp.join n1Tq).join n1Tr)))).stack (((n1Ts.join n1Tt).join (n1Tu.join n1Tv)).join ((n1Tw.join n1Tx).join (n1Ty.join ((n1Tz.join n1TA).join n1TD)))))))⟩
end
section
private def n2Wa:List Node:=unpackNodes 1 0 11 20 64 1 15700735 0x12a2ab230ec984e82c520abb92691918e8258e8c73f4c74c7aedc8c8dafe9183802a39dbf8b5d244fc3c8c51b005726c73c74a16d7e46419e8c8b001c900101a3d231f86d24618d1d9d149a98576f026523176415d10b9558e971257918da9dd2305525473a9f523a464cfc9187483cae89779ce8ad912c8c55d3791841aea7487f648e88f73e9d11df123a239ea47446f930e8000788001aed43a233c2e7446341ce88bdd39d1169f73a22aff2744516b8e88998d1d11203e3a221a3e7443e6f4e88730e9d10d2433a217c607442a7b0e884abb9d106eb33a20000074400000e8800001d1000003a2000007448cef4e89169b9d0 (unpackNodes 1 531 12 21 43 41943 30337294 0x340d9f5d99fffbaebcfda2575e7e282bb33e1d35d79eb38aebcf3c2d76677aa6baf3af6f5d79d046aebce552d7666fec6baf36cdf5d79aeceaeccd0d4575e657debaf3173d5d997b78aebcb637575e56ff2baf298975d993631aebc9035575e42a92bb31db655d78d013aebc58a7576622856baf0c1235d7831c4aebbff7c5765f020ebad79054aec9c37948d0f5f78731f172ce9534aec9185bf802b91ea570e926186d2312e5bc91600000000 ([]))
private theorem n0oV:LocalCard 620 10 6 361000 139815 2014380 4819 126951645814392368289595:=by
 have hp:localPageMix 620 10 6 361000 139815 2014380 4819 0 15700430 n2Wa=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange193:=ShortCoverage 620 10 6 361000 139815 139815 139815 6 6 2014380 4819 126951645814392368289595
private theorem n1OJ:pageRange193 1310710 1717128 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x1ee5a4132f10cb852b8fa15a0d19c3c15847818683298a13c0a6b199ae7585338dbccc5a675e7a9575593252c70e2318f2e894785d13c0eaa262914614422d75a5b5e1bb773b9524c170442d8c53dc57845217d9f771697cf67829989451759e2441442ee252ea2771a510f4965c3aa63a6baac3c5aa40240a21742f3de933fb9b87854af45e4c0c423053708d7ca746f76c154eec) Kq
private theorem n1OK:pageRange193 1717128 2006196 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xec9936087f35101a734827f07a72cfb424ced8268d5f6000de9f81e2251d6a531b0f9905bf564afa7cc76d623a9d4bf81872ef8fab9a325d9d54d5eb0b2dbd5d57db7226f78968739947e46cad2dd90267bc899ea571c6803fcbb28e0f2a75d33d96ff9486fa6d7f39499f0b1e65d7bcdb524e1b6b67fced245e997f7951f601f9286bec87eeb48a163c20a393956f2b79a9754) Kq
private theorem n1OX:pageRange193 2006196 2301006 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xd13b4bfa57225b54686575588c71373f6d280fca3d9db2701f9b7a2b2e5dfd747f577990fe6451a86d28925f776b5169aaf20852560ea9b021d106deeb4359c2b35db234ad56ae85623f51250452d489b9643b5a5a6a0e018dda53ecccb0750bd8024668a819e87715cf338ab92213860e52081ffc8cece13ab79f2e117a57aa88167e45dfabc4e17adbea0bfae17ae011f1715) Kq
private theorem n1Po:pageRange193 2301006 2542852 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xb56d5defff4fdcfabf9b445a9b340ed5b572c8056bc99ca341916a68b5bb6ef5b7254905ff5b48904489926caecad64f978bee3f5ddbb90ea5d4f8cac5574b50a5c17ee901f5b095b4db2b15589ebb7510e27e5596c2531eccceb5500be3ec8a32838659e93da8739d54ae53611283ef60956324800cd29b507546dadd68abecb57a9025df3e9538db891a9d862d4a15a2392e2) Kq
private theorem n1Pp:pageRange193 2542852 2605884 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 3 0x2f15d8a952dcd0ffce42992027c33bbc5f60700b4c955770e8746c9d4152f17d7cc0c50a2353310d51b270eac) Kq
private theorem n1Pq:pageRange193 2605884 2852881 0 0:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xb35b74c898f98c559189b000ae2042c79dcbf768a817c3a4228de2b1bfbb08b70dd88e13cd4cf227376aab856c22dbe84e67ca6f9ec584ddaa6d74afa96e60fd7090f535529362a8b34acbcdaf9cca469a7995e60d329ab8fac09697416f88f797cbc133aa4a932b025a0f029fcba074bb4ccea8e9abbb73670041cf1c2f31660326a2a426f22d9374fa26d50b3470124a83622) Kq
private theorem n1Pr:pageRange193 1310710 1677609 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 9 0x4289476818aeb9d61d6502af19992887eb8d7298cac473fd017d5632146d114b187d6c10e782f2a41a9c622c9a29f22cb94e89c718eed8f51cc0d1a440d453e12b825ed3ea8531597cee88ebe89505b7c85aa37806e272eacdd23630f42cdb20f1b6d670c385a9cc64aaa17decc5d1ec5f65f3848afbfa4e244254b501310d0771e368956bc3) Kq
private theorem n1Ps:pageRange193 1677609 1956782 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xe91f326665c98012b54957d4776eb7a13cc252fbf4aab7dd4025e1d7843e6972ea89ea2c3ff455b296a745367a794b1dbae74eb07a9a6a571ca33bf9e32a44f5e4eec28f17494e70c677e4049f32b512be806632e4f1bafc4e65325a4035522064737492a6cf163f5d48ebd8c0ac570efd7e481ad5bffa792228fe58013a7abb3ad86a0eafe3b480312ad7276e4a436b29a163b) Kq
private theorem n1Pt:pageRange193 1956782 2251785 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xca5b485a678a5e054e8f66d089702333dd18076c1467fe1d9d9afa1e21fc69f43afc99fcf8e3c7116ac85a0db5fed056c4f6c01d20083da6a0ee4dd0c33f51d7e36a1ca658868a8207bf5f94f53bcb0238e9ee9da08201591da5b3b71337618da4fac48147ed4f7919ce53eecf94e9f05742019f4726e3b136e8404ce25787aa97f27b2557a154d20cc01970d8b6bc1f89e4b84) Kq
private theorem n1Pu:pageRange193 2251785 2543529 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xb63d5dfee0fd03a6825ad4589b3ea2bc256f0b0355dc3e6a34111a65987bd3f598541ae6d7c7a71c436978d9af1855e4b0c173d8cca1396ba57a65bbdb558b096103b67f1e65a0944592e6ed4cf70ceb3e5a28f5d63249963c90550ef84ef34067937e57a90858adf5d3ab0b85d1109a6fcd5a23a961c9a74c64b975e82743aeb5588cc5832ae529a8a2f41957832c5b822c6b4) Kq
private theorem n1Pv:pageRange193 2543529 2762776 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xa7d36e4cb23b5c6c1155a360a8a05e9f4db42405661999cd7c0d829e5a5a3636bc382697376f43fb34aa68cca8d8daa044a46925608de4d2a960c0b259693a04f350adc59a8338a47936c6259bff6810968b05920c9a8a82cb18965e430305237c4857326a1b472c235933647fb9f529c14923a8320bafa76285c22e95792109247c9eefaabafd8105af7d9bae3ef391aa745c9) Kq
private theorem n1Pw:pageRange193 2762776 2852881 1 1:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 3 0x2a0ddd3337bb4315f28318002b8810a73372ca1c65284447a8e384ac429eaa15c2232f949a2261228dcaa9c5f) Kq
private theorem n1OL:pageRange193 1310710 1648240 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 9 0x437c46dd0c98dfcb4d4c5aaa99266f85408c92d9931823f4b37d4d3158e9183f17170f46b80d4e31da9061001a326e2afaabf55d44055578acbf4a3c5cf44f42e84fd81fd04f713179288933188af61ab32e055d0ce222e28b72f8b0e24f7aeba9b17f8dc2e59b07e6f8215e87ff5d7fe4d70d84cae1f1d1a8c23782749e0379c8a3651553bb) Kq
private theorem n1OM:pageRange193 1648240 1923004 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x1c6fe5fefc8d1062d39a1f2e0eabddbc9dcb85345b1944baca3e5a1cf6c871b595fb5299f4e43e6944aa390ff6f17f29d482a97fe53ced99467064b9cf7a4edd45bd4e81ef2bf26cdcd463a54495394c2c6b896a42e4a1b29fc7e1191baa894cd2233b28d6e358bdafbfb21e877a9c51bee429ad269d7861c16403e626943243e4bd598d0d32c31447722c13f3684e1a9eaf99a06a) Kq
private theorem n1ON:pageRange193 1923004 2205506 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xcd7744e45f6ceb3a980cf6b4869d06fa9d0a90af48b952f893da8a1305ec70140626ee346761d61a69082e5ef2584f9958fe2eceebe771a2204fcdd0453ca23fd6aae32e05581a7fc7773d84ea410b8930f998bee029f8681dffb387cb8ff807864b337fe7c6c973e74d8a33aac225d091e9fa9ea072d32333d5178c778dac5577d87896ff8d44c70ade6e812d14d09f29db8ae) Kq
private theorem n1OO:pageRange193 2205506 2476621 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xb09d5911682ba2688329d438972932c4ad6014df0e2100f776d6c2590b3b9e5560875977a46cd3415a294a93ae4554f22cea65293aaa856424b548be7b518aa81ae0437235657e91010ac8653d4d66e6e5872ec515b23cb3cbf514d1b03a509d5a47cf55c8d58db0fbd2ccacde77bc49ff29b922ee30bef3492f50e845f79f3e46d48a18ab374d1cac2cc087197a291b1a21e24) Kq
private theorem n1OP:pageRange193 2476621 2491365 2 2:=
 shortAgree (xs:=[⟨341674,5359,2491364,399083365812347326156,22606⟩]) Kq
private theorem n1OQ:pageRange193 2491365 2706944 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xa05f6a271738461f8acda342a537fe817da3ca5952e63a85dd8d0a90e37a4f967bc81b5d2befd4a932aa339be926d969bcd211f08994ed24285d0ba4356375551c7f66590774829fae9e8eb58519d21fba7769ea91ca77a43a3ad600acd7c770551d1c4729ce5e28fd57b2dded79b1bda99d17a6f8aca3f55d916cbd85923d10045e9adf86c40d714b9805901d0af4112a67715) Kq
private theorem n1OR:pageRange193 2706944 2800830 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 3 0x277fdc4b335c29eb782464ddaabcbd98a36f06ae0dfe8d75d0e364a9347e60e5b253a0f2b9a8303e8d429cd8f) Kq
private theorem n1OS:pageRange193 2800830 2852881 2 2:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 2 0x9be774d071fc6a6b039b6000ae20426a9dcd071d44557335cbc04ab3021) Kq
private theorem n1OT:pageRange193 1310710 1623256 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 9 0x43c14667ecb969e098b68aa618c4d78f338bd0c4ffdca311af5d4730b80f21cb160dda3a27e6f9bb8a826020b647ea29d5da7c7bf7b4c5589cbe598ca0344c1c1a5a46f53205b1117699d95978843889863e161553e1a2dcf053a510d353743138cd8717c2458e822a69a1487fd374e4211031824acfea580b42285870a6e33384b3609547b6) Kq
private theorem n1OU:pageRange193 1623256 1892447 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x1ba9e5b5bca2f0019c88c92bce702f3b534ae4f4464d9cf54d26551c738e785394bf94f146f015950ca3380d7ce771276fbc4787385b0c49346e67b9d49a4ac1ff60e1a23d28324cd968f3e9948e327061ba814ecbe4c1acc657dd9910cf73d5c4215619d6834fe08ff312063ed621ccc2580dac6689a561e2e3c387681eb56f81c9570cd855c47ac6f6d132e2edd87edeaa193ac1) Kq
private theorem n1OV:pageRange193 1892447 2159688 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xb54341843e1a96cd5a78869883d11f064cfd560961eacfc633da1a080f6c3873d70edfe1052b820381c8069d712d4edd31bfe2256c2e46039fb3f4d2f93979a4a39cad0a63c8047d35cf3cc4dcf2713b90ac9dcb1fd1ed84dd6b9350071514a30699507e0798c9f641ccc211d7245b495301f59dfb05db9331123ffe3bba07eaa7c2764b8f7134be14096430f444f225a9d3f94) Kq
private theorem n1OW:pageRange193 2159688 2445208 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xa40f56c6491bd064c3d4c5a6953e5eb10d5253640ec339f315965a4de14ad6f5267a75e81a884d6958491b246b4dd40f869bb8d1f3e3615ca3fb0ea6134e18e35882b46ce055648e262ec0b52fd07da47ed07234d54231808b0bf4a128b4c043d1cdb86d88acc86c2cd207f1a37558d70cd5b2a24e3abe0545e66b1fb8a31aeb06ba876ba6f9ad0ecc81f2aabccda61aa216798) Kq
private theorem n1OY:pageRange193 2445208 2708343 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0x8b2b6a44a6e6d2ef92b8333ea54dda4d459fb1f646fb966948ccaa8d7bb9d6565e8b4215de6bb0af496a1a6fe4dfd8f1f7ca8dbccfe9e52127fbc3942761a9c4de640737ee34749e371e509d81db065e1d1b710b11d274eee97075f40e3bfec19b3ad34629c4052795d736f6698fce7a123d132692619d235abf288085a6e9f76442988a96832d62cb2d0e899a7eced6a25b2e9) Kq
private theorem n1OZ:pageRange193 2708343 2740018 3 3:=
 shortAgree (xs:=[⟨347320,5242,2740017,420384514509504038778,17386⟩]) Kq
private theorem n1O0:pageRange193 2740018 2852881 3 3:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 5 0x2271dd34eed79a6ec78138002b88108843727a2e68e79febc8400aac0ea61ef5c58677649093d8860ddaac6a787bd7031d1181dfe80b2a376aa232a1f0dbbfc51dd9a9e943b8d8aa4aec) Kq
private theorem n1O1:pageRange193 1310710 1622748 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 9 0x487e46659b9a925c575896a598c2db96278bd48c45e39c394fdd4430ba69334d164436a5b5345ecb1a80604d1a766e2a54f0378e49a3aad894bec10d128c4f64eb2f84fb69fb310979489a98f88c2a9131480a63bb61a2e38bd693f0e6ec7505c3c6b8a1c2459f096f12616c2caa83448ac481824aedf66349423f12160f8c42cda757955bbe) Kq
private theorem n1O2:pageRange193 1622748 1879581 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x1ac565975aaf2589c7ee832a0e570e36a6caa8cd6a5fe89d43b2509c410b709a9447101daf6665672c9c37a7f4eba5267b3737c835454ad9286d9ba5e48a494cc2bf587a1e1d5238d82fb3df3c8c4527e9540e0aa2ab49aafc87f1390c9eca268988470156534c65b03231fe2ed66d41700bbfabe682e8218ee3beaebe600ae27b2b564cd3c8c592c6f123dc72b221da06a9193536) Kq
private theorem n1O3:pageRange193 1879581 2136762 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0xa40b3fd6f410ac5c66be2688826ae6bc04f7d7701d9adf0c2de06a03453b0e13c32611719cee81908127f6536d55ce8c135dde8fd3fc2a011f7146be3d383106e25be3ca5ad7f87c24ff09dcd7af169776cc23e95f91e925bbf7b33eb63095f159ea057d678a2b327fcc7b07c6ddd20247d5f29dbefdcddd3030a59271592906496c7584334afcba48ea4a5747e4952589d0d8b) Kq
private theorem n1O4:pageRange193 2136762 2422440 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0x90c75511fdf83c29febfb59893da9e36254b95c51b44641ac6561a48543926f50bb153024de7c291574904f7e56053a52b500eada333f95a23a27b98174c70669c9427e522e5548cc45e64952a4e3022172234c45b622cc4c9a5748a04550654c86a8a6cc899e06920d19a08331ce13988b9af21f44fa493443468e7b1fbfe9b26aa8604768c0d0811291af81239d71a7210deb) Kq
private theorem n1O5:pageRange193 2422440 2601872 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0x7a556266a5fd03c48d9e74789ece3de95584ce74d8f6ed7b8351e2774c77b4d5ffdbf7d334985aa04649cd7fded357b3052478257b55b11926f7377f835d98c3a57e0c66b334549ae1bdfe0d71a29487c0d87405d152679a77dcf5b37969b1ebfb3c8143e98eb7e1c2564752cc75582927ad0ba5cb4287c157437341fa586984b5a895a02e1f0558b174469c74b3b8d6a252f59) Kq
private theorem n1O6:pageRange193 2601872 2721406 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 5 0x1bfbdacff044c8e6be1258d1a9867defeed1ce78bdd5ad7d11e6654857277f767bd6279b03e6ef9d332a33463cbcb349541b6915adabd18f511e97f7e59213fa1d3a157cfc522a8216d) Kq
private theorem n1O7:pageRange193 2721406 2852881 4 4:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 5 0x1bf6dd358f61da2d9aa3e0002b8810dc6ae850269f8191b392a0015b0eeeebd72124bcd7ec34b265376aba757762b7fd91ede813c931c1b554fb5fbd6db66dcb3badd857198d5aa0216) Kq
private theorem n1O8:pageRange193 1310710 1672772 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x248e63aa6326847f46752b55ccc321ca0bc6d50d905c740905b2a6991db7a6088ca7e9575fcad41e9d47316a575e27178ad18b3c3dc3d99a806160f2ccce2c46df500758d1e11500c06f1db60454859c1b49f670e4f0f97d7d0bd3f89dc898e4fee0720461b2f1f6f91cf117966d9867c2a0b8c2a5c716f7b0a1cf349b9f279c2609838b4145f111c2aa3fcdc2bc2df1ff4415b576) Kq
private theorem n1O9:pageRange193 1672772 1912393 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x1607e5e748c3af7ef89bb72c8e97242d714b59073e8192e02e72561ccf515f2195a75356af0cd22e54a238c592cf792939f9fd9ba1e695f93a6fd905b18a4e553f67761de6ed7264dc4dcbbd9c9553addf22be44bbe481b2940745891dcc7b7e40655490c8935a6fef3a122725e59ef18ec56bacc6a3b9205fa423936753b09a4ecd584d2524c1db47d6367dc34303ee6aae19eecf) Kq
private theorem n1Pa:pageRange193 1912393 2165693 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 15 0 10 0x7ba141fcd4944e52fef6a698842ef2023cffb4d7981080187e1a2209e91846b3e1bc6704a14907df6b280f61e1facf1ee4585ef5e32e36049fe7458ca73a94897dceb84d0fd8047e12c24ab4e1ab218569bb37a81fd1f140597cd364404746db5d42057e67a8d6a7e14d082610bc13242d2df59e32afa42f323ca9b4634ee19477c8773a22a854c270281cff696dc1a5a1d7581) Kq
private theorem n1Pb:pageRange193 2165693 2403317 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 10 0x2f7da9d39f283ef139a18aca4957e9850549f5cad6ba48078e560a46f82cd16a05e58e91f7b2c2c0ae11fb4fe68b4f0b061a8bbcd3f315708ee8bb4a3a6f296700d82618742af46fb79afa52f7cc03024a3e4c4553a31247dc6a942fb66c3893d390adad159617189483f7a4e109c2f8156c8894cf7a45a312f7fe205a3834fb5c43cc25dd351041623f9395ea9a9aa2178e7) Kq
private theorem n1Pc:pageRange193 2403317 2445868 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 2 0x2eb0ab6c60fb5b87bd8b52d24aa4577bed533a96ffc4a07db516524e865) Kq
private theorem n1Pd:pageRange193 2445868 2678511 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 10 0x274ab409eaa2e20ec07e119551bddd3f0d97b9a3a6297cf7601242869cda13ec7d37f072e27bb640909400d7d09f62c5fc05430f778fe4849f18c29c5b0cf77362819fa6092394f156351ed7d5e957e07dba54c1182713b3acaeba266b2c2c479553889d34e5ada3b5ad2f820f666ba57243c9896dede8ac6b8d8a1c31471b9a264b77e36f455f62e38bea24ceddd1325870e) Kq
private theorem n1Pe:pageRange193 2678511 2738481 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 2 0x262db6431af574421d2439a75392613595a92d4cd80d5304b28cf29540f) Kq
private theorem n1Pf:pageRange193 2738481 2852881 5 5:=
 shortAgree (xs:=ticketRows 360990 4819 69 14 0 4 0x8bc6e9af4746856fcfb5c0015c408467573196c5b42097c6a7374ac7aa6389b8831d0c2ada463ae9b95566e51fb5bb1225fdcb81ede04d82a3e51) Kq
private theorem n1Pg:pageRange193 1310710 1733771 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 17 0 9 0x2487eaba0c9a8474052b21a748a574fc8217378059158308eac1a2eae5a00c7ae2a79499d5119baa919d1885d9ac72af71bbd2ee56862a519671361c6c6a8320331928bc2fea318fc9e663346262a96fedefc2ad6a098922969eac5b3305a5a5b21ddda9f983388715e4557463477569fb4370b97e7d4888844d0194f609790d3cf079782e4) Kq
private theorem n1Ph:pageRange193 1733771 1957147 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 16 0 10 0x6650bfaed07152f7eef94eee8d0000cc33f23a3e62e4165def1d8202000197b9b537ce4fedb92cb33a724400032dd7ca94aeb93695c95a739760000658060e7b3f4b8859b29ce43540000ca7b958a9922de4e6e501c19df000193ee749968002af0d498375a2c107f26089d0e89f9648d19226d318e578248b58e8b15cc7b3d521cd7b37000248ca6f041020c19cd2b41ab1aa) Kq
private theorem n1Pi:pageRange193 1957147 2227865 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 1 0 10 0xd1a7e8cf070172d30daf21fe98d11f2258a083508769ab218ee3d09711d866c4654fb9a7211f2ed00fe3d2337dadcc15a320af79cf98865455dd77c5019f204c2dcf2ef1b16e587e1942051ff3e9ceb265a3e30ef39d16019f8f09ce3658f38c9a2a9651fe1f2a29cda96757371c64b755fa1eb6dfcd1d361e5dd3e8bebdf61e4395) Kq
private theorem n1Pj:pageRange193 2227865 2463741 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 1 0 10 0xd60a903742fd96bfbd0d2597fcd5c9c6777f2174283d69a561ded544195e286b0e7aa565a4f5a2d4bf3d8dbfd2cc5a9961a48966d473ebd6838d6b8fe961a44b8dd4280ddfa7b087192d5d240db3d3a29ae54f9542f28559239fbed31e0ed3e8fed519ad54a331c9d2aa6cff021df02dd5b6a2d00bd23189e596c3813a45b3226e4d) Kq
private theorem n1Pk:pageRange193 2463741 2505303 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 1 0 2 0xd6cdcae8e2cb27e3090fa63a56d64b6ef0cca35af33d0d25ce1a) Kq
private theorem n1Pl:pageRange193 2505303 2776096 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 1 0 10 0x5bd5cbe794d892e7ecd92a5c1f5b42b61c72e6e5cbdcd4a9e4445ab07e6522b01f6f18d0296c695a1f2c3f66b8293080cba8f48e59d725a5891b41b978cba8b8a1598ee5041f4d7535b8c7a87cb3590ef6b4b4d6cc1fa921a81229d88b594ae0a2dee50d1da7a79fd7f5efef48e36993a119272ddcd7616b4223463573cd1426b419) Kq
private theorem n1Pm:pageRange193 2776096 2806779 6 6:=
 shortAgree (xs:=[⟨349603,5262,2806778,426180141586147098869,0⟩]) Kq
private theorem n1Pn:pageRange193 2806779 2852881 6 6:=
 shortAgree (xs:=ticketRows 360990 4819 69 0 0 2 0x2e9afba520c85dba740015c4085cb06c4c89b507682401ab1281) Kq
theorem n4SR:LocalPlan 620 10 6:=⟨361000,139815,2014380,4819,126951645814392368289595,n0oV,((((n1OJ.join n1OK).join (n1OX.join ((n1Po.join n1Pp).join n1Pq))).stack (((n1Pr.join n1Ps).join (n1Pt.join (n1Pu.join (n1Pv.join n1Pw)))).stack ((n1OL.join (n1OM.join n1ON)).join ((n1OO.join n1OP).join ((n1OQ.join n1OR).join n1OS))))).stack ((((n1OT.join (n1OU.join n1OV)).join (n1OW.join ((n1OY.join n1OZ).join n1O0))).stack ((n1O1.join (n1O2.join n1O3)).join (n1O4.join ((n1O5.join n1O6).join n1O7)))).stack (((n1O8.join (n1O9.join n1Pa)).join ((n1Pb.join n1Pc).join ((n1Pd.join n1Pe).join n1Pf))).stack ((n1Pg.join (n1Ph.join n1Pi)).join ((n1Pj.join n1Pk).join ((n1Pl.join n1Pm).join n1Pn))))))⟩
end
section
private def n2Wc:List Node:=unpackNodes 200 0 10 19 64 1 14947340 0x7ea6ac8fec5b647f17c723628366449bf564bce70e47818e25a3005c00f6e81c8fa99d6445d3e401b8a332d71d49c8e1a61322b2784cadbbff91eb988c8b4b1e6479bb372350d9464bbe0364b0b48e452f5aa5a2565600db604c8ec0266464487000867bd2d50af4c8d742e32478ab4c990f0f91c3f53c88cfb9994648d4c930b90649791e324b61d99257c74c92a38a64944353249b361924a1b8c9235d06510bc73247e961923b980c91becc648d03e32460759922c5c4c91439e648920a32441399941c858c90c3ee6480edd324000019200000c9000006480000324f21f19277b98c8 (unpackNodes 200 106855 12 21 40 38104 27917360 0x52c72227e95a4b13f4a5db89ea518144fd275c627e92a5313d4913589fa453b44fd2039227a8f70913f4733989fa33fc44f5182ea27e8acc713f448e489ea1f92c4fd0c82a27e842ff13d4145189fa01b444fcfba7e27a7b94713f3c65889f9d5c144f4e4a7627e6e90113f350ca89e996d444fcc0f5627e5a55d13d29fe589f931fac4fa11d08facd2774646000000002728212d99e160c8c66438322195f10ca ([]))
private theorem n0oX:LocalCard 620 12 6 298000 120333 2050953 3570 72542134359139641749691:=by
 have hp:localPageMix 620 12 6 298000 120333 2050953 3570 0 14947034 n2Wc=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3ch:=ShortCoverage 620 12 6 298000 120333 120333 120333 6 6 2050953 3570 72542134359139641749691
private theorem n1PZ:n3ch 1572852 2237921 0 0:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x3631d2db12fe765b83029ce2444bc1b0428da8659be4a51967e6a213e0ad63f425ee6e33513771355f502b1a738c9ed7135a8ef6be9e3ae07db97b9cd4e456a3bebbcd3fee5633d0d11cfbe693f2c99b478b84a3099d9eb2e1e52ffb0c36e9570b55d814e5b6e7baa9557c697e10190240bf06eb79fc64498998daadd1adf586af3584c5df463fc11cec8f86b426b4f19885b) Kq
private theorem n1P0:n3ch 2237921 2837911 0 0:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x2ab95e7417823d6f90814376569b2d5ef6ea72105a175e32b09b4aa6960b5777009b8cc76fcd5b54d5d4b24859edb5c9a348421a1d29d7daa1f2eac94d9bb108af3d78e52a3de4f29c97f82c49bf8c72642e45b1e7a6ad0ec9215dd1cc2404a16fa311992e29c665cac94bdda13e89b0ee8bc93758b2c6d52470cf30eb273d944e47eb19b06ea027bb402aee86a3e77a30db6) Kq
private theorem n1Qb:n3ch 2837911 3209491 0 0:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 6 0x27ef657969fb5362a65e500061f2253137269d27a8f14af56ad4a305b2398598dfbc594803d7f2f4a0d7a84350f2c4871a802f9c4a596618b93f2a7ef60f89ed67c16a646bafa5a9e1d47cafd8c2143d45153ea9752c4e52) Kq
private theorem n1Qd:n3ch 1572852 2179937 1 1:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 10 0x6432a37dd9c25484c13129a4850d81ad1a85677baaeda12190abea0659971bd9f5b533b1b22bc67aae27e81d9c4d6747b5b9a54bd93f8ab41ebf2974b59af61b8971907a095c22777771e20e648c33d37b898b5eb039d299e763696be9941e0b6e1f4cbfc70e52dfbc251720217da6410532f89b48f88367927ca9eaa333d5192d566a22d618b23daa9c90bdac4a04b4e995516) Kq
private theorem n1Qe:n3ch 2179937 2777395 1 1:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x287fdd45cc8f9d4cdcb71b6854c2653f82e0701359a3f13a255ab296b9aab976b7661199b33f70d6fb143b0156b1b344a3efc26ecee497b89e01aae5d5869e8be27cab5c5f3cc4d15a5710abae62d28eb81187be34a5b083b8095911baf181a5b993d16d26b1a6322aa0da873dae7768c18968f72d741353f426dfe7e3cbc00ce945fddda46696b9ec3112a9f3d8a6fa22127) Kq
private theorem n1Qf:n3ch 2777395 3209491 1 1:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 7 0x4a23caf5e07bc312057ec000c3e44a4b3e49e6b9ba62bb922ea9160620523371a986f95f1cdbd1fd402f2d2a9be38894d21df776cb6cac2971bc94ebec1d16905b2b0dd4365f2b507ea5c5dfb09f3cc342bafaeae85898c5432ef40c57e3de2a994ddbbab56ca) Kq
private theorem n1Qg:n3ch 1572852 2162770 2 2:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 10 0x68b4a2d5651b211a0548399a840145aace83890b891d154746ebca0363970da9ed9a3b0af953215bae07db085ca4e72396916734aca622b01e852a75169a96e3b43c840fa98c2276df71ddfe62fe1d79ef4f1866b039d015d7e1b965188526e9baeb6bbfc703825e9e250ca8f7891e625b86f69b35be8756927f0b5e64877ee80d506a22d62f463db49c1c63be071f74f995516) Kq
private theorem n1Qh:n3ch 2162770 2743565 2 2:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x271d5c9e896ddf011f1ed35f53ba19467edb2bdfd2468efb699a7a8e537a93b69484fcad33cc63f4f9540475d795b22090e210ab7ff897a89c349abfbd7f6630543f31e9b83c64c5ab5774eb6ef24620f7e343ba30a54d8eb70f57030c343f85732eb155236e15fefa94bc94fbc38f42658968e37db2f453adc07e77894f8324e9458e0f8e16945b4f3b76ee17eda6ea1e3ac) Kq
private theorem n1Qi:n3ch 2743565 3209491 2 2:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 8 0x8ac395f00b1b71932b63600187c894234ca7004b383a5397f2530c29d5e1d5e3f5756c5fd3d3622a885f5815190315d94f441dd2faff93b2eb4359231861d1d18f0f00c4b6c056de3047cdc0944a935a30bb7fb5e2b3122e5c15f1054befb8fd13b52df57996d3b46eed7dd38edd013f1db7aad4e1) Kq
private theorem n1Qj:n3ch 1572852 2156472 3 3:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 10 0x64f5a29b86069a104a596994839edda3128287fb3175fb0e3e2bb201bf56aa49e97071059a2f122bad47d40cdc76e71196ba66eb28298aae1e675574f39a4878db679a19ae9c1a766159f28260c708cfac80eadcb009cc957827495d66d36b39fbea57be86f731620364f4953c1911223293569b0a7c8e00921e4c4e7707571b9d4c6989065d723dae911060227f5974b995516) Kq
private theorem n1P1:n3ch 2156472 2736750 3 3:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x243b5c7db3084ae9589b335c5384db27f6da30a25714bd5a3d9f828c495957d688c32798da8a690af853f178d024b205b5d01835b136d7a49c0536895d7ef035da2b916b23c604c3f53598ab65fd31780f86ca462fa53e05aa0756b0e7caba01311a114922e30da83a91e1c2b802fc0bde8868deaf6f11d3955802595fd8aface5456457844e937f8af03324f0d0a6da1ccf1) Kq
private theorem n1P2:n3ch 2736750 3209491 3 3:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 8 0x77f395f4b80d6498e754e00187c893e06c9e0d32b6bf6dee9b52ac1bc99e1263c5dcec4dbcb3a5fa855f0bc4f9f3144c708a41c9e839939ae8c027d49854859066433abceabf56c91142f1c02522dac5ff44a345dab2610a205ded7bbd1b820e2c72ae1573cc51ac6ee0e740128c9bdd81b6aac045) Kq
private theorem n1P3:n3ch 1572852 2134754 4 4:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 10 0x6032a1ca95aaf3a5e8e9c990824b858f22805b320124eaf31beb89fe48d69609e1832c1159e024bfac87c7545c3ce6f5b2e3b9f9a3eb6eab9e399e77289a156dd4e42c7821ec14760dd5f80260fc7cf64233666ef001ccd4c874c962aae9d4b43ad8f1be86ff476484e506d97d79d549133af39b2cee9e76929fa1375870b6c1ed466a561ac2ea3f9d341a001ead7ab4a99885b) Kq
private theorem n1P4:n3ch 2134754 2704697 4 4:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x1e61dbe0e1312f8f170d5b52528a70fde6d5ac916f332483915f42853e7876b668945a55ba4f2304f6d3beb345d9b0d6fb8cdd772b5517929a21023f7d75e43e18429b8febc644b5caf2e52b233605a144347dce2c24d46e9e6354c6738db415c37a91291fd42d1eda84bd575abfa5906a9da8c8272b95530d0d45ba1d7578a4df448d676a868fbd2093d924ecca269a16cca) Kq
private theorem n1P5:n3ch 2704697 3209491 4 4:=
 shortAgree (xs:=ticketRows 297988 3570 68 14 0 8 0xb9e32d1b2b471f73921d94e30f912bb5322f04741a0a66fcf1462ffc99c4bf1827b8625c8b554153daeed1ecbf30ed977ce1d8e02775822dfbcdd7ab0528ee95ec43276d97aad0a7cde5afb95b3cca53edbf6571ac192be1eef243194f5a934f98db9ab27daeb1ee895775fe3f81da19b22a3689) Kq
private theorem n1P6:n3ch 1572852 2147679 5 5:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 9 0x13dc28933bf73b83d5ca6e6320c55e57f7a07c9cd34eba978f2adc802a5d72527968dcce44b1c2a66b49f352175719c38611d567a058ddab0797eadde22699cd86afe2858fc7051da1ec8cfc98aec66b012ce0442bfe73e50a6cb65af951b5bbb0fad0ef91c387fac1b948c03f4eb96283a7bca6d70cb045e4be04d961b01ee70f4e1abbfa) Kq
private theorem n1P7:n3ch 2147679 2714574 5 5:=
 shortAgree (xs:=ticketRows 297988 3570 68 15 0 10 0x14dadc121c505b2abd06fb5552d79aae1ed79a85f9b872d15a9f5a8831e5b99672128fbcd647ff2af6d3cd37b10fb141a42f980f09e9a7989ac701a08578208b17ab2f27a74684b9222dc3ab3c057d7138bbed662d24fa3c760d552db336e22f1e3cd12d206ed3e6aa895011a2646df0079de8ceeee22c533b7fffad889a07d4e244d33921ca917ce78d946e49f066b21977d) Kq
private theorem n1P8:n3ch 2714574 3209491 5 5:=
 shortAgree (xs:=ticketRows 297988 3570 68 14 0 8 0x74432d1c64f21bc25fd614ab0f9127c57235bfb0858887841146b006b97f7719a21577ecc47cb493e2f1255838b0fb486fd5a55a1bd982ae10a98b53067f5fe3d3ee365a97b2d2b9e917efc1a39d7f15b7ac69722c25da9636f3251ba1c4fd92b2dba2b3d2b9b92e9cc30085ae05adadb22a547c) Kq
private theorem n1P9:n3ch 1572852 2194899 6 6:=
 shortAgree (xs:=ticketRows 297988 3570 68 16 0 9 0xa907f9651efcca266269217dd20002a2106d87bd7be5c7c98a82b0f40012810338f614c7c3eeeb89ff1f100049e1ff4a959d93f924ac87c741dd9f2700222412e3c2455aaa1e481da58e9a52493d59d2963f2c00767722cf526319add9f40a0f7cefb1d0660cefa96b75e3e78a21cd3bbd670f2036af651faa029587b7bffb409b55c9) Kq
private theorem n1Qa:n3ch 2194899 2766106 6 6:=
 shortAgree (xs:=ticketRows 297988 3570 68 2 0 10 0x2e88dc6af6b9a2d439b12a35192df5afbb8e57478e79a9a94d022d664cea467065d0a1f4a864eb2cd1659785153d1fe9eca77cd42c3e470182d7795d89e52694bdabaed1c4f998caa6ea3325aca6ab2a6cb535ddd3334a2c24de58aa94bda3fdf3535a4a24a3f291aa1436d2a867838b4a76a320fca98d5840498fa0a30e6fa24f67) Kq
private theorem n1Qc:n3ch 2766106 3209491 6 6:=
 shortAgree (xs:=ticketRows 297988 3570 68 0 0 8 0xcafcdf35591a0a1ae000c3e44b2bdbb469753c08d894d30d9d4c89ee409662cc6e2a516bfc37b18465f152c1736e153d2eefdac395f040218ecbd2f606b7bb5b052c95592b97ea82979ad0a60beb4e076001791b325c4b0151ef1db4c3b9b801af09b92b1d30) Kq
theorem n4ST:LocalPlan 620 12 6:=⟨298000,120333,2050953,3570,72542134359139641749691,n0oX,(((n1PZ.join (n1P0.join n1Qb)).stack ((n1Qd.join (n1Qe.join n1Qf)).stack (n1Qg.join (n1Qh.join n1Qi)))).stack (((n1Qj.join (n1P1.join n1P2)).stack (n1P3.join (n1P4.join n1P5))).stack ((n1P6.join (n1P7.join n1P8)).stack (n1P9.join (n1Qa.join n1Qc)))))⟩
end
section
private def n2Wb:List Node:=unpackNodes 1 0 10 19 64 1 15272518 0x3063c63243f9cabde26be2bd3518d979ee31fa4af7c5cbe2fe22d5ae62da945c737b7a7c507c165457560c76b6fbf8b49237c2006b000cdd67f16471bf893b9ab1ae9d8255be095f149cbcc68920d18f639ffe2ab249f110b2731a0b65e3939387e25a0fd299d55863a31b4fc507643e232430c718520634bc7bb1a5b2598d2bffec69525b630006b000518bd8d271ecc692b8c6348ef731a440798d20440c68f3f363472cc31a35c4d8d191c2c70b9866345511318001a000136dac688c2f6343e6931a1b5658d0bb92c68198f634000031a000018d00000c680000634f038b1a76d018c (unpackNodes 1 510 12 21 44 34831 26412992 0x587f5e552c35f92a961376953b082d4aa5820aa54ec08a52a95fb58953afb514aa57b2e654ebcdf92a95dbf4953aea7d4aa57226e54eb80412a95b220953ad3e8caa565f4254eb16852a9578c7953ab4b74aa554f6a54ea81fb2a95277e953a88164aa53c6a654e9a92f2a94b1ca954a4467ca9d17e96552859a72a73f8369549dc1a4a9a70dd52a9029527c6198080c53356e18e1fd9b0f88979e04a63283518e3eb7c1f11f1778f88000000007b3bb3e2 ([]))
private theorem n0oW:LocalCard 620 11 6 298000 119426 2051339 4104 69478008752331386313229:=by
 have hp:localPageMix 620 11 6 298000 119426 2051339 4104 0 15272213 n2Wb=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3cj:=ShortCoverage 620 11 6 298000 119426 119426 119426 6 6 2051339 4104 69478008752331386313229
private theorem n1Px:n3cj 1441781 1945367 0 0:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 9 0x1baea607361561a1de09d1f31daf166c4796a7e443a1f937aa47bc746b8db3b652e33517a28c8f0c1e99c5549729592cc5ce93cd98643c7906e3ebdd90244954c3200979960e419ae00973948f9ca2c28d69cc3898f4690f9dd57a364e832d0aeee827a379973ba800d8b8b4d2fbcb6519458cc628e360142287eec51cc47bf41a94980c26) Kq
private theorem n1Py:n3cj 1945367 2445567 0 0:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x2fda557f324fb7c640f03a374aa1fd84eea410d507ac23ebfb117248710b4854e25866e24e7834b08891de916084a5283f71056f169de58a8bccd32ebd1b0d335a2351f7172ba447f6b856a859119d2157be466957217291cdf33ecfd55b99707b7cea85052b6e61f9dab7193fac89bbe46987fbc533dfcdf0b12d1e41dc6923423e717797a26774bc9ccadf3c9e99a9e6855) Kq
private theorem n1PJ:n3cj 2445567 2986130 0 0:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x27175fb75d7523ebd44fc8da5b21234006f4c34ecdad0e310f0652cabcea343760ea975154dab7463015e618d559b8e48401b81c27b81298abb2529845b7947b0eef1470b913f544b9f551ad2f75e3897629db54972942a4b73565a823879d7c692a071543c5b5bdbb0d78f2d5df095dac3729ebb22d11d77076f5832331ca31ab4dc9b56c7eb3ba4128454c683d0cfa61aec) Kq
private theorem n1PS:n3cj 2986130 3031186 0 0:=
 shortAgree (xs:=[⟨289923,4104,3031185,222601534449313500755,20191⟩]) Kq
private theorem n1PT:n3cj 1441781 1923081 1 1:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 9 0x1b30e5d11366051a169cedf01d58086be39584da1e3ca548d017ac7296fdb55e4e25e9c34ed533201e51bd9fe71c691c9a953feb4751ef7866c9381db32419f653e914196da23e9a93fb76878ec81342c59586b308e867b98dfe5633b22acb5fb4ef2be3599312383968b1871cebfac23f518c461cf8e11ee27a2d27bc81bf83da9317f5b8) Kq
private theorem n1PU:n3cj 1923081 2402059 1 1:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x2c90d4ac8ea6fa49d9f88a31494e15703e9cff61066f70eab5110a3cf18bac34ae4419eeb87ae882b1918792610da38cd02fd0f4303be56c893cc3232d0d673ddaabd886192b2431e7994f27f460f0ddc1913cbd5120cf48c9e13c6b059406b68b3fad390125469d19c8617bb3c52b59486827de8233804d50df98006e9ae2633a3d6e1194ba6305362873a04eba9959df408) Kq
private theorem n1PV:n3cj 2402059 2923080 1 1:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x268fde83cbe2af71f264f8c859348f369eec050d3595546de805d2bc909a46d72071934b09de4d6c53157be5d20eb6f5e4be088a4305927aa89a3691fda772332aac2149ea13152aa9f494ecbd8b25c0218fff88e3288411aeb7623ed15d51d4eee706e93e50953b9af0e1398520e9c14235a9bd606be6d67ff3129d3ea70f499e4c41e15d56acce15d3b9109cbc51e2563fd) Kq
private theorem n1PW:n3cj 2923080 3031186 1 1:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 2 0x24a3e08b92fb5f2c68e530075c812322c6fc5033ce308141a046b2d6b85) Kq
private theorem n1PX:n3cj 1441781 1880747 2 2:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 9 0x1b662569c05f8c14055809eb1cb2aa6f7c93be28e42ab3e6ce37966fba35d5ba48379d604cb56fec9e01b403a788190bd1652acc130b908fa6ad311e47a3cae9d3db3cdb43963a1a15617b508d646d949baad0d388d6657ce605022e81edb4b09981e8a3218a9118a1e8a579b1467f9625dc8b660925a23fe2688966ad47c8820a9117d8e2) Kq
private theorem n1PY:n3cj 1880747 2338480 2 2:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x2c0dd3798c38cb22dd86e21e475d5f6e6294d1fda103ecc1d296222f5efb85546c66fb635e5df0f4ad111e97e114a194a455009f102825588611bef434fe6d699c5165cf03aa341975f87a678ffba85db1a91745a6a02776ca0138cd242ff82e6d278d00fb5e3ea089a91525af13fc8e8666e7ac0633534c6211320b2d631c8b2a3be8d3b0be5d5c52fe324763d4def9d5e43) Kq
private theorem n1Pz:n3cj 2338480 2858085 2 2:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x23d9dd4b34ca3140f02838b85738c93102e285d01dcd51d8cd0a42acfcc98856d416abd2e3def3224e95019a4becb4a57479af6f447a9258a4da72838d95af67fb345b19c09c250d4094812c2c9ef7236a9bc114db279d6c9f2d5d6b86be8a5794b9c6a93686a5323acbcc079a3f78f4513389810f2b73d57f5e4f673d7d900a384a9cbf56f2a3da89c7732a655e117247e87) Kq
private theorem n1PA:n3cj 2858085 3031186 2 2:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 3 0x431bc1197ab499b255d2b00eb90246152df7ff5628942eb6518d55ac50f1866f33c4023bc6907f0063ac828f) Kq
private theorem n1PB:n3cj 1441781 1806007 3 3:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 7 0x1d79e4b483bc4b2fdc3ae1e31b8eb67b309151120cb5df294997746bca4df1be40f1dd9d2692cf22e3c1a81057f3b8ebf654051a5dc0bb8e067a67620be3433c231f42aba8e634193c938e0c8b601d7864866cfca8be623e265276292c59ad8d1e4879a8f981c2d) Kq
private theorem n1PC:n3cj 1806007 2255891 3 3:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x2a4fd1ee3f8fc99206b8cab544d825676e880949508752fd6dd56a1aef5afd5405e46eb9ef8b3356a81078ec5dfe9e99e9645d23ebb2869c8126faf92ce78cba71746b29b5b413f434992866c410d212fd695e699c9ee186d1ed32681d25b5ec34746cb0f10b46aba97c2dd3ae17e5bce67c0761edb625cb1f658a48d1a050e3d739dc09c1e6521b47cea61cd9819e71c3e5d) Kq
private theorem n1PD:n3cj 2255891 2757213 3 3:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x223e5b647d9c7ad9de64f93b5424b913aad324296a22f25af7896a944368d9565af3d8e0b57f646870943b084970b0cfa72d4176e3de736c9e9faa4ead76717e7acf5327211aa4db3892fe6b3470b2c5cc02b810ce260b9e98ef562319ac17cc22fb08e52aa2fd03fa945b25389128f71d45e927482701d39f32d16f67b16dfa1f479767511e95f80a06cb2eb703d6223118b) Kq
private theorem n1PE:n3cj 2757213 3031186 3 3:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 5 0xec77046dacfcbb3368e6803ae4091785b7e357ba75ea455f643596b6443e11bd03374362ee5317d190b25a49fd75d62ab1a3035f88078b7575d510b72e338c783563bd5cf4a3aae082) Kq
private theorem n1PF:n3cj 1441781 1822023 4 4:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 8 0x75ce936f4fbfeda44a59778a6f3519f0124785bc05147aa1f25dd9b2c47814990a99a48cc00a03b88f06aadee20163d8b43b88fe706cb2389a2aaf8f2a8db3a3b3e68ab92488d265fbd2643a30197ed528abb4f7a2f18d339a18d8ab188bce437b89e28ae61275a9b6e27d3aff558be0c69a8d17fb54) Kq
private theorem n1PG:n3cj 1822023 2258350 4 4:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x25d151fbb321155e8fd732b944eb5b38b2885bdb0adef12c8d156a1b5bca7d3407553e9407e70834a8507ae5d6979ea0d49f48959facc69a812cb6dc04e90c21370b5a7c5fb453f670974be6dbe50a34b572aba99d9f0630c48933812af02e6e77e06cb8f2c6e667c98212a854fe5b3f937c076ae2350a4b6106873c41899293d93a41bdbf5a54cc6da9f3f23d4f1e81c8264) Kq
private theorem n1PH:n3cj 2258350 2758392 4 4:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x1c1a5b6b3cb3e20c0c09713b542deee47ed33c3c740c5d64dbc972945bb748365ac164ab1ebbbcb470d43a3fbccfb1010f23c27414cff36e9eea09f94d77742c6b00d6bdb11aa4dcbe70326b38a934682bfa1318cf26116483eb5628be957bda933648e12aa39c401a93a40a2bb0fc061b458925e0a419d3b289e0782a539c522247b52328fa967f4542be5f00efd62231da0) Kq
private theorem n1PI:n3cj 2758392 3031186 4 4:=
 shortAgree (xs:=ticketRows 297989 4104 68 14 0 6 0xc56f046fd2873b14346dc002e4091be9b03be8fc8e47a1deb46d2e25abc012fbc9db34074832ec06a2d5be7cd56f39bf5fb9d253b954632c8aabd04aeb84e1f11b18961345c2bb96fd226e38f009f177d22a00a4aae833) Kq
private theorem n1PK:n3cj 1441781 1863483 5 5:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 8 0x72f895056262313f2779279a71bcea177e4d3ba0e7c027538d9e11bc08e8e1191ce1a9795f9d5a0e76e6c952a3c1a42fe8bdc0f13d1e5a3a9ab45e9f488fbbce113afe4c70e8da693ffa9cf639a5fd25e0db7760a3319ca29b2cf8ca939268e5f72bff8ba645ee30bda2ca4c1c44881887ae7e98791a) Kq
private theorem n1PL:n3cj 1863483 2288809 5 5:=
 shortAgree (xs:=ticketRows 297989 4104 68 15 0 10 0x1bd75293024c0517385012c145d950eb2e8e08852198bf5d1755b22460d7c23434d891fa4dbd11e8aa90c3d2c2ec9fd0340ceb9b0e70653a8324f63484f1b67451cea4e20eb4a403ffb326e7230521991efe99b59f9f76bda6c935cac17b868844024cd4f66bed8789942d179d8be49f3265a7890f6eab4becce6241439207d3dd3b1b97999e5a1b73d235c98bae9eb1d0810) Kq
private theorem n1PM:n3cj 2288809 2798614 5 5:=
 shortAgree (xs:=ticketRows 297989 4104 68 14 0 10 0x8c6ae18694e61775df2d0a2aab41593cad94685eac390e8e149ba9e13a985ad11ed05979908c17494a90e5f9d62c91cecd16bfd22e28dfa83b84a42ec0d61328a09fce200d8a768a9af82b8a732187f9a98708d1a695ceb626b1a2ed01edd36e7a520a5da60be1aaa3d9c7cbb89369351aa51ef2c8aea2ea250a11aad5acd14a46384d3869baacaf1183226bc90e23a816) Kq
private theorem n1PN:n3cj 2798614 3031186 5 5:=
 shortAgree (xs:=ticketRows 297989 4104 68 14 0 5 0x7abb04735238a2f330408002e409178a702270d208c9d371746fadfd087fbef9f166c3161525f0868ad2ca67feaf1bafaf8e6ffa07bc612c59cb870ae99a13035994018945aab86f0) Kq
private theorem n1PO:n3cj 1441781 1947062 6 6:=
 shortAgree (xs:=ticketRows 297989 4104 68 16 0 9 0x660dc1959f919a0a7d921db5b5000196fbc34204ab77bab7b274d15e64fe55e2a6584609dcd79e49ca07d00079417fb39c93e8d13079070328e9e6a4a580c66fa17d8efddb9b78c9adf5915184eb0ad23c1ff7606bd572ed6e4133500fe436ba4d6341a8c38dd908eda5ddc0d7f4a3088bc680023a4ee32d3733424cdd0a0e51991fba) Kq
private theorem n1PP:n3cj 1947062 2403132 6 6:=
 shortAgree (xs:=ticketRows 297989 4104 68 1 0 10 0x352dc181faad40e2088b52559de9de73de5a177ec5611023e1c7d2e7280d0c658742bac4465d6ba409b61e1c6d3be7857289ee8f4492e046fde5725aaab90e448e8235e9781bee823215121157fcf704d6583a6b2ffe34d40c4db9d4e69985b3cf06e16887f0d03370def26cb2267582ce4f86aae67116cd5a87a0a7d9969e576a) Kq
private theorem n1PQ:n3cj 2403132 2916158 6 6:=
 shortAgree (xs:=ticketRows 297989 4104 68 1 0 10 0x179979754c0650c3e031563f9eaeab486b6b60937f545b2ba3a45c68c21b7f46f7bab94855c0e2b6e7af36f45a99217276a874fb697bec44ef47be9884b149f146cb7f12cd155ed0cd4e1a877dbd87612ac31ca78e3f9b64f631daefd7de7dd08965933529bad075a291c3b49009022866d3127a6ad9f2a2e79a3f10251da574af) Kq
private theorem n1PR:n3cj 2916158 3031186 6 6:=
 shortAgree (xs:=ticketRows 297989 4104 68 0 0 3 0x30473deca19e707248002e4091c0f0226219dad5fca1bab89626fbc21a1ca150974286a2d5ad6) Kq
theorem n4SS:LocalPlan 620 11 6:=⟨298000,119426,2051339,4104,69478008752331386313229,n0oW,((((n1Px.join n1Py).join (n1PJ.join n1PS)).stack (((n1PT.join n1PU).join (n1PV.join n1PW)).stack ((n1PX.join n1PY).join (n1Pz.join n1PA)))).stack ((((n1PB.join n1PC).join (n1PD.join n1PE)).stack ((n1PF.join n1PG).join (n1PH.join n1PI))).stack (((n1PK.join n1PL).join (n1PM.join n1PN)).stack ((n1PO.join n1PP).join (n1PQ.join n1PR)))))⟩
end
end
section
section
private def n2We:List Node:=unpackNodes 86 0 9 18 64 1 6521871 0x1b180d675d46ad6a6335954cdcaefc93ab74133acd27dd032959403968256723d4ad13d46009de560785c3d69cd0356a5ed456bc01ab56f9d566d0dfad57c51594533caecc662b698bbacc0dc5041fb6401373b56658c0ad0e96a00728ae07131dd693ccc5699988567b73ab4e71e564b0a62b956ce572947cac505495c9a3f2b12b105723f38ae449b158841e2b8fad2561e04cae38f415c6b0d2b0cab857179b4ac2c4195c51f82b895de56112d8ae1ed1958373b2b860c8570a528ac045e95c00002b000005700000ae0000158d0d52b9995c55 (unpackNodes 86 45779 10 20 40 16397 12061137 0x239ee7b68e5aceda3848fb58e131eda37af7b68d9c3ed63655bb68d400ed634cafb68cfc1eda32703b58c82aeda30fbbb68bd08ed62e9c7b68b2caed62bd57b68a90eeda27fafb589ac5eda24a77b688766ed61ff73b6872c7ed61a457b685bd2eda12b7fb583caaeda0a063b5815a6ed9ff98fb67e1f9ed4e36c9b02d2ea56800000002182e40cb1bad5a15f802b42b01856 ([]))
private theorem n0oZ:LocalCard 620 14 6 122000 51781 686866 1524 2521367801032248769388:=by
 have hp:localPageMix 620 14 6 122000 51781 686866 1524 0 6521565 n2We=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1QF:ShortCoverage 620 14 6 122000 51781 51781 51781 6 6 686866 1524 2521367801032248769388 1834994 2737864 0 6:=
 shortAgree (xs:=ticketRows 121986 1524 63 0 0 9 0x172222147ac5b7560a8a9c6c7b5551bb39e6964946394289ed89b7c1549e63bd938e9ac8cab55e0613899b0289c24a7951534da8a1d9a66f9901a3c71ea635758ec16fdd067ed13d8ad141d1c0d0a4598947a84162e7e0360c83bc280a2393fc607379eec2fc1162cdd3e1e6d79) Kq
private theorem n1QG:ShortCoverage 620 14 6 122000 51781 51781 51781 6 6 686866 1524 2521367801032248769388 2737864 3566101 0 6:=
 shortAgree (xs:=ticketRows 121986 1524 63 0 0 8 0xd9d86fcd07f5021029db350a6b871bff66a3ae78140d56faf4a1190847a23cb38d1672bc19c165fe725ce2e406231e1fec9e1876fa79516e23e582179e2e159618054fbb8260ba8fa305de3cc2d311cbd1245a09bb7aa81651a626c6f8aeab65d2) Kq
theorem n4SV:LocalPlan 620 14 6:=⟨122000,51781,686866,1524,2521367801032248769388,n0oZ,(n1QF.join n1QG)⟩
end
section
private def n2Wd:List Node:=unpackNodes 1 0 11 19 64 1 15962044 0x3ec05c02633ae662537ea68f586900b0797b3330668337bd72402ebc39004babe0ccb9bb6cd79196c018735499d658319adc4c700b5d50400003520034ba3c02cd929005429419977acc9a3095e401971d2cd0951d8cdb5b5d006bbfec0221e8032e1694335a00530096fdda663bcb066a3d7940286447004ccb499a31a48668bfdd9992e7f4668b3191992b3ea668a64e99a27c9c66498ad19a2456e6648aa699a20cb4664004f8001efc466474e999a1b4ec664660099a179ae668569119913c42668471d9990fdd4668378f99a0be086640fef19a00000664000019a0000066800001993dfea668f4bf198 (unpackNodes 1 508 12 21 43 36954 27883633 0x2d9d1733f6c96899fb61fb4cfdaef3a67ad700533f6b17499fb553accfda828a67ad360333f6927399fb43784cf59fdbe67ece9a933f6696999fb2d60ccf593efe67ec829733f62f4b99eb1043ccfd837a267ebf31b33f5e0fb99eae5624cfd6bf2a67eb1f8b33d5710999faa6334cfd48e5267e9e79733d4c2d399fa44a24cfd1211a67d4103e99e84d8b4020d1778659a6904cd905bec8024debe26619fa00cda03419004ff64480200000000 ([]))
private theorem n0oY:LocalCard 620 13 6 298000 123186 2090042 3422 81037705562007378707428:=by
 have hp:localPageMix 620 13 6 298000 123186 2090042 3422 0 15961739 n2Wd=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange2:=ShortCoverage 620 13 6 298000 123186 123186 123186 6 6 2090042 3422 81037705562007378707428
private theorem n1Qk:pageRange2 1703923 2496663 0 0:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 10 0x683cb8ac63ae008ec5cf3a8c986259aaf6d5e6484fcd1180eaa9924ee826fb7b252d00849882a178a3c8f11b9c1a2be53ebf337bf6a032e2a2bb78742aac5bb2b66c989f866b628632a1e046a4ef16ec8fef560ff2e205dd874e6a603062356a16ad5cc927cbc21fbde8b930c2b8918094237d9e0038841a9ffe3e19032c28535dda73cc363e7e71119a79a90499a23c09b8c29) Kq
private theorem n1Ql:pageRange2 2496663 3316692 0 0:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 10 0x29f86d1fa7587072dc2ffae96537a74db75a34d3fb590ee9999b4b133f3a5f7a6065217ee2b5b368d457f4edd7f9cf86edecdbdf3093c684ba7f0ec07660aae85f5ba964173c45aab577787225bda977f03554e9d92c0b93bcb38b17a413b5b9d9ced0f95731462a9c1fb8b4e2b4a35ff684ea65b4b0ce5f7492d7150da9d304bd50d97d8406eef6409ea5820c1ee562742aa) Kq
private theorem n1Qw:pageRange2 3316692 3387796 0 0:=
 shortAgree (xs:=[⟨299730,4187,3387795,255056112469301468140,20658⟩]) Kq
private theorem n1Qy:pageRange2 1703923 2474512 1 1:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 10 0x64f7b7c219d20bc6c4cc6a7c97083da392d27d7fdacd767aa4a96249ca56d71b19e5adfb9c5f26f2b9e8ddcedb926bb459f6ee51d4efc2df22726b6e61abaae21f57a5007c2b56852161d522a3b657fae9aa74cab2c203f637d8ba5af5cff7d30aaf9ec8c7c4251fc568a539fa0b6c46dc437b9de1c580139f571f43a9c95ea3edcc72cbda508a6ee72e18c006fb893bd1b58e4) Kq
private theorem n1Qz:pageRange2 2474512 3273445 1 1:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 10 0x25c86c3d0c403be1c1d52adc63e5c93aeb54b1df2a75d3be519afb0b30a9c7ba387e71cc0a8b9e9cd257b998531bce79508db39437b877a6b8cd5a954e58726210fe3f8d4ebbc59e6f964431f17025d965d73292252bb3a2bc4b896cf503c505d2b8f0e154ba95eedc14808e6367f5d150846a54992f295f254510fd8f9c37acb85063217e66eb2a4304e820b837a5326e779) Kq
private theorem n1QA:pageRange2 3273445 3387796 1 1:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 2 0x2790ee6fafd33e129b95a80067632728bf7038cb0df7131f3317a334384) Kq
private theorem n1QB:pageRange2 1703923 2459066 2 2:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 10 0x6176b7204f52ea4428f12a729616e58f56cff0eee55742956b295a45e036da7b0ee540cde9885df4b948cd935ca6ab7101ed9944c528e2dd220e9775b4aaa5c2d0f2b4f0588b46839b85d64ea0cdfbb8eef377c1b291ffa4f801fa4d6f68b4bb40ca46c887afb86064687d29cce9e1d092ab791da67f8c7a9e8579687f2935d23dca71983e60166cc399073a999d3e3b89b259f) Kq
private theorem n1QC:pageRange2 2459066 3265014 2 2:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 10 0x21da6c124fced9f8a80462db63a3eb236b52ff5fd99c8e2c051aeb08a7d912ba289a10ef0e3ec052d1d7a182cd13cde2eed3a90e5e4f679cb7ee36920e53215a68b4f82fafbb759682b5a9b1c1102b17468c9f26232b6c9daad787d037e342c84e3810c5524c3d979c07e5e02234434373988a3f36eefbdea868b79c000ed554b34faa4b80e6e8bed5042b37b74e24e26ad6f) Kq
private theorem n1QD:pageRange2 3265014 3387796 2 2:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 2 0x23c76e7164d4bc96c83c90006763270feb6e9ee40a029a8cd7578b31d2c) Kq
private theorem n1QE:pageRange2 1703923 2438404 3 3:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 9 0x1777ad91a2d350bcfa416299a535036065b32e2e0acc21f7af2a4a904109aa4ec0924b4807f56a522e222eb816ebfad05bfbcadc61fc11b64871b01d0f6a813c4445346e45df2d20a1ff7bdfa737d7a74265693adc967e77160eba9044fd38fc8d6f1fb1c9e745e87aea19e5211ad559f4a5ddc7619ca88ce7944b05ffeeba91a3b39c4937) Kq
private theorem n1Qm:pageRange2 2438404 3244062 3 3:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 10 0x1fd3eba4f5420a136a4bc2d363003b006b4f75c5b6303061619ab3036c4895fa0bf8531a1ff5915ccfd776b5c53dccf54d83d1964f61a78eb6904a527e4baf71a4dae63a853b058b5732cdf1836b8e9c42c2f8de1f2b1160a2ef8519a648d204c30110ad4e403d2c8bf8a42ffddb60e8c697ca28d1ac115e34931aa936830324ad4efd0b6acae5b3a5380c46d3f5ea32659c4) Kq
private theorem n1Qn:pageRange2 3244062 3387796 3 3:=
 shortAgree (xs:=ticketRows 297987 3422 68 14 0 2 0xf6df7396299292d5d67a00033b193f6f76c0dd01f43aacc1ed7632e05f) Kq
private theorem n1Qo:pageRange2 1703923 2405849 4 4:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 9 0x15a6ad3c1a54ccc17d0c9294a4b5d85e17b1e0faae69473ca3ab988e29c5948abc0d685194e9ad5fadda2804e6cdcabc97566e0ea094a6b4e854099d41aa3fd44794c4be9fc329a041c97eb6a61a50c6cd9a8a7f2c847ccdb22a3a8cfd38fba53a7c5f3189e250f97e5a0fe9a16408620e0adce753312f21277dcf011f7f3ea833a99c2c60) Kq
private theorem n1Qp:pageRange2 2405849 3197164 4 4:=
 shortAgree (xs:=ticketRows 297987 3422 68 15 0 10 0x19f2eab81a8447aec0f6fb606191d6de7f479a6008c11df1605a4af7d5c72859cfad2edfc7e191ccf45718e6bc56cb55ffd9d4e7ab3e8778b42c55f88e3f10af8def3236f944a577485098712ac081c38589bac61a2a8edb8c458300e368498cb73390814b1ba4aacbe66740097aba38ee96aa0e03674e5d9befe24f2a0c9f54a24e194d48cae08e3708d5fece9729f25e13f) Kq
private theorem n1Qq:pageRange2 3197164 3387796 4 4:=
 shortAgree (xs:=ticketRows 297987 3422 68 14 0 3 0xc6d7739d5d1307823d7e80033b193c61f70af3d6cceb721e017a334beac40b636df0dca9f990af56fb2147a) Kq
private theorem n1Qr:pageRange2 1703923 2438014 5 5:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 9 0x104aed927ffdc490b2899a98a5337d485ab3487f0446d7994bca40905e713a7ec16ccab7fa74bafd2e1a2fbbb596dad5339b35096f4fb9b60877f699db6a9b165d52239e89cf2ba0c3f97b25a7f78881df72f4262c967f837a44de94c05bfd20d6582e71c9edd51a9f7a28080c2d830f5485dd2776713c25e7fa8f553890de6d73829cf30d) Kq
private theorem n1Qs:pageRange2 2438014 3228332 5 5:=
 shortAgree (xs:=ticketRows 297987 3422 68 14 0 10 0x832f5adc8db4fdd3755a194b142ab882f4d4ef4f291ecb113da930034e92ef3fd13bf2d61cca8d99eaec3f19b9f328b99c897d1be35de2ad8494a64b250363515a18b5e3dd72c4537b01f17c9884bd681bef5e1eab05dabf430a368c3fba4145fc213a9c67dce02fd094f89ca9e3ba425da88720de8af0ea64cdfbe1006ae54276b3ff112e55c56028532ff02ea2264f5e) Kq
private theorem n1Qt:pageRange2 3228332 3387796 5 5:=
 shortAgree (xs:=ticketRows 297987 3422 68 13 0 2 0x3bb5ba88ae1c5c4975f5cbe99d8c9f9936973e6502a336db0973b2a243) Kq
private theorem n1Qu:pageRange2 1703923 2497289 6 6:=
 shortAgree (xs:=ticketRows 297987 3422 68 16 0 9 0x2e31e03eeead381db2a0a61b080000b5c62419bbd95d7cda5c940a9c0012cb4291c9b1e96e20a8da3ea460004afeac736af547343fb7e8b47940012b3bd9ac733043fc0ad6a1b9840004aa12079abcc386c33cb082848e98769e5c471d3009948f7201fc0d5c2a6a4d3b39b359190598c5a7b01efc25a88671325eadfda99f691dc021) Kq
private theorem n1Qv:pageRange2 2497289 3305900 6 6:=
 shortAgree (xs:=ticketRows 297987 3422 68 0 0 10 0xd9d8fe0d1870ab4c85c8c9c6af58c80ff85ab91ce65b1b10ed1d2d1a7b765d115ca069ebf4d933dfa8c5cfdab6d6159cae97f7cc35d1c95d73c7ed6784b5722b237f684ccd5c6c17dd62c211dc59abae0fba9a44fc876ab96c3090857c88b54aa7de12a9aa43bf0087bd50f551221972a1bb5aee92327f45e0253ae52273369) Kq
private theorem n1Qx:pageRange2 3305900 3387796 6 6:=
 shortAgree (xs:=[⟨299672,4184,3387795,255104028552863254838,0⟩]) Kq
theorem n4SU:LocalPlan 620 13 6:=⟨298000,123186,2090042,3422,81037705562007378707428,n0oY,(((n1Qk.join (n1Ql.join n1Qw)).stack ((n1Qy.join (n1Qz.join n1QA)).stack (n1QB.join (n1QC.join n1QD)))).stack (((n1QE.join (n1Qm.join n1Qn)).stack (n1Qo.join (n1Qp.join n1Qq))).stack ((n1Qr.join (n1Qs.join n1Qt)).stack (n1Qu.join (n1Qv.join n1Qx)))))⟩
end
section
private def n2Wf:List Node:=unpackNodes 1 0 9 18 64 1 6163394 0x1bfde6db780edb2c388af8407a0fb396edab1e9af1580257d502f6da5b66dca5742b5319b5fcc9076cf210419415157e2f7db6c246b6c00e0802f969db5d157b6496595ed897c1ac538dbc4e335e22020af4ca46da81f5db0fb7e577b2e6bf27456d95467831bbf0af851db6cfa63ed8bf7857973eeaf2d1695e56d2ab8a8ce57945b0af26f955c4b4f2bc9050579124aae20db95e3e682bc7617578dd52ae1a19d5e30b2abc59d0570a65aaf12fb15e221e2b83d405786b9aaf0b1cd5e00002b800005780000af000015c00002bcd4b1579a0bead (unpackNodes 87 47188 10 20 42 15813 11564332 0x2458f7c89120df1e4408bc790e17f1e42fafc790bfaf2241c8bc79047ff1e406b3c78fea7f1e3f70bc88f7e9f1e3d09fc78f019f1e3aee7c78e950f223874fc78dc3cf1e3588fc78cf7bf1e32a03c88c02ff1e2dd87c78adaaf1e28ba7c789938f222269fc787ac7f1e1a86bc785751f1e1110fc8829faf1cebb09b82ef1a584000000022f42424b878d6016d4a2c02d8ec592d782584b32515f ([]))
private theorem n0o0:LocalCard 620 15 6 122000 52710 479957 1678 2691220092428309798204:=by
 have hp:localPageMix 620 15 6 122000 52710 479957 1678 0 6163089 n2Wf=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1QH:ShortCoverage 620 15 6 122000 52710 52710 52710 6 6 479957 1678 2691220092428309798204 1966065 3018875 0 6:=
 shortAgree (xs:=ticketRows 121985 1678 63 0 0 9 0x197e4a0cc844e3f58502e107ac73226178c128c72361623f7611d8d3c9c05da6f198a9fd8af5cc42a8649cb33107516dad71172d3d254525347e26ee4ab42db11ba604d83a4e92a79fd7ee9c8d18962d232f88ec0d2ad78e8f1e53a64f1714422534ef63da40e9cda3cdc209b9f) Kq
private theorem n1QI:ShortCoverage 620 15 6 122000 52710 52710 52710 6 6 479957 1678 2691220092428309798204 3018875 3744406 0 6:=
 shortAgree (xs:=ticketRows 121985 1678 63 0 0 6 0x3a83126fc691917b80072452bcd532641ac1c90500037e85be10426be7e4e1a02059aec576de6780e6e64698808ecf9a8759b7f66729e4ea103863e929a25abd3a18d8de8435b00287) Kq
theorem n4SW:LocalPlan 620 15 6:=⟨122000,52710,479957,1678,2691220092428309798204,n0o0,(n1QH.join n1QI)⟩
end
section
private def n2Wg:List Node:=unpackNodes 1 0 9 18 64 1 6587623 0x1cbd9f1b8f74e32d452b58722621beb0f1ac399b59639c5bda39b8daed5718a90b2cd514d6cd13bf8cf6f043d49725b6519bc6c65438d846471af724e3254eab56ede223681971a2f49b5117005ba8fe78d45d77187f4a2d3e51f6b9599b8cac96c40e01d5ac34f1c67e7a38c60f2ad8bb375a96afeb52bea96a54dd2d4a2ca5a001c400276096a4b9f2d490dd5a914c6b520f396a3e902d476585a8def4b51a2116a30bbad45a575a8a644b512f696a2240ad43d175a86b3eb50b8656a0117ad400005a80000b5000016a00002d4dbd45a9b164b4 (unpackNodes 90 48447 10 20 42 16384 12089937 0x25a37feb96482faa5899bea96287fae57717ea95b3afaa56217ea957fbfae54a13ea94f33faa537f7eb947cefaa50ebfea93f3efaa4f31beb9353cfaa4be67ea92bcbfae48b2fea91b83faa44e27ea90d15fae404abea8f68efaa3ab47ea8e00bfae33d2fea8bf1bfaa2bcafeb8988ffaa2061fea86770fa8f3151c9305095b8000000023fdc44cbdbd16d176812d82f2c45d2e9895b4b80c16c ([]))
private theorem n0o1:LocalCard 620 16 6 122000 54614 523904 1504 3116838735356211563025:=by
 have hp:localPageMix 620 16 6 122000 54614 523904 1504 0 6587318 n2Wg=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1QJ:ShortCoverage 620 16 6 122000 54614 54614 54614 6 6 523904 1504 3116838735356211563025 2097136 3597526 0 6:=
 shortAgree (xs:=ticketRows 121984 1504 63 0 0 9 0x1ed206f4390e603b07336e4d5eede65873b5824d044da2662739629acf00e64f3284c6d2cf81ea799f821ed6f1745edf49b3122a6a6ee6a5ccb2ad2a95d2d01502e8499784675572c3660d079d7767366c3aea281df1594afed1ea94dba144cb6d17d67902c9518fac52a241659) Kq
private theorem n1QK:ShortCoverage 620 16 6 122000 54614 54614 54614 6 6 523904 1504 3116838735356211563025 3597526 3922711 0 6:=
 shortAgree (xs:=ticketRows 121984 1504 64 0 0 2 0x82a21cebd349775711eef6c59fbdb9f60ce09ed145cb96135) Kq
theorem n4SX:LocalPlan 620 16 6:=⟨122000,54614,523904,1504,3116838735356211563025,n0o1,(n1QJ.join n1QK)⟩
end
section
private def n2Wh:List Node:=unpackNodes 1 0 9 18 64 1 6155446 0x1d7a972d73035ac644d14e7217956e4ddb8b6b12df16d3cbdfb9f94580d96ac389b7ecf2fca8104e24ac3cae34cd5e567871c90072c0197f072f1d0ae52717eb674806277b91f2a4feab71278a5cb2e039559abf28860c2d426dd6f9fcb796b809c48f0265bc817bca87cff9467f4adcca115b9882cb72f3d56c5be22dcb0715b001e4002a7dd6c52232dc9d825b92b9eb623e856e443e2dc813a5b8f268b61c99d6e35672dc62975b0b6b6b714ddd6e258dad8437b5b876b6b70ae9d6e00002d800005b80000b7000016c00002dcde835b9b402b5 (unpackNodes 1 531 11 20 43 16533 11940353 0x290ada2751f4cc4da3cc289b47a5d13a8e2e226d1b40c4da368189d463371368bb9626d15ffc4da2b3d89d44b0f136887ae26d102fc4ea19d089b42a8113684a8e275057544da050b89b3fd431367e7aa274f7f044d9e76089b3c08d13a74e4a26ce400c4d9bd5d89d35953136671c626cc513c4d977a289d2bbbf135298c5139ecff1cb0bea20b2623b05c0f33c8e5121a1112183c517078154728edf84e480000000 ([]))
private theorem n0o2:LocalCard 620 17 6 122000 55115 559519 1573 3240792069232336869606:=by
 have hp:localPageMix 620 17 6 122000 55115 559519 1573 0 6155141 n2Wh=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1QL:ShortCoverage 620 17 6 122000 55115 55115 55115 6 6 559519 1573 3240792069232336869606 2228207 3630079 0 6:=
 shortAgree (xs:=ticketRows 121983 1573 63 0 0 8 0xfd318c39a3fdc4162a5bb1ff7aa8ef467174e1521acd32fb7b5a3f52ccf24b840fc6467b9cca5fb77faf218187a2feecddf717491d300c0164a56d4df6c49156ce8a594932c2ad92bf46d299178082ea519b523f4195b5707c8750c328ec26da91) Kq
private theorem n1QM:ShortCoverage 620 17 6 122000 55115 55115 55115 6 6 559519 1573 3240792069232336869606 3630079 4101016 0 6:=
 shortAgree (xs:=ticketRows 121983 1573 64 0 0 3 0x225e882153d18605c13be939786eb9d246bbc846a0acf371960a244b1bdfdd68d43eb9fc0f) Kq
theorem n4SY:LocalPlan 620 17 6:=⟨122000,55115,559519,1573,3240792069232336869606,n0o2,(n1QL.join n1QM)⟩
end
section
private def n2Wy:List Node:=unpackNodes 44 0 8 17 64 1 3603696 0x6c81ec75f6b65ab2cb254f596bf1cd6742956548df85298600e519ec72073644e93009da14360c4ac9c8f8b2976a2dba26d95aa86c6c789655abcb2442d16b234d668e2164fd23851f9e00cbeeec64a6d6439ec016f5d42c2dbac93334b263ef2d777ad937aeac4aa8c5a52ab2d280296931e8b095405a47db2d228516905d0b07ea65a3c642d1cb6168d748b066d25a30552d165e960a884b44dec5a23c42d1019160755cb434245a16c92d09a39602e30b400005a00002d00001600000b4d6925a680e2b (unpackNodes 44 22951 9 19 40 8429 6338412 0x926a7e991f85e8921b1e991a3fe891c15e99144de891105e891239e9909cbe890a79e990183e89018fe98f7f5e88f29fe88f17fe98e6a5e88e485e98d899e88d0a5e88cc8de98be87e88b8afe98a8cde88a0c5e988e7de887f41e8872b9e985b81e884ad1e982efde8818cfe97f6dbe839572de2d938b2000000021f60862cbc4b216176590afb62d ([]))
private theorem n0pj:LocalCard 620 9 7 61000 22818 379541 789 125014566540254327492:=by
 have hp:localPageMix 620 9 7 61000 22818 379541 789 0 3603391 n2Wy=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange29:=ShortCoverage 620 9 7 61000 22818 22818 22818 7 7 379541 789 125014566540254327492
private theorem n1Uv:pageRange29 1179639 1442003 0 7:=
 shortAgree (xs:=[⟨52861,960,1442002,259268825496339432,0⟩]) Kq
private theorem n1Uw:pageRange29 1442003 1574157 0 7:=
 shortAgree (xs:=[⟨53337,934,1574156,267615606731244117,0⟩]) Kq
private theorem n1UE:pageRange29 1574157 1708304 0 7:=
 shortAgree (xs:=ticketRows 60991 789 58 0 0 2 0xf53b9ebc81a50bc3c9a110ff48d0ba60ec87c03c19e25d) Kq
private theorem n1UF:pageRange29 1708304 1793309 0 7:=
 shortAgree (xs:=[⟨53980,885,1793308,281498827498771238,0⟩]) Kq
private theorem n1UG:pageRange29 1793309 1906206 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x200dad2fcfff26a8623a2c3afee95b364d14a2c311cae5a) Kq
private theorem n1UH:pageRange29 1906206 1991875 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x20a7835daf5a6b484a3cc985048f6b8c3b0fe6c251e3610) Kq
private theorem n1UI:pageRange29 1991875 2090162 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x215a4723bb0e57f84d3fc9630901f8ce03c1d40261f682d) Kq
private theorem n1UJ:pageRange29 2090162 2175167 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x21f3048766c1d5083642617d0dcd1d662a255c41aa0b438) Kq
private theorem n1UK:pageRange29 2175167 2267477 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x229b08eac31fc1f8384532a9130f36ae663ccc81ba21f68) Kq
private theorem n1UL:pageRange29 2267477 2347167 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x232a03527dff4bb82147a13d17bd3f8b255442010a363ab) Kq
private theorem n1Ux:pageRange29 2347167 2438147 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x23cf762fc01119a0244a68051c16f5f05c7670411a49095) Kq
private theorem n1Uy:pageRange29 2438147 2513853 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x2457a4bfefaaa9980e4cb77920cc82f8fe96f5c06a5d4d8) Kq
private theorem n1Uz:pageRange29 2513853 2606212 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x24ff37bc8802ae78114f8907257af28a838fd0c082719d7) Kq
private theorem n1UA:pageRange29 2606212 2674901 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x257b537a49c784600051a1a92a4456d9d7e2f1800286244) Kq
private theorem n1UB:pageRange29 2674901 2754200 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x260a8df86606636800540d2f2e2206cef689bb000296e8d) Kq
private theorem n1UC:pageRange29 2754200 2823391 0 7:=
 shortAgree (xs:=ticketRows 60991 789 59 0 0 2 0x2688dc904c0411d0005629bd328551aff61e088002a9d39) Kq
private theorem n1UD:pageRange29 2823391 2852881 0 7:=
 shortAgree (xs:=[⟨57684,789,2852880,349003766230152931,0⟩]) Kq
theorem n4Tf:LocalPlan 620 9 7:=⟨61000,22818,379541,789,125014566540254327492,n0pj,((((n1Uv.join n1Uw).join (n1UE.join n1UF)).join ((n1UG.join n1UH).join (n1UI.join n1UJ))).join (((n1UK.join n1UL).join (n1Ux.join n1Uy)).join ((n1Uz.join n1UA).join (n1UB.join (n1UC.join n1UD)))))⟩
end
end
section
section
private def n2Wq:List Node:=unpackNodes 1 0 9 18 64 1 6498560 0x10380388dbdfefd6fbe58f99650a164336ededfd6e9d652b71cb3ad54eff4f91df94dfe58a7302cd9aa9ef9e7df86283bcb2c6da37f860fefefbcfdfdd4cfbf4946964d95dc32c408dfc4a536422100b34c3d6fe8089df8f88a587ab42cd26056fd522c859ba62b3844137ef7f16f8be485996f68b22c85d64562f2c8a6895914130b226a31644a9aacc8e1a5910f7eb220529643d5dac87416590dab0b219a1564300facc5894590a306b21297d6421952c83be55906926b20b5b966014aac800005900000b2000016400002c8d821591aa0eb1 (unpackNodes 90 48417 10 20 41 16570 12138517 0x93dfef664f01fd9939f1f664dee7d99355df664cb6bd99302bf664b53bd9927e1f6249bdbd99236ff6647e9bd991b93f6645cb7d99126df664352bd990563f62406a7d98fb0ff663cf6fd98ebf8f6638d4fd98d9cff6633d4bd98c174f622db67d98a885f6626217d988696f661c9b7d985baaf661077fd93b68f6fcbcee166000000008c35d0c2e7e45985b7dcb20b65c168b6a8966 ([]))
private theorem n0pb:LocalCard 620 10 7 122000 46067 757062 1567 2042239979218255586797:=by
 have hp:localPageMix 620 10 7 122000 46067 757062 1567 0 6498255 n2Wq=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3co:=ShortCoverage 620 10 7 122000 46067 46067 46067 7 7 757062 1567 2042239979218255586797
private theorem n1TJ:n3co 1310710 1684073 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 62 0 0 2 0xf8577487bd7d004c8499b268f6ce77b0a05714049e194045) Kq
private theorem n1TK:n3co 1684073 1891268 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 2 0x208b8b0460a7c36a0dc39b786ff1cbc49359cc79c6b9b7af7) Kq
private theorem n1TL:n3co 1891268 2078539 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 3 0x43ce0fee37b7375e1607edd2a1c41c56b72721d78af3edd510957ade867d51fd0559e2cfd) Kq
private theorem n1TM:n3co 2078539 2252527 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 3 0x4652e57c5cf3e62b10c897bba2e8d6c1bf9b65a808443b01512f76b85545920f43fa0b582) Kq
private theorem n1TN:n3co 2252527 2426515 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 3 0x48d76de5f0a4402f0bc941a4a403abe0fc5a58bc05a4859591ce5533cb648375c2ba352c6) Kq
private theorem n1TO:n3co 2426515 2600503 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 4 0x96b90685bf4bf65e0dd3d71b4b16edc4491ee32606c9d9652523d5b1bdcbd41a8324d175d260f078f87d5aa8417a5bc28) Kq
private theorem n1TP:n3co 2600503 2770225 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 4 0x9ba2c10b162a97d4049522984d908c72edd3f470022a80466663f552ae080d1280d525c453038412e3c2cb8c4052868fc) Kq
private theorem n1TQ:n3co 2770225 2913893 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 4 0x9fd4671695acde8200163b324fbca1124e625705000b11b2e7908996bed37bb48005747f339f9adad4b82dc640aaaf8f8) Kq
private theorem n1TR:n3co 2913893 3006970 0 7:=
 shortAgree (xs:=ticketRows 121990 1567 63 0 0 3 0x5148717a92920388000b787e688969b24798a7a50005b54e1423a21618556f148002d2118) Kq
private theorem n1TS:n3co 3006970 3031186 0 7:=
 shortAgree (xs:=[⟨116746,1567,3031185,5882810325632728026,0⟩]) Kq
theorem n4S7:LocalPlan 620 10 7:=⟨122000,46067,757062,1567,2042239979218255586797,n0pb,(((n1TJ.join n1TK).join (n1TL.join (n1TM.join n1TN))).join ((n1TO.join n1TP).join (n1TQ.join (n1TR.join n1TS))))⟩
end
section
private def n2Ws:List Node:=unpackNodes 91 0 9 18 64 1 7514268 0x1c40ddcb7f27b96eb63725735cb9067a2eb611fb95552d152ad5405a507dcb3bb8b8947f401a31062d91125c9d9285ca74205ec0da2e57885dc6e0f6b959c6172464a8bad0932eaa3dab8c1c7316203a4033bd6dca5eeeb90e98a0073b722d14be5c93dab5c99e005e7b9cee4e6ee5c4b08e2f154785d29338ba501097899a42e927e45d23bb8bc442417482592e8f8aa5d1db78bc380597469d02e8c8105e1746cba2b56174509a2f093325d10c04ba1e2d17435ee2f05dc65d0a074ba0c3297800002e800005d00000bc0000174ddad2e9b57c5c (unpackNodes 92 47931 10 20 40 17508 13181174 0x26e973f69ba51fda62fbff6974e5fda5c783f696ea9fda5aceff69653bfd658eaff695f7bfda56bfbf69562dfda543fbf694b69fda50c4ff593ee2fda4df57f69302dfda49f73f691ecafda45393f6907cbfd63f8abf68f115fda38a9ff68d2b2fda303fbf68ad4ffda254cbf587ec9fda18cc7f68441dfd8ede35cd2f2fe5c40000000230ee454b93d17116cdc2e02d50c5d ([]))
private theorem n0pd:LocalCard 620 12 7 122000 47394 737708 1420 2409135316833160253336:=by
 have hp:localPageMix 620 12 7 122000 47394 737708 1420 0 7513963 n2Ws=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange56:=ShortCoverage 620 12 7 122000 47394 47394 47394 7 7 737708 1420 2409135316833160253336
private theorem n1TY:pageRange56 1572852 1990186 0 7:=
 shortAgree (xs:=ticketRows 121988 1420 63 0 0 3 0x4664e22b08a3a06d2c27978a62eac3e44015509c1963b99cb0bd07e6d8b4be43cc69b00f0) Kq
private theorem n1TZ:pageRange56 1990186 2346130 0 7:=
 shortAgree (xs:=ticketRows 121988 1420 63 0 0 4 0x97e958a3de71583c42d1e648cae3977bae907d722788afb264db71459fe44cfa9374338832043268fcb77c4ccb39ffd35) Kq
private theorem n1T0:pageRange56 2346130 2712698 0 7:=
 shortAgree (xs:=ticketRows 121988 1420 63 0 0 5 0x146bc1d260992ebc45ea96479a111acb5a28564083a9420f8cf5c1b67a368569d1cc9c7da67198c6a2eb432c90e14bf9c3347d058502d9f3688824ef19) Kq
private theorem n1T1:pageRange56 2712698 3094659 0 7:=
 shortAgree (xs:=ticketRows 121988 1420 63 0 0 8 0xaf4e0ee471ba4c0e1e179c4156ff172f099e6d7c0eaba527ab3719dd00ee1e728975c06b5575f08de31dab7ec4fad7216aa82de647485dbe6275670695496c96c162f6c8b132b0eb36a044cd000aaaffc8c55753134b68dac358a77e14612a8701) Kq
private theorem n1T2:pageRange56 3094659 3387796 0 7:=
 shortAgree (xs:=ticketRows 121988 1420 63 0 0 7 0x5c357960e8ddeb92000cec64edbbd005d7e6379105b65df656b65a732faf0a4582c32573ab46d246ae4096e961598dc695989e4dd534a72ac0a4c43f6ac76adaddffae89507e60e7c36134e246fc29cf583dafd9d5) Kq
theorem n4S9:LocalPlan 620 12 7:=⟨122000,47394,737708,1420,2409135316833160253336,n0pd,((n1TY.join n1TZ).join (n1T0.join (n1T1.join n1T2)))⟩
end
section
private def n2Wr:List Node:=unpackNodes 91 0 9 18 64 1 7190435 0x1c5f3dbb8559b7ef8936f57fc8b709602e76887b7d5f57122b85405a83ddbb463ab794a1400a514a2995dadbddebb5ba7cf45dc3746df7de95baec29b7db3836f478bcb8d4042e2b180b7c2e8d1321114034174dba6bbfb78f02e00766ae291b2a5bd45175b9a8b05d7ec2edeed12db8b5992e95e565c2a698b852039709e522e1310a5c24a80b846b3174868c2e100c85c1e8a0b839eb1706d722e0cdf05c181b8b82d25174531a2e098ba5c11640b81f5a97037ce2e061b65c0a84cba080d97000002e000005c00000b80000170dca22e1b34c5b (unpackNodes 91 47933 10 20 40 17397 12943230 0x26a5cff09a968fc26a577f09a950fc26a513f096f0dfc258153f095a96fbe56543f09556efc254513f094ccbfc251feff0942cbfc24eb87ef93726fc24c25ff092978fc2486e3f091946fc24402bf0903a8fbe3eb4ff08ee99fc238463f08d225fc230633f08af10fc2260f7ef88345fc21a4eff084bd7fc0ef47dcb2f6f55bc00000002353b450ba6796f16f692dc2deec5d ([]))
private theorem n0pc:LocalCard 620 11 7 122000 47094 738030 1328 2283419403736124582486:=by
 have hp:localPageMix 620 11 7 122000 47094 738030 1328 0 7190130 n2Wr=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange61:=ShortCoverage 620 11 7 122000 47094 47094 47094 7 7 738030 1328 2283419403736124582486
private theorem n1TT:pageRange61 1441781 1900758 0 7:=
 shortAgree (xs:=ticketRows 121989 1328 63 0 0 3 0x44239f07ea4a5f0c3d27403561c80dfeca678b8e9e738df23061f4e86d68468f50d1a68c2) Kq
private theorem n1TU:pageRange61 1900758 2235452 0 7:=
 shortAgree (xs:=ticketRows 121989 1328 63 0 0 4 0x928e3b8ac3afa57663910e1dc821b6ebda6cf78d31483e6ce39a4d0cb9d184219bd401619163e7703c9171d88db1e6c00) Kq
private theorem n1TV:pageRange61 2235452 2562179 0 7:=
 shortAgree (xs:=ticketRows 121989 1328 63 0 0 5 0x1392d6fe1f7d47f989da718829a78430a3764c2d24dd3055d4c428e12ab8ed3e72cc9446ca5989072a60057e49624807d528eb17c359170f94c9230ae2) Kq
private theorem n1TW:pageRange61 2562179 2896875 0 7:=
 shortAgree (xs:=ticketRows 121989 1328 63 0 0 6 0x29b79d5fd7231b7b8f05867d54b75f18fad66e4d076aba2a6a3c92f857315e6a6465554cf50d2d2ca082546cc22aa66f5a8205b31fc8347dd1125215253d225c21421ff040a028118a) Kq
private theorem n1TX:pageRange61 2896875 3209491 0 7:=
 shortAgree (xs:=ticketRows 121989 1328 63 0 0 8 0xb051e589978633de00187c895751615daf26c4131a6c0341eb6012ba81140cad0d05efc5d58a557c2fb9e930866aee91fab2926ba8245fb1c32d72a5cd509e31369b56b0b1eeb71fb6a40761e9f6500c70f55a83c34fda17a38ba81a10792cb9b4) Kq
theorem n4S8:LocalPlan 620 11 7:=⟨122000,47094,738030,1328,2283419403736124582486,n0pc,((n1TT.join n1TU).join (n1TV.join (n1TW.join n1TX)))⟩
end
section
private def n2Wu:List Node:=unpackNodes 1 0 9 18 64 1 8523492 0x1c82478f85a3f1ac532bf857f245b74d78eb3cac095caa61d53d7c7a2ae788a4b92fd277f83ca417c6edae4813d5f6160f1be3bc96bc200c6002e265f1d9c97e34625980d045c8aa17df1415bb822028cc1397678e5923f18e81e5f7239f0510f4f8d390890996b8c17966bc6e254f88ac8d6094c90c0286a1824da4b0096746091ffcc022bd5824234b007f2d608f11ec01cc8182363930066d4608c02ec0169298229c1b004d8c6088d78c010271821ce3b0033826085956c009911820fb7b000c3f6080000c000001820000300e961609ca94bf (unpackNodes 96 48805 11 20 42 17416 13734259 0x51f15c2aa2c118533d5990a679d7614cf1db4299dfd28533b75d0a675d0e14ce944c299cd7d853394cd0aa7091214cde03c299b55185335c290a66990e14ccee7429994a5853315630a65ff7214cbb26c2a967238532b2030a6525f214c9c34c2992593853221770a63e68214c6ff74298c34785314a9b0aa1fd2e149e93e9e53072430800000000902b09217b8c1841745a182176e018cb8da0c196ced183 ([]))
private theorem n0pf:LocalCard 620 14 7 122000 49762 788522 1512 2998990976543998831082:=by
 have hp:localPageMix 620 14 7 122000 49762 788522 1512 0 8523187 n2Wu=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange66:=ShortCoverage 620 14 7 122000 49762 49762 49762 7 7 788522 1512 2998990976543998831082
private theorem n1T7:pageRange66 1834994 2633714 0 7:=
 shortAgree (xs:=ticketRows 121986 1512 63 0 0 6 0x2c86622a921495138c2505fe35e18bf1acede0fb45e26e3e8ac7241540720adee3b92e0b054e1d06c2e5c3bd41d2927b6291eecd57c71e76c91844b3913e6afddc80a57ef0a4a014b8) Kq
private theorem n1T8:pageRange66 2633714 3462474 0 7:=
 shortAgree (xs:=ticketRows 121986 1512 63 0 0 10 0x33e36a4048cfb21200369aa939927869ae373299416338940c9821a8cebb70fe409991e9be344743280003e450a0c3c4bb0dd9bb1edf2daa304a5f4a4b80fed7370de6cefc3b2e591cbd6c36dec59e18661c168689dd3a7c59da7e0248138af042adf08d27c127be24898553d05697067adf46149c049295279) Kq
private theorem n1T9:pageRange66 3462474 3744406 0 7:=
 shortAgree (xs:=ticketRows 121986 1512 63 0 0 3 0x6cdfad3727ce16c5000e48a575730d67c13334f58006ef44da579293c21792ad805362e2f) Kq
theorem n4Tb:LocalPlan 620 14 7:=⟨122000,49762,788522,1512,2998990976543998831082,n0pf,(n1T7.join (n1T8.join n1T9))⟩
end
section
private def n2Wt:List Node:=unpackNodes 1 0 9 18 64 1 7724201 0x1c43a74f7cd2e92c55aba8472a31b3df74ab1eaba9586a5dd47d7a7a1a8748a4c02e5257d76c9d6fa4ee6b45d3d015de135dd3bdbe3a57341f4ed1d9e9236ecba68eda3154e4f4e0f45ba105165d9edafa73083f4877732eba0f5758b093a69f70c5ccf025d3e0ffd373e6ba458abaecaafb5d14af8ba27fa1744d1f2e893b75c801900023aad7444612e882c65d0f96aba1da4974382eae86a155d0c776ba1754d742b6d2e850515d09378ba10c61741e34ae835ad5d05dd0ba0a069740d702e800005d00000ba000017400002e8e1385d1bc8eb9 (unpackNodes 93 48264 11 20 42 16834 12963666 0x4f107c069df9680b3bf110167879a034e628c059911380b31b090166303e034c2d44059814f80b2fdf901a5de9602cb92340596c7b80b2d11701a57de602cac154059528580d28f310164f8d202c99f8c0592af780d238c901643b6202c7ff4c058f19a80d1ba2d016322fa02c5a18c06898a880b0f86101617096029e2491d52fc5e2ee000000008e3308d175f397617138176170ae17cb6f74bb16998176 ([]))
private theorem n0pe:LocalCard 620 13 7 122000 48098 735328 1372 2588928834084071327586:=by
 have hp:localPageMix 620 13 7 122000 48098 735328 1372 0 7723896 n2Wt=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange69:=ShortCoverage 620 13 7 122000 48098 48098 48098 7 7 735328 1372 2588928834084071327586
private theorem n1T3:pageRange69 1703923 2352936 0 7:=
 shortAgree (xs:=ticketRows 121987 1372 63 0 0 4 0x9cc86fa89ad1752a5311f393ccabc64c3720d63f2f689206e5650482d81c80f91ab40ff1f240340ac6fe58948ed9ecbc3) Kq
private theorem n1T4:pageRange69 2352936 2894820 0 7:=
 shortAgree (xs:=ticketRows 121987 1372 63 0 0 9 0x15cc9cca9bde6657c6bac2be3acb70be5fcd6f4f44155ae2ed57a6e75dfc9ac17202aa335ea4dfe59cace806b8fe537aa34efcc1b09ab6c6e87d28edcba5c89a050fdeb66c4a540f22d20527062cd6382b24c9d3afe888cf8de6d4371e9224cd4f340e2164cb0498828a9a59af3) Kq
private theorem n1T5:pageRange69 2894820 3455021 0 7:=
 shortAgree (xs:=ticketRows 121987 1372 63 0 0 10 0x3026b306595f4dac8736970597d69e5e469915da43833d3b4bce1d1dc64eab1fc26197b145d948d9f82c82629128c8a69ae518f25c453078a890628e8f6f27fcdb585b3b945db077c1b5a7da24fc716f7a2dd7c9bdd9e00d8e6d875cfd166babcd6c83a56507bdbfac8df5bbf5f609baae11457ae706dad1029) Kq
private theorem n1T6:pageRange69 3455021 3566101 0 7:=
 shortAgree (xs:=ticketRows 121987 1372 63 0 0 2 0x3108d32c705630fe0006cd42984dfa56946e691d83bb59242) Kq
theorem n4Ta:LocalPlan 620 13 7:=⟨122000,48098,735328,1372,2588928834084071327586,n0pe,((n1T3.join n1T4).join (n1T5.join n1T6))⟩
end
section
private def n2Wv:List Node:=unpackNodes 97 0 9 18 64 1 8388687 0x1d6c0e23a38ac47320f885b858c70fed313823bc458ab9262c20c03b468e235b08c4154dc01a88264d9e8b621eab462a844262c6eb71184c6622f66bc45c47988487ecc6d57b312b681c4437792720c90014301e226be1c40f1f20175dee4d19da6214485629a232627d8bb10eab4e20b2a63195a2c6329a68c450de98c9b273112c266324070c644b018883fa318fa54621de38c6389d98c6a4d310c8ce63175b0c42bab98c50b531893506210d48c61e1f98835c13185dc86309f40c4108d98c045631000006300000c60000188ebdb319cf6a61 (unpackNodes 98 50260 11 20 40 18582 14227614 0x14ab5b0d28df061a502bf433a048a869402090d27ebba19cfca4c349f2b08673e0f50d27ae6e1a4f208c339e0ca8693b58d0d2747ee19ce6a7c349c37686737b310d26d2ee1a4d46ac339a0a186932a650d2619ce19cbd7fc34969b98672b6bf0d25243a1a4994f43391e4c8692063b0ce3a5221a464fac348a4bd8667c5607a4c4f64c380000000247d924a6083261c5f7646205cb5061 ([]))
private theorem n0pg:LocalCard 620 15 7 122000 50298 755178 1532 3146666539295676043512:=by
 have hp:localPageMix 620 15 7 122000 50298 755178 1532 0 8388382 n2Wv=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev pageRange73:=ShortCoverage 620 15 7 122000 50298 50298 50298 7 7 755178 1532 3146666539295676043512
private theorem n1Ua:pageRange73 1966065 2755425 0 7:=
 shortAgree (xs:=ticketRows 121985 1532 63 0 0 5 0x1751caf6c4c54b12445aa0b60b77f2caf3d90df6a2ed45fabda3d7484a317c3c71cc9dcd3ab87b1ec5889cb470e149b6795163133c44214f508822962c) Kq
private theorem n1Ub:pageRange73 2755425 3658560 0 7:=
 shortAgree (xs:=ticketRows 121985 1532 63 0 0 10 0x36ef6f88c564d69a0006fa67fb119f6fe87197a1800368736d504b04fe187c8b4001a88d668c517ae5f20cfb3042ce708b37f70607d71439c019644d31951092a95d3fbc102230b10ec6fdf9c1b5b4765a0f179dc261f6314ad6fdffae0d2b7bdef03178e23947e9de8635946e57b6b910c8f7d574448ab5769) Kq
private theorem n1Uc:pageRange73 3658560 3922711 0 7:=
 shortAgree (xs:=ticketRows 121985 1532 63 0 0 4 0xe5c3dc7c4c2c4712001ded8b71f156573c4d581a000ec6c8f85ccc80bf7ffd7d800744249bdb90dbdfaea42d40039167a) Kq
theorem n4Tc:LocalPlan 620 15 7:=⟨122000,50298,755178,1532,3146666539295676043512,n0pg,(n1Ua.join (n1Ub.join n1Uc))⟩
end
end
end Aster71.Bevel
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def n2Wx:List Node:=unpackNodes 1 0 8 18 64 1 5732266 0x1373962761425b0760f998c17189eb933bd5a7e6eb90f924540c24fc1c8b5787e5add99547bb592bd29f9ab36fe002b900a8453e6919ef9409f58d812a969bddbe5e2eec61e720ca48bef98ce07e46e09316c40b2204def94a04a50c3686474287e5b44bf929f8d90a156632717d8c975163248a98c8b8a620058800879663208a58c7ca6631dc358c715d631ae658c65c16317f518c59d46315249904d906311abd8800ae00104698c3ac9630d1ad8c2dff6309e258c021863000018c000063000018c0000632f3ad8cb95762 (unpackNodes 2 1642 10 20 44 8756 10291590 0x23d20a578f46e95e3c216568f44395e3c162568f41195e3c08e568f3d895e3bf9a568f39695e3be7e568f34a95e3cc7e578ef1d95a3caf2578eeb295a3c922578ee3295a3c6ee578ed9795a3c43e578ecd995a3c0ea578ebeb95a3bcc25789fbd95e1149e5683a9295e09d0256818ec95e0057e567edf895cfafad2b33ec83e4264702e296d4320cc3e8f81e1a424c50ce8633253e3e0c6e88f700000000c6010f8 ([]))
private theorem n0pi:Card 17 7 61000 25738 331573 656 336217458656101815144:=by
 have hp:pageMix 17 7 61000 25738 331573 656 0 5731789 n2Wx=true:=by decide+kernel
 refine plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n3cw:=ShortCoverage 620 17 7 61000 25738 25738 25738 7 7 331573 656 336217458656101815144
private theorem n1Uf:n3cw 2228207 3320034 0 0:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x2b2db37216c1b8dc91c42b2a8e1aba6a9edc60ef51926134c38aa6defa14f0b9c12b31784baf1c71b6de653a638f4739c4158b622c7031915e5b28941880c61abf4f1c06e24b02c338bb29b17ea984c72e7813510fcb804cbc6ba8cd71d895e3fc3244d649991a89ce6c77f97102d63bb06382876a5a5f1) Kq
private theorem n1Ug:n3cw 3320034 4279321 0 0:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 8 0x8b6ff8ef7376169db906d053062411f2fd1307b5e1a0c23bf1469917fa7083fc7cae0a3084f538c63efe0c9757136c1fec2a3b87f9968f5f67747a4e0d390cce70706673ce9ede4a2fa74483137fb89a5d7167c8d277de6b10ecd8d546917bcb54d42ca2dfdc44b46f19) Kq
private theorem n1Un:n3cw 2228207 3320034 1 1:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x29f5b37b3c1c14c557c42b2a8e1b126a9f3d2ab9a1baa134c38aa6a6fa157ddc99d689ec4aaf1c71b2be656382bbaa10dc158b622c7241915ef4c3cd7b03c61abf4f1ca7624ac7afa7b1e7917ea984c72df813dbcef33f7d106ba8cd71d9c5e421fc879d49ca1a89ce6c7913710a642d13cc9e076a5a5f1) Kq
private theorem n1Uo:n3cw 3320034 4279321 1 1:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x2187fdfa8cbd9b6ff2c00414c188457eccbe0d21effc106b02d562087f2222c3cb5a79a4233ee8ef8a3f9fc775eb214839082f3c7b624ddf19398aa343b4429bb32ce931f592170f9e397c20cce5cebe4a9cd38871cb26479430b7b4909f6f116fd0b109cf820ead7d5c682fbb92524c722fbfc44b43652) Kq
private theorem n1Up:n3cw 2228207 3246448 2 2:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x2879adf60ede21c98ac4db1896fac1693eff4b219587512ebf4536cd59c4b2d3536ef06456ae192bbb0e518fb06af35329152b247c2f5f8cab5be242b3b6c602b0ab5cc16130b418fc9511d17aa60deb35b7de483e36a264306aa827b7dd9dd8535d730f5f031dc9a691b8336ee17d2e0f0b98c75a538fe) Kq
private theorem n1Uq:n3cw 3246448 4279321 2 2:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x1d3dfe4b8de89eaf2241b414c187aefd4f986358babf6064fe3065e5bec4fb6f3cdb0b1c21bdc96187af8a08e1aba589270aaef68ee199d99f2c0efb6b310283a22198f4f438d15f6bdb1bd0c6e1a7de3fdc83eb8b73f3c0203b36b1d59816fd3c822c1b22090e4d3e6ce629b69d9446271b02c43334191) Kq
private theorem n1Ur:n3cw 2228207 3222138 3 3:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 8 0x9a86b031a91ce19916134c4a9e6947a36765893383a8c4b2f80a6b0266be75cc21643dd158b75b4eda5929e687faa4f824612c2d00bc462b9ee097ed534917eaac9f726d837ab3b208ca7586ba937fae305f056206b4914371da9ef5dfaef6d795b82a4aa4ac7524f27f) Kq
private theorem n1Us:n3cw 3222138 4279321 3 3:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 9 0x1b73fe4f7f1e915f7f81b414c186e7fcc9e8125143be608cfc62fdd3de97026933b721e8213d39b275877fca5ae20da66a0a6ed6a95f67d67e4e3e9d733ac32b97b987f07377b7d98e0900f0c2df471619dc57489345d8a05c3ab627f28ef6f382ef6df737cd0e2d1f87e5ebb46bd4aff01c90c42b2d44c) Kq
private theorem n1Ut:n3cw 2228207 3178323 4 4:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 7 0x2463a894c9cc811e8dc4c307f529c4e82d3cb616e5a11140bbcb229eb98bc696f75d72a455ad663eb44643d6db04564fab184af66d2faf88e3474f24639905f2a4d2acbc6045270a58fdd951aca30283b1d72f807de6b6afa47625ffaa) Kq
private theorem n1Uu:n3cw 3178323 4279321 4 4:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 10 0x5e6ff8328efe9a22b300105306179ff9c18ee468a8f4c1a406b2b63e7bf6748d8aa4a9908af9d9719a3e5f2c5bac0cd8542abc807e6cdf7388588897e4a10a4eb098dbc5d415768918f2cb83239044876872c5ad9723ca24f0c0dd18b5e63c23b248cb1ba9a039b58812820ee5c86e37c0af4010ecf27de323b06ac8d563eddd041b20bdc) Kq
private theorem n1Uh:n3cw 2228207 3167044 5 5:=
 shortAgree (xs:=ticketRows 60983 656 59 13 0 7 0x2083a7b8a5b55e0a2e04c3053438b167fe0b96898717315cbb1ae65c197e28fc8d47a0b0552d3a2fa576406734ceecb8ff182aeb696e1b880bc42b8227d7c5eaa211bc57e04805c44d832ff1aca30283ca97301a98b06d3cc07625ffaa) Kq
private theorem n1Ui:n3cw 3167044 4279321 5 5:=
 shortAgree (xs:=ticketRows 60983 656 59 12 0 10 0x243ffcae37e57b1c928358298311ebf884b5e1536649c19c02d1f983f77bf9e9b40bd6a111f2526d1ef94404157f13e1e0aaf151bea73b80a6611ccbf11051752ca975fd333e04566404983238d839c2ce53958302c2eef01ddb8d0f68ef0584b4f5eac0b60e6d5700f88771256c1aba7067087673bd1db1af929363bde50cc4131dfcd) Kq
private theorem n1Uj:n3cw 2228207 3178844 6 6:=
 shortAgree (xs:=ticketRows 60983 656 59 14 0 7 0x5cd6a2bdab92cb5bf6130c2056cce6d02ba484354023e2b976bc41ddf989d5a272cec260552d5d0542df226c516bd416168c157c50496ee261923cf5a003517ca99ffd772c109fa49b8fd80e359476be44e9748cdae7dfa3edc75a64c92) Kq
private theorem n1Uk:n3cw 3178844 4279321 6 6:=
 shortAgree (xs:=ticketRows 60983 656 59 12 0 10 0x15f7fc22248d49d4f9800829830b25f9bbccd734b14341a4069115fff7de3d804dc20d8115f37d0b26f994260c7b3d6620acf24251b57b92da20eb6490705275630eedbd319f7cbe441e643238d27a7f2e5443b2d044df7c181b9453c49f08535f8955ce480e6d5fb52587736fd32a36eb4608767aa034a9b119c1b92a1d13c41b22b2e) Kq
private theorem n1Ul:n3cw 2228207 3268709 7 7:=
 shortAgree (xs:=ticketRows 60983 656 59 14 0 8 0x35f388c97a7bf5008363c0c800069d6c627a3b3b7c130c0fd00000cf9577258a710462b574f0e000197a0c8ae2be3db4552d2b51000320c244d8ba8bba8c157710c00062373d0eca31e8717ca916ec000c0ca66a20ad7f283594697864837ab68a642b173d473a78958) Kq
private theorem n1Um:n3cw 3268709 4279321 7 7:=
 shortAgree (xs:=ticketRows 60983 656 59 0 0 9 0x1fe589bd0b3f85741ac14c18fb900324bf0ece20cdff39f7b7ee2b7defa68d088f863c3c97eb3008c5771856788751db3c70518e6539828ba6e60e8f8fde201c98e018dc4c8c722cd944380ede90ecdb0f43807412ed379cae8726a4559b800fe42f5698bc43338188) Kq
theorem n4Te:ShortPlan 620 17 7:=⟨61000,25738,331573,656,336217458656101815144,n0pi,((((n1Uf.join n1Ug).stack (n1Un.join n1Uo)).stack ((n1Up.join n1Uq).stack (n1Ur.join n1Us))).stack (((n1Ut.join n1Uu).stack (n1Uh.join n1Ui)).stack ((n1Uj.join n1Uk).stack (n1Ul.join n1Um))))⟩
end
section
private def n2Ww:List Node:=unpackNodes 1 0 9 18 64 1 8553483 0x1db6ffd976f863c692b2ee7e6bed6e26e44b87b32f0b3bf6dde17ec575918eb9edc96b1c5f67ea2a5aa7aeb2736a1fb644f5f5006540188387dafbb9fb25648c86f0b65d6762fda2d09c8912e064a739bed41007d87c5031bd543939203feca760cb0da4564c112df679afbec5cd1324b2fc6415a5ec82a0759250a63209b3e6412a36c823e559244483208232640f77ec81d4ed9000490006e9d640cfecc8184f9902d73b24539a640996cc811865921f6032037b7640614ac80a6e992112e32002146400000c800001920000320f1e2641ddbac7 (unpackNodes 1 492 11 20 43 18114 14093627 0x2da90a5bdb519cb7b6a2196f6cf492dada7ee5bd8cfd4b7b0d0296f60cb92dac10625bd7f95cb7af78f96d5e8712debb8865bd73c8cb7ade3096d5b1b52deb424e5bd62a8cb6abddb96f566792dea9e9a5bd4c5d4b6a8d1796f4fba32de9ab2e5b52d374b7a45da96f45e012de84daa5b4fc914b79d94996f36afd2dd32be52d9fbad1f70c4fd0c464d3264cf9524fb127f312c18acc1927a6f87d8f2768fb00000000 ([]))
private theorem n0ph:LocalCard 620 16 7 122000 51760 667388 1468 3511153046143594118261:=by
 have hp:localPageMix 620 16 7 122000 51760 667388 1468 0 8553178 n2Ww=true:=by decide+kernel
 refine localPlainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem n1Ud:ShortCoverage 620 16 7 122000 51760 51760 51760 7 7 667388 1468 3511153046143594118261 2097136 3280376 0 7:=
 shortAgree (xs:=ticketRows 121984 1468 63 0 0 7 0x6d678d37e01ad0580e0c837df58e8d21d870a99209b608ad7a27a4ecf50b89dc062ae535ecc8fdecf1edd8b982f56456963fd128a364f84621d4ab091b0dacff2a637a27811951f3757595284b8fabe074bb259223) Kq
private theorem n1Ue:ShortCoverage 620 16 7 122000 51760 51760 51760 7 7 667388 1468 3511153046143594118261 3280376 4101016 0 7:=
 shortAgree (xs:=ticketRows 121984 1468 63 0 0 7 0x7da8789af9066b93000fa4e5fe658a3f315b6e8b0007bd663e8bd7dcdbb3b04cc0a3bea2eef0a171fc64631c60d9ceb15f4f43b914e1e7aaf05adf907b93a1bd9cd54774b0536be423bfd9ec029a4187a83db40004) Kq
theorem n4Td:LocalPlan 620 16 7:=⟨122000,51760,667388,1468,3511153046143594118261,n0ph,(n1Ud.join n1Ue)⟩
end
end Aster71.Bevel
section
end
end
end
