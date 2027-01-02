import ProximityPrize.SubmissionLower.ShortCost18
import ProximityPrize.SubmissionLower.TicketRapid18
import ProximityPrize.SubmissionLower.PeakRowGroup10
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Use the same upper height U in both the fee curve and the interpolation
trapezoid. This reduces the charge for a trace shorter than 890. -/
noncomputable section
namespace aaa.aap
section
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{U:ℕ} [NeZero U]
variable{θ x y z x' y' z' R R':ℚ}
def otA(U c m n t x y z r:ℕ):=
 decide (U*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem otF(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:otA U c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 simp only[otA,decide_eq_true_eq] at h
 have he:U*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure ott(U b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:U*k<y
 cap:y≤U*l
 aaK:Cut (a4T b u) (U*(both b u a w l+aaE b u l)) (aaE b u l)
  (U*both b u a w l*47205) y (y-U*k) y (y/U)
 aau:Cut (a4T b u) (U*(both b u a w l+aaE b u l)) (aaE b u l)
  (U*both b u a w l*aaN u) y (y-U*k) e (y/U)
theorem ott.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:ott U b u a w l e x y)(h₁:ott U b u a w l e x' y'):
  ott U b u a w l e (aax θ x x') (aax θ y y'):=by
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
 have hY:aax θ (y/U) (y'/U)=aax θ y y'/U:=by unfold aax;ring
 have hD:aax θ (y-U*x) (y'-U*x')=aax θ y y'-U*aax θ x x':=by unfold aax;ring
 constructor
 · exact(aax.self θ 0).symm.le.trans (aax.mono h h' hx hx')
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
def otB(U b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (U*k<y∧y≤U*l) &&
  otA U (a4T b u) (U*(m+n)) n (U*m*47205) y (y-U*k) y y &&
  otA U (a4T b u) (U*(m+n)) n (U*m*aaN u) y (y-U*k) e y
theorem otH(he:0<e)(h:otB U b u a w l e k j=true):
  ott U b u a w l e k j:=by
 simp only[otB,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=otF ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=otF ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
theorem otL(hp:0<y)(he:0<e)
  (hc:Cut c (U*(m+n)) n (U*m*47205) y (y-U*k) y (y/U))
  (hd:Cut c (U*(m+n)) n (U*m*t) y (y-U*k) e (y/U)):
  aal c m n k ((U:ℚ)/max 47205 ((t:ℚ)*y/e)) (y/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 unfold Cut at hc hd
 have hpay:(((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)):=by
  push_cast
  field_simp<;>ring
 rw[hpay] at hc hd
 unfold aal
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
theorem ott.slope(he:0<e)(h:ott U b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧U=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aal (a4T b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,U/κ,y/U,hk,by positivity,by rw[lt_div_iff₀ (by positivity)];simpa only[mul_comm] using h₀,by rw[div_le_iff₀ (by positivity)];simpa only[mul_comm] using h₁,
  ?_,?_,?_,otL hy he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
def otv(U b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧ott U b u a w l e k y
def otx(U c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*U*t/((38*y+78*U*x)*z)+(U/2:ℚ)*t/(y*z))<c
theorem otx.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:otx U c m n t x y z R)(h₁:otx U c m n t x' y' z' R'):
  otx U c m n t (aax θ x x') (aax θ y y') (aax θ z z') (aax θ R R'):=by
 have hT:aax θ (38*y+78*U*x) (38*y'+78*U*x') =
   38*aax θ y y'+78*U*aax θ x x':=by unfold aax;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[aax.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*U*x by positivity)
  (show 0<38*y'+78*U*x' by positivity) hz hz' (show(0:ℚ)≤20*U*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(U/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,aax.add,aax.add,aax.add] at hs
 exact hs.trans_lt (aax.lt h h' h₀ h₁)
theorem otN(hi:0< i)(he:0<e)(hj:U*i<j)
  (h:otA U c (U*(m+n)) n (39*U*t*j) j (j-U*i) ((38*j+40*U*i)*e) j=true):
  otx U c m n t i (j-U*i) e (j/U):=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have hs:=otF ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*U*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(U:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold otx
 have hsize:0<(38:ℚ)*j+40*U*i:=by positivity
 rw[show((U:ℚ)*(m+n))/(j*(j/U))=((m:ℚ)+n)/((j/U)*(j/U)) by field_simp<;>ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-U*i)+78*U*i=38*j+40*U*i by ring]
 field_simp
<;>ring
structure otu(U b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:U*k<y
 cap:y≤U*l
 aaK:Cut (a4T b u) (U*(both b u a w l+aaE b u l)) (aaE b u l)
  (39*U*both b u a w l*47205) y (y-U*k) (38*y+40*U*k) (y/U)
 aau:otx U (a4T b u) (both b u a w l) (aaE b u l)
  (both b u a w l*aaN u) k (y-U*k) e (y/U)
theorem otu.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:otu U b u a w l e x y)(h₁:otu U b u a w l e x' y'):
  otu U b u a w l e (aax θ x x') (aax θ y y'):=by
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
 have hY:aax θ (y/U) (y'/U)=aax θ y y'/U:=by unfold aax;ring
 have hD:aax θ (y-U*x) (y'-U*x')=aax θ y y'-U*aax θ x x':=by unfold aax;ring
 constructor
 · exact aax.pos h h' hx hx'
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hZ:aax θ (38*y+40*U*x) (38*y'+40*U*x')=
     38*aax θ y y'+40*U*aax θ x x':=by unfold aax;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*U*x by positivity) (show 0<38*y'+40*U*x' by positivity) (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hZ,hY,hD] at hr
 · have hr:=otx.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
def otC(U b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (0<k∧U*k<y∧y≤U*l) &&
  otA U (a4T b u) (U*(m+n)) n (39*U*m*47205) y (y-U*k) (38*y+40*U*k) y &&
  otA U (a4T b u) (U*(m+n)) n (39*U*(m*aaN u)*y) y (y-U*k) ((38*y+40*U*k)*e) y
theorem otI(he:0<e)(h:otC U b u a w l e k j=true):
  otu U b u a w l e k j:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 simp only[otC,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=otF ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*U*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,otN hk he ha h₁⟩
theorem otM (hu : U≤890) (hk : (0:ℚ)<k) (hp : U*k<y) (he : 0<e)
    (hc : Cut c (U*(m+n)) n (39*U*m*47205) y (y-U*k) (38*y+40*U*k) (y/U))
    (hd : otx U c m n (m*t) (k:ℚ) (y-U*k) e (y/U)) :
    aam c m n k ((U:ℚ)/max 47205 ((t:ℚ)*y/e)) (y/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  unfold Cut at hc
  have hpay : (((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)) := by
    push_cast
    field_simp <;> ring
  rw [hpay] at hc
  unfold otx at hd
  unfold aam
  have hh : 0<y := lt_of_le_of_lt (by positivity) hp
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/U-k=(y-U*k)/U := by field_simp
  have hsmall : (U:ℚ)/max 47205 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47205:ℚ) ≤ max 47205 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm,show (U:ℚ) ≤ 890 by exact_mod_cast hu]
  rw [show (38:ℚ)*(y-U*k)+78*U*k=38*y+40*U*k by ring] at hd
  rw [Gauge.aa7,ite_eq_left hsmall,Gauge.aaD,hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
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
theorem otu.slope(hu:U≤890)(he:0<e)(h:otu U b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧U=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aam (a4T b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have hU:0<U:=Nat.pos_of_ne_zero (NeZero.ne U)
 have hUQ:0<(U:ℚ):=Nat.cast_pos.mpr hU
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,U/κ,y/U,hk,by positivity,by rw[lt_div_iff₀ (by positivity)];simpa only[mul_comm] using h₀,by rw[div_le_iff₀ (by positivity)];simpa only[mul_comm] using h₁,
  ?_,?_,?_,otM hu h.step h.above he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
def otw(U b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧otu U b u a w l e k y
section
variable{x y:ℕ}{xs:List Node}
theorem ott.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:ott U b u a w l e i x)(h₁:ott U b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   ott U b u a w l e s z:=by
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
 have hI:aax θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold aax θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:aax θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold aax θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ ott.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
theorem otu.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:otu U b u a w l e i x)(h₁:otu U b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   otu U b u a w l e s z:=by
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
 have hI:aax θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold aax θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:aax θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold aax θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ otu.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
def otD(U b u a w l e i x j y:ℕ):=
 (otB U b u a w l e i x && otB U b u a w l e j y) ||
 (otC U b u a w l e i x && otC U b u a w l e j y)
def otz(U b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (otB U b u a w l e i x || otC U b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && otD U b u a w l e i x j y &&
   otz U b u a w l e j y xs
theorem otG(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:otz U b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (ott U b u a w l e s z∨otu U b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[otz,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (otH he) (otI he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[otz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[otD,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=ott.segment he hi hx hkj (otH he h₀.1) (otH he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=otu.segment he hi hx hkj (otI he h₁.1) (otI he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def ots(U b u a w l e q t r:ℕ):=
 otv U b u a w l e q t r∨otw U b u a w l e q t r
theorem otE(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:otz U b u a w l e i x xs=true):
  ots U b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=otG he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def opk(U b u a w l e i x:ℕ)(xs:List Node):=
 decide (aaI u≤a4T b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && otz U b u a w l e i x xs
open aab
theorem otJ(h:opk U b u a w l e i x xs=true):
  Basics b u a w l e∧otz U b u a w l e i x xs=true:=by
 rw[opk,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure oiO(U b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,ots U b u a w l e q t (r t)
theorem nsA(h:opk U b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→fRG (count a w b u q) w u q 0 i x xs≤c):
  oiO U b u a w l e c:=by
 obtain⟨ha,hc⟩:=otJ h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>otE ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[fRH _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[a5h ha.aaS ha.residual,total,adI.loop_eq]
 exact hv
theorem opl(hp:opk U b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→hWL a w b u q i x c xs=true):
  oiO U b u a w l e c:=by
 have hp':=hp
 simp only[opk,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine nsA hp ?_
 intro q hq hk
 refine hWK ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
end
end
section
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{U:ℕ} [NeZero U]
theorem otK(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:ots U b u₁ a w l e (aab.width H) n r)
  (hd:d≤U)(hlim:U≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope hlim page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (bmv hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end aaa.aap
end
noncomputable section
namespace aaa.adH
open aap
variable{M b u h:ℕ}
def oiP(M b u:ℕ):=
 ∃a w l d c,oiO M b u a w l d c ∧
  hQb M b u a w w w u u l d c (131071*b) ((b+u)*178276+1) 0 u
def otr(M b u h:ℕ):= ∀L g,(131071+h)*b≤L→ L≤(b+u)*178276→ g≤u →
  ∃a w l d c,oiO M b u a w l d c∧bka b u a w w w u u l d c g L h
theorem oiP.apply(p:oiP M b u)(hm:M≤890)(hh:h≤M):otr M b u h:=by
 obtain⟨a,w,l,d,c,hc,hp⟩:=p
 intro L g hd hl hg
 exact⟨a,w,l,d,c,hc,hp h L g hm hh hd
  ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩
end aaa.adH
end
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
theorem Trace.oty{U:ℕ} [NeZero U](hlim:U≤890)(ht:D.natDegree≤U)(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hp:otr U H.totalDegree (Raw.index H) D.natDegree):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 have⟨hlo,hhi⟩:=aTr H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp (altitude d H) (aTw H-H.totalDegree)
   (aFu d hh.prime.ne_zero) hL (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(aab.ahg (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.abd _ (a5D hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact otK hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) ht hlim he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
end aaa.aap
end
end
section
namespace aaa.adH
open aap
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
section
section
private def opm:List Node:=hWO 1 0 7 16 64 1 3411785 0x1d45f8f998f1ac65a689a779bcaf8eb296716b794d5a5c7a2158c9cbc9528a50c74cc6ea3ced3bc945e60e3b56ac4039c02c5f31d5c76341414cc854f27c571bc874e1f7b2923978e2b5f18cca126a1ca0f8af8d1755d177b286d10c6ca4b8c98cd39272a723954e44809c83ad38fc8a71e374e39b29c6de538d0b2718b34e2e989c579138a3ca7130e4e233e9c40c538760270d4d4e17b49c0a1d380002700004e00009c0001380002700004e8a129d12a53a14a26 (hWO 18 11627 8 18 42 3602 4674829 0x2f081dfbae937aea01deba11b7ae66fdeb9f037ee267deb80cf7addd9deb6d6b7ad8aedeb642b7ed2c3deb3e037acbfddeb20eb7ac74fdfaff337abb17dead80b7ab083deaaa3b7aa716dfa74277a9565dea343f7a83f6de9f3537e6f16de98c9f7a5610de91ebf7909db6734cc54c000000280e900ca875218d70a436831730fb148be0d51 ([]))
private theorem oiQ:Card 15 5 61000 28822 475452 956 142003080718803344648:=by
 have hp:aa1 15 5 61000 28822 475452 956 0 3411349 opm=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n4z:=hQb 560 15 5 61000 28822 28822 28822 5 5 475452 956 142003080718803344648
private theorem oi2:n4z 1966065 3565521 0 0:=
 shortAgreeF (xs:=hWN 60985 956 60 14 0 10 0x4e1a0b1bb675b99020803b667d05221f775441552144cc113389735bcde3d218354d09a401fb0ad0662a9d033aac1c1766742f2dd09968e9be9a24879cf9298402b3d6a6be9ad09590462817985228aa3b73059bb5baefc98aeb065a621597b398c648eddf0065087b23e09088557d09b31e9734a9092219fc78f8d703562f593dffb08e1fd259) Kq
private theorem oi3:n4z 1966065 3502048 1 1:=
 shortAgreeF (xs:=hWN 60985 956 60 14 0 9 0x4b9a0458689951ca6e400b56fdf5019f0b6f69c17f6abc22327a7456c9dd1bb1ac659bfac31af9e075d59cb022ce75d98e8c30ad0ad864a5b94ad95c8069d0c3daa77a9698da7f6b60e167e2444fa7eec777959894c8122600fb064a5adfe7d21894138c2cac8fc879a36d358aad7bae2dd38dfd19c91216c82) Kq
private theorem oi5:n4z 3502048 3565521 1 1:=
 shortAgreeF (xs:=[⟨64231,956,3565520,588946788063591505,5034⟩]) Kq
private theorem oi6:n4z 1966065 3452978 2 2:=
 shortAgreeF (xs:=hWN 60985 956 59 14 0 9 0x22dfffbe19a42765de014b4b03147d3d84cdc49843f9404563a788a4a7621e1afc9223000c8bbdd5d59ce37f4199bbb0766219632142f93b56c6480884fe805529d0f968df4a7ca4c01c132e09f4f0e10e986555a3645dfa53018a94d0e5f8dc3a4cf559e58f003c5191c0c6d17941ffb5747d3fc8fa112c9) Kq
private theorem oi7:n4z 3452978 3565521 2 2:=
 shortAgreeF (xs:=[⟨64373,963,3565520,589058172308995718,4415⟩]) Kq
private theorem oi8:n4z 1966065 3386529 3 3:=
 shortAgreeF (xs:=hWN 60985 956 59 14 0 9 0x1c97f891d9d9f4325d411b3aca03d6fc9f24dc583c30f03f61a0668d3745a3779d5f1a4c0bcb7cf193aedfea76ee30babb02015b04baca7ae3e32b9242f39c5228cd6864ab3d66bc636f227f0cc4d06eee6e63b9eb1467573d21ec90c2a619fc0d7f48f147a4b23ad12a68cc91750d396f22b2d748d2078f9) Kq
private theorem oi9:n4z 3386529 3565521 3 3:=
 shortAgreeF (xs:=[⟨64373,963,3565520,589110790867344579,3379⟩]) Kq
private theorem oja:n4z 1966065 3262279 4 4:=
 shortAgreeF (xs:=hWN 60985 956 59 14 0 9 0x137febe1ba72b02d2c422b1c7462d2bb092275ceb3ac78635dd5b268d71b02a00314717310ab15ea8f8fda9a1af8d3ec5182a54e23da551a49a5e00e39578c4da76a3b594f2cbf215dfa395d0c54aa5cae95620a6515e417c461e08cee3e59ebd8e3fc66b631ce3910afda60f771c9ca252deb4008a2005a0) Kq
private theorem ojb:n4z 3262279 3565521 4 4:=
 shortAgreeF (xs:=hWN 60985 956 60 12 0 2 0x85e82d04ed0a62320600ed99f4226dff76132257dc1241434a3b3) Kq
private theorem ojc:n4z 1966065 3426180 5 5:=
 shortAgreeF (xs:=hWN 60985 956 59 14 0 9 0x1fce310ec4d96e84133447830003d29d8e0952a57184362d62c000756deac42029f2f0c2ba3aa4000e2165fa475ef49620d5fdbd0001b2b5f059efe4d5c53a96a7d0003468f12b55f9ffc8cf4e44fe00064c978ea0b3481d184936a042d0c2b30d0ff9acc103b5169b3709178da52631cddd8488a105f8) Kq
private theorem oi4:n4z 3426180 3565521 5 5:=
 shortAgreeF (xs:=[⟨64373,963,3565520,589136163273211810,0⟩]) Kq
theorem opK:n4J 560 15 5:=⟨61000,28822,475452,956,142003080718803344648,oiQ,((oi2.stack ((oi3.join oi5).stack (oi6.join oi7))).stack ((oi8.join oi9).stack ((oja.join ojb).stack (ojc.join oi4))))⟩
end
section
private def opq:List Node:=hWO 1 0 9 18 64 1 5206936 0x83312518d9571515bd768059e5440d712e7ad2bb4e769771e9d092f7204b25ecbbb2caf4df3bb292d2489dda3d2cbb00306008c1f6ed1184dd8d5704a27e9ee181baeeec8914a8644425bc89776748aeec2ce1125666196b553f763d2bdbe50412597e9cbb2cdb7762261d2c424525480674a8f862951dfa12a396625000c1000de3e951aa812a3307254616c4a8b9709515fd12a2990a544e3d4a8929695112ed2c1f9aa5439bc4a000bc000d3d12a17e1a542a864a84a829507fcd2a047725400004a8000095000012a0000254a3fd4a9431a94 (hWO 1 460 10 19 44 13132 9001157 0x7880ee13c332709e09f783f0583c277ea1e0fbf52709df18784eefabc1f7761e13b93ef07dc69784ed8b1c1f6b07e13b3aaf09d84f783ebe0fc275842e0faaa3709d3efb84e8f4bc1f4321e139cedf07ccff384e526dc1f219be138b76709c243783dfba9c26ed13e0f6f3bf09b277b83d6d6fc2352a07096001aee222484945e34962b48e5d8cd401be44c389655758bbaa23a5d40000000a777976 ([]))
private theorem oiU:oiO 560 2 6 122000 45029 407796 1686 1054475510696436753122:=by
 have hp:opk 560 2 6 122000 45029 407796 1686 0 5206659 opq=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opB:=hQb 560 2 6 122000 45029 45029 45029 6 6 407796 1686 1054475510696436753122
private theorem olD:opB 262142 699394 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xa3840daeb87188e1508aac01a2c4bb60e02431617c8a72efa055e8b4a1f04b617c09c7b99d20b130fb3524d57b08e372997057a2206cc6fda807d5aa) Kq
private theorem olE:opB 699394 845492 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xab820ef2ebe53c11540ce6b3ab11b2133a4926ad540cc792a928365ac49f0585530c40ada769083234dc8761528bc429a562364777cb6ee1518b32e5) Kq
private theorem olG:opB 845492 951748 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xb141c2cb4aaff8712c0e85c3b09a81bb6ece728d2b8e5711af290697e5d087412a8def4daddcd6fd63f665fd2a0d91e9acca56d16c6ee309298d4416) Kq
private theorem olH:opB 951748 1028785 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 4 0xb57ddfab11ac1385048fb2b0b4c52debfb4796f12e0f7ecdb39808d4cb9c32dd2d0f2bcab27e86957b5001dd2c8eddf7) Kq
private theorem olI:opB 1028785 1101029 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xb9641479c2a6eb110710cce4b8e4fe49665b35750690a921b7f5e5a88d263445061065afb719793b93fc4e110590276db659520bb98d1e0d050ff0f3) Kq
private theorem olJ:opB 1101029 1179389 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xbdb021f4c920324d0991fefcbcfec13dc89db5190991ce08bc2f13ff8449f6890891942abb5242e6b6a5d1e9081156ffba59baa15cf20c1507911182) Kq
private theorem olK:opB 1179389 1217723 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 3 0xbfc8af375e925850e29294babf2bd0765372a3b8e292681fbe79c49df4b807c50a92367d) Kq
private theorem olL:opB 1217723 1277052 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xc2fca7ae9d06dc80e5137c7bc296864d6e862a20e4935fbcc1d875b95c803220e4132a28c1289da9571fa180e392f8adc08d66efdda233c4e392ccc9) Kq
private theorem olM:opB 1277052 1342832 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 5 0xc6972a835cc1ba24e7947d6fc5f478f87b358000e714504ec53aac8765fa22f4e6941cf6c485dce027e1d210e613ea7bc3bc6baf393d443ce593b1fe) Kq
private theorem olN:opB 1342832 1378311 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 4 0xc88c7e985801a290e9150806c86b8ca82ed5fe00e914febbc7c825ea30de6530e894d1c9c7262a63a39837f8e814a519) Kq
private theorem olF:opB 1378311 1426209 0 6:=
 shortAgreeF (xs:=hWN 121998 1686 62 0 0 4 0xcaa66c7e01d2fa100015c320c9c4c9a182b5dc600015747ec912bb090e5d1be0001535edc8c62c1c6c271be800151b71) Kq
theorem opO:oiP 560 2 6:=⟨122000,45029,407796,1686,1054475510696436753122,oiU,(((olD.join olE).join (olG.join (olH.join olI))).join ((olJ.join (olK.join olL)).join (olM.join (olN.join olF))))⟩
end
section
private def opr:List Node:=hWO 1 0 9 18 64 1 4324801 0x1625c5e118714ab4d4ee2ae452f113facb08ab125d578778a9192f042d192a16da96d28017861669c082a5a5e811bbc4e9d777006a40135a0de25f11bc1dbe49558ffdc521e85e1c40d960e1144b890d2f109485e065f624b33452e7acd6f08d6ab80ba7e4bb7bc17868ee2ee5094a589cc34b130809624e812c46fb2548a154b10a4296200412c3d0c25475a54b0e084961a8512a005880064864a8bf0c96166f12c29eda584de34b08ec295106f92c1dc4a5835424b05d3e9507dcd2c000025800004b0000095000012c0000258a5834b1436694 (hWO 1 487 10 19 43 13570 8734764 0x3cea8f11e70a388f35d9c479775e1fcc1b711e5ae788f2a45c47914ae1fc8cf711e3eab88f1b25c47892fe1fc472f11e191788f06e3c477e3ee1fbe85711de5a388eeae7c476f04e1fb631711d9caf88ec2d9c4758fde1faa04711d30c388e82c7c3f39a4e23974df11c889388e2405c3f03e8e21bd9db88b868578121962524b4d4b56d11af06cbf0e12424e4b2d1ae5e165912ee0000000 ([]))
private theorem oiV:oiO 560 3 6 122000 45237 592948 1709 1049242368573906333960:=by
 have hp:opk 560 3 6 122000 45237 592948 1709 0 4324524 opr=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opD:=hQb 560 3 6 122000 45237 45237 45237 6 6 592948 1709 1049242368573906333960
private theorem olO:opD 393213 728404 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xa66f3da447f1785d4a8b1d53a49b0664f4b47775760a966f9e554095f6cd7e497488e009) Kq
private theorem olP:opD 728404 847608 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xad0f6903a98a61654a0ceef7ac2ef3f2539851854c8cb200a9843adb99a020ad4b8bf739) Kq
private theorem olX:opD 847608 933942 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xb1c62586e187c6cd240e4035b07529ee6ac35411238de2d1aeb6e87344c2e4a1228d664c) Kq
private theorem olY:opD 933942 1017620 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xb66f47f9d771a80d268f8713b53e457cd0183701260f340fb3b026895811cc35250ec71b) Kq
private theorem olZ:opD 1017620 1058466 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 2 0xb8a9a38ab0ab20d8fe1026a1b7afd37470e8ad68fd8fe096) Kq
private theorem ol0:opD 1058466 1142804 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 4 0xbd4f26616f33dcc901117013bcdce850c89a0a0d009150f2bb65212aa17be1f0ff90e92fb9efeed4240e7488fe90816c) Kq
private theorem ol1:opD 1142804 1196266 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xc04ab60300f15701029240e9bfb77dfabc643b01029218b2be8762b1fac29b190191c5ae) Kq
private theorem ol2:opD 1196266 1223998 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 2 0xc1cf6f2282db5238db12ad3dc13605136d8f6fb8da92826e) Kq
private theorem ol3:opD 1223998 1285980 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 4 0xc534776f56528954dd939f5bc4c89bc23c340ef0dd138172c39fae31cbb6ae2cdc932ef3c29b2ec178c800ecdb92e650) Kq
private theorem ol4:opD 1285980 1350306 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 4 0xc8c6a568e5c8a150e0149aa1c7e15d0492bcef20df945be0c6cd757a7fdefeecde941025c605770c1a7add38de13d916) Kq
private theorem olQ:opD 1350306 1379979 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 2 0xca7039cba0671988e1150e8ac9a54de254b56b20e094d760) Kq
private theorem olR:opD 1379979 1404819 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 2 0xcbc93936ca492c38bb156f92cb1a35c97b1d07fcba953e5e) Kq
private theorem olS:opD 1404819 1455741 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 4 0xce931b42fd32e320bd16367ccdedb57db8e3f99cbc9608accd4fc8fd24e1c350bc15dcbbcc79b51e0e3395a4bb95a0e5) Kq
private theorem olT:opD 1455741 1512282 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 5 0xd1b48e040f1f5078bf971359d167eca77f59dc50bf16fe65d0899f6095e833f4be96c136cfe71e91616f99d4be16946ecf3c611964d5ac90bd966556) Kq
private theorem olU:opD 1512282 1547402 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xd3aaf3af5ffc952cc1179c89d303a69b46108220c0976f1ed26656d3c760302cc01743f0) Kq
private theorem olV:opD 1547402 1582848 0 6:=
 shortAgreeF (xs:=hWN 121997 1709 62 0 0 3 0xd564f1afe49d0230001826ffd4c94303a95967c00017f30fd448b3f82d4749d0c197c74c) Kq
private theorem olW:opD 1582848 1604485 0 6:=
 shortAgreeF (xs:=[⟨105537,1709,1604484,3862143605074847452,0⟩]) Kq
theorem opP:oiP 560 3 6:=⟨122000,45237,592948,1709,1049242368573906333960,oiV,((((olO.join olP).join (olX.join olY)).join ((olZ.join ol0).join (ol1.join ol2))).join (((ol3.join ol4).join (olQ.join olR)).join ((olS.join olT).join (olU.join (olV.join olW)))))⟩
end
section
private def opu:List Node:=hWO 1 0 9 18 64 1 3634505 0xfc802e3abbbdbeff77488f528db6bb86d637bbc7f792b2453c9765bc5dec394bb119824a8c8ea595bfbddd9cdf70226fc96aa082ef4eb4dda957fbbd15db77402192abf72b86713abb3d4e32b1eb28972b26dde4601bb8e0fe49708ee59106a5dd3c027019f40967d21eeeed13dd8b7614b16352952b41d2a54ad258a3474a93c6695267d92c49c4a548dfd4a910949520d252c3e32254763c4a8e150961a5c52a316ca545cb74b0aa6e95138f12a2390a5440524b071189508c392a000025800004a8000095000012c0000254a4e34a943ba94 (hWO 75 38703 10 19 41 13903 8584754 0xe13539df08d4cef83f8e77c1c033be0bff9df04eecef81e4e77c0a433bdfe339d6ffdacef7f2be77bf2df3bdf5ef9def911cef7b82e77bd3333bde0799d6efbecef766ee77ba6db3bdcc7f9dee26ecef6f1c677b66333bda4839d6ce91cef6409e77b031f3bd710d9deaf2acef523e677a60f73b5f6babc260644b40000000719a0e24b53296928602544bed09a948192c ([]))
private theorem oiW:oiO 560 4 6 122000 45094 419791 1350 1036639859019971746750:=by
 have hp:opk 560 4 6 122000 45094 419791 1350 0 3634229 opu=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opH:=hQb 560 4 6 122000 45094 45094 45094 6 6 419791 1350 1036639859019971746750
private theorem ol5:opH 524284 892646 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 4 0xae8167c76119cf5dd28d9ee5acf710b613535805fc0d2cc1a9ef38cd1b5efcbdfb0c5809a6427cd5c97f0c8a1c0b4a41) Kq
private theorem ol6:opH 892646 1024135 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xb5bd4a5be23e9ad1d60fa086b571d0969d372331d60f8bc5b40b0a6a476acfd1d50f2931b26d8b1347d62e51d48eb70db088974953a805c9d38e3029) Kq
private theorem omg:opH 1024135 1111133 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 4 0xba746362c71d58a5af90f45cb925a90df68fa4a1af1096f8b7fe483c689c9d6dae1043f4b6a132e70510ca79ad8fe161) Kq
private theorem omh:opH 1111133 1194810 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xbf129d821eb00979b2123b39bed9654a02f81529b2122ba8bdd17801fa5c061db191e305bcdc74b991484af1b1119f93bbc3ef316a853ca1b09151c0) Kq
private theorem omi:opH 1194810 1236652 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xc1565f5e76787a918c12deabc0673fa5e0b670118b129b38bfbe9f2d811748798a926b39) Kq
private theorem omj:opH 1236652 1314350 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xc5935ad7df0247618e940e2dc4b3eb81f84c59598e13cfebc3d3e4cb8bd5c47d8d9391a9c2f5b2ccae82159d8d135367c218830e53533fc18c131525) Kq
private theorem omk:opH 1314350 1370468 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xc8adffb924218c219094e963c87ecff20b0302f99094dc6ac7d06731c40cd9f99014ac6bc730632db37ad4c18f948051c66b0e29c45425c98f1449d7) Kq
private theorem oml:opH 1370468 1393386 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xc9ee3c796d6965196b1542e9c9c4d2d4a2f188316b15373cc94d6851e6bd29698c9514da) Kq
private theorem omm:opH 1393386 1440208 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xcc76e5258ffaab756c95f9cfcc2435b4b664ea316c95e276cb875822655e4e016c15b65ccafca59d238d2fd96b958f72ca85d2c8963336196b956db8) Kq
private theorem omn:opH 1440208 1504932 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xd002c768f5f482596f96f6a3cf5c14098bf8ae056f16c89ecea7438445f726696e96964bcdea60a031c9e4d96e1661bdcd2f0081a7c5ec116d962d6c) Kq
private theorem ol7:opH 1504932 1545040 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xd23b24a5445f60317117934fd2130e07fe5bfa2970978845d18ff46ff4a7cbe17097646ed11f2f1641eb63c970174523d09b277262ca523d6f9720b5) Kq
private theorem ol8:opH 1545040 1560735 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xd318ce11f18849b14c17d09ed308db79fcbaaa414c17cbecd2b10f4d36407a697117b39d) Kq
private theorem ol9:opH 1560735 1580554 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xd42ab78a5ae571e54d181e09d3e186a1dfca07fd4d180988d383aa3789682c454c97eec5) Kq
private theorem oma:opH 1580554 1620486 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xd6556fe792675cd94e98ba05d6153356dec411954e98a822d594d553c50d27dd4e18843ad51dcbdff5ce511d4e1862b5d4b105205b6388c54d984418) Kq
private theorem omb:opH 1620486 1672682 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xd92f7e5696ecc271511985e9d8a09988ed8d618950995e39d80cea6b302eddb1501934fcd77475d4450af0314f990a69d6e1265293f487214f18e12a) Kq
private theorem omc:opH 1672682 1711431 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 5 0xdb53c9d15863d971529a1d46dafee3c29eec0b21529a05f9da99d66eb0e23d295219ea0bda2ae6ef200763d15199cb8dd9b35af5df6faa515199aa42) Kq
private theorem omd:opH 1711431 1730469 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xdc61dba4e312aff1539a67a4dc25ca8749c07171531a5713dbbf3eaae96fd011531a3ae4) Kq
private theorem ome:opH 1730469 1748715 0 6:=
 shortAgreeF (xs:=hWN 121996 1350 62 0 0 3 0xdd27c8ef7adcf790001aaeeadcd3d0ae56eee7a0001a8c70dcb1fe2267ab59f1539a7d9a) Kq
private theorem omf:opH 1748715 1782761 0 6:=
 shortAgreeF (xs:=[⟨103561,1350,1782760,4006772496777368380,0⟩]) Kq
theorem opQ:oiP 560 4 6:=⟨122000,45094,419791,1350,1036639859019971746750,oiW,((((ol5.join ol6).join (omg.join omh)).join ((omi.join omj).join (omk.join (oml.join omm)))).join (((omn.join ol7).join (ol8.join (ol9.join oma))).join ((omb.join omc).join (omd.join (ome.join omf)))))⟩
end
section
private def opv:List Node:=hWO 1 0 9 18 64 1 5503764 0x83d3a5d8af572515b77c805d25e4099132784bbdce1817c1e76894f6904c65b0abdac93ce33b4253122ff5f23826bd802f6008ac4ef70f54df0d46e4ba7700e480152f8c5d9cb862d6263bcc97c72fc2f82c23929602e98b45b77b3c441c64ea826177afbe2bdff7b219953040bca5c7d5f4b8f3fa981d3c92e37f525800ba000d88c971a2113031a925c5ec34b8b44c97155e92e004600050b74b897da9711c612e214fa603d3d4b87084970ce3d30171225c290c4b847d49707bc13007a3a5c00004b80000970000130000025ca6004b9473496 (hWO 1 455 10 19 44 13324 9261338 0x7a080e47cf57723e730391f3567c8f9664e43cb19f23e4ee791f2229c8f8c23e43c59df23e1ff791f0905c8f7ea9e43be5df23de18391ee759c8f6c7de43b486723d8c1b91eb8f1c8f5341e43a6bbf23d137391e76c7c8f2eede4392b1f23c623b91e1491c8efa58e477349f21b51e791d7bc3c8b54ab72160b32f822acc4b45fe2982b72b5f0cd6c1c444cc49855792be2a3d15ec0000000a7c397c ([]))
private theorem oiX:oiO 560 5 6 122000 45688 860658 1516 1224388316197758580796:=by
 have hp:opk 560 5 6 122000 45688 860658 1516 0 5503488 opv=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opI:=hQb 560 5 6 122000 45688 45688 45688 6 6 860658 1516 1224388316197758580796
private theorem omo:opI 655355 863054 0 6:=
 shortAgreeF (xs:=[⟨101921,2394,863053,3189961450530422446,0⟩]) Kq
private theorem omp:opI 863054 1021771 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 4 0xba0dc47af933e725900f974ab88f59fa299654c18f0f321eb6959be590f03f158e8eab3ab40607a53b37cd7d8d0dfad4) Kq
private theorem omt:opI 1021771 1125370 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 5 0xbfe0f584840d806969112bf9befa25bfa516f1096890edb7be12b9aeb9a1cce96810af75bc815e1e4c41de4967104281bb501c2c50a030c5668fef7e) Kq
private theorem omu:opI 1125370 1215688 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 5 0xc507c75770203bdd43128cc7c4b78956c0c666516b92756ec3cb7fa956f620256b12372bc2d6a5e30e0313456a91f651c18c0d49f2a3ef956a119e1d) Kq
private theorem omv:opI 1215688 1325265 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 8 0xcb373241af8d6d25471438d0ca89300006a16cad47140a1ec9db376f070525414693db6cc91952f3b70a22894613a78ac858f8f298a95495459373a8c7ad1a8e48f0541d451344f6c70055a8c727bab144931644c5e2985be7c2d8b54412c871) Kq
private theorem omw:opI 1325265 1400973 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 6 0xcf86af77c802c9552295608ccec93d4fdf3d208922152caace3083e51141ebe549150328cd6c8be0e045d4614894cf46cc6f09adf57f605148148bd4cbd266da937bbe5547946252) Kq
private theorem omx:opI 1400973 1503246 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xd54da395547ed1312696f00dd4b2d7581c312ded2696c68bd4182d0b4965617526169d09d36a0259928fa90125966e57d2bd57bae94464f925163fa5d223665e02eee3b124961623d189ab2327aaf2412415eca1d0f16056f46c50052395c31fd06b0de4ee2f4ead23959ececff8b5ed5f38543923157fad) Kq
private theorem omy:opI 1503246 1580281 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xd9afdc30d632898104181cf8d9480801b5a2c25d0398006fd8e909efddd413f50397e67ed8955bd85118e4212917cf25d83cbf6ab81fb7092917b7ccd7db7a3490f6d1b528979ddbd76f1427d4b1c70528178152d6fa124814dc75a128176231d6714c1ba5ccf1c127973de0d5e9ecfd3b1be3f52717198f) Kq
private theorem omz:opI 1580281 1678250 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xdf38a0d46237f61508199ba9dea21d78096267fd07997352de06b1b9aa9af36d07194982dd651d3477828d4106991e2ddcd1b78fe83a92410618f66adc39e5d763ac37010618cd5edba07bcf5fd4e0790598a3dcdb1a17929413f4f505187f8bda951abf46ac898904985b3ada236814d16221ad04183c19) Kq
private theorem omA:opI 1678250 1754112 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xe38c4fdcec860ac8e69ac3ffe32bbee4dcb289d4e69aa9d7e2d82367fd6483fcf81a9250e284960c470cf93d0a9a7be5e226d105719f5bdd0a1a6313e1c68cef5048d6ad0a1a498fe1546921a3f8a251099a2b74e0dfd041f86f1b91099a0c60e056daef9a85f3a50919e824dfca36e52dc218f90899c296) Kq
private theorem omq:opI 1754112 1847383 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xe8ce3d47a5dde0fcea9c3056e84203587930e4d4ea9c0a80e7a8bd07e8d56f44ea1be175e714d42c33ad9998e99bb9bae68a31e0448b2e34e91b940ee5f5590e08b7f868e89b6bdfe56c6793a9436198e81b46aee4e63655a706bf18e79b224ce464104d0198504ce71aff0fe3f4a0cd568e35f0e71ae080) Kq
private theorem omr:opI 1847383 1932246 0 6:=
 shortAgreeF (xs:=hWN 121995 1516 62 0 0 10 0xed6c9872664fd7e0001d7bd5ece8442da6dd065cee1d4794ec8e5b2ebce2a0e8ed9d2fb0ec34817c92dcae24ed9d1838ebd179bd64aa18d8ed1cfddeeb62a5f341baa5b0ed1ce047eae56b1501b7a704ec9cbf0eea6ee342bb46febcec1c9fa2e9eca04a9c55de38eb9c7cf6e95eab2d2b7d4480eb1c56b4) Kq
private theorem oms:opI 1932246 1961037 0 6:=
 shortAgreeF (xs:=[⟨106781,1516,1961036,4299906431110604332,0⟩]) Kq
theorem opR:oiP 560 5 6:=⟨122000,45688,860658,1516,1224388316197758580796,oiX,(((omo.join (omp.join omt)).join (omu.join (omv.join omw))).join ((omx.join (omy.join omz)).join ((omA.join omq).join (omr.join oms))))⟩
end
section
private def opw:List Node:=hWO 1 0 8 17 64 1 2529944 0x20fd1259804e54c64bc828dca90df09a8919794041bc1f15923f60a5e6d9f78b5c16f3def264b062f2495776018a008ff7de464fef0d86a92a5ec728545de3374a54694c4cf9e1bc7860de0b31c8d749130dcc8bc3edeb7950a9318ccb78b951bb23aea5915092c847e9440f54b1ef5a50eed928019000396f4a1befa58d5f12c64d29430a34b16c7250ae992c51229426864b11f3a588351283c6c940063000dc525064c12c2c509413b24b0872a5808912800009600004a0000258000128a62896503449 (hWO 1 466 9 18 44 6613 4479761 0x1e602717cb3be2f9085c4f26178be339713c795e2f8d09c5f0cff89e214717c0bbe2782ebc5ef75789df2b717bc96e2f7133c4ee2af8bda2df13b40ee2f62e1c5eb20789d5bb717a5fae274891c5e785b89cdc6f179677e2f1d9bc4e2a0b8bc0bbf137b85e2ee145c4da1db8ad880b8d64495e0880e24470c52eafd5af0ce7937919b64c569f578aaed2ec0000002a95cbc ([]))
private theorem oiY:oiO 560 6 6 61000 22679 379596 697 75538500719558290212:=by
 have hp:opk 560 6 6 61000 22679 379596 697 0 2529668 opw=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opJ:=hQb 560 6 6 61000 22679 22679 22679 6 6 379596 697 75538500719558290212
private theorem omB:opJ 786426 1064496 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 4 0xb9f0b9a2b487c0cce103e2fb894b9062e8a4a8e20fdb9bb6b401935cb643ce20f59e6b2c4913c1a8f644ea0e41be) Kq
private theorem omC:opJ 1064496 1198641 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 6 0xc16d31a6d03376cd0124a30c0bf7fbf68cb8f0d0121b7ebfa0fe834f25e58cf91cdabbde95328ddb62f4cf115657bcdf74793c60f34cf110db5bbd83f4122c5830ce90c513) Kq
private theorem omM:opJ 1198641 1267045 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 6 0xc53177695568030bd935564c48785eb21653d0bd1326b2c3f1590b28589a0bd12fd30c36ec993f23c9dcbd12d8dfc2967025f26ac18bc929d35c201a7abb3db38cbc9273b3) Kq
private theorem omN:opJ 1267045 1367325 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 9 0xcacb4d6dc0c3b24bf14dd1cca7565775ba1564bf14c5c3c9a3b27ed7d2fc4be948cb1c91c179769ff470be946860c8842af48bbf9b8be943edec7ec37143585970be14155cc741ac996d77840be13e6aac6830720ec4e3b8be13b2c8c5da916670cea30bd938416) Kq
private theorem omO:opJ 1367325 1407507 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 5 0xcd0526db53e93acac957a12ccb104d76fec570ac9562b9cc239f6026b05e4ac953bcfcbbf14be32fc3b0ac951f45cb478310aa5d484bf14fed6) Kq
private theorem omP:opJ 1407507 1493173 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xd1c41cc154f2ad8ae16c8b4d13dce8e5e79bd8ae16a463d0bab60cd3a8904ae168012d0368d862846248ad965bc1cfb0bb2e8b07bc0ad963770cf2e64ba4caed04ad96131fceaa6ccb5902ab8ad15eecece389f3e6edb930ad15cfadcdc78f7fa5760e8ad15b08ccd6103824f624e4ac959403) Kq
private theorem omQ:opJ 1493173 1553607 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 9 0xd5286c1213201ecaf17b4c6d4be97e00c4e734af17983cd47c3158fce1eb4af178613d439d4be5af6b6caf1773ead3e3dd432212b04af175c91d38426524876774ae9742a0d31ab655347dbecae972617d2a79461576c7c8ae9706f6d23503613327e04ae96e7d5) Kq
private theorem omR:opJ 1553607 1589805 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 7 0xd7273f7cfd9e6c49d98422cd6da9a7579a71f49d982d6bd69a5c1ea5c69349d981b42d65a26eb39fe9849d980919d62179e380579489d17f988d5beb8430244f089d17de4ad579b4ca47b75f8af97cad4) Kq
private theorem omS:opJ 1589805 1663519 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xdb3aa13fdc520749f19621edac97d6bb353e609e9942fdda5883f93f347989e9923dcd9e7c34fa0f53509e9904bbd9755d4fa61a1489e98e59ad9063d9a4cab8789e18c679d89d4e0e921196c9e18a9f0d835246cd1b26649e188d67d7d974ebfffa5109e187376d77b92c080a1fbc9d985985) Kq
private theorem omT:opJ 1663519 1722625 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xde8cd7a7046e2bca01a4900de529f1c9e37390a01a396fde1af5425acbf2ca01a29deddd6b25f7806ea8a01a17b5dd8adb8929f80409f9a02f4dd34fc04f15275c9f99eb9bdcdf2c20ac7a4389f99d442dc7f720113068249f99ba51dc1580b53cb93789f199dc8dbae474bf8475a09f19813f) Kq
private theorem omD:opJ 1722625 1751519 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 9 0xe027b4b9e204a608f1ab9dedff4e85f8b3fd788f1aab99dfca13f8945a1cc8e9a9fecdfa6418da9e13d08e9a958bdf8026afef413bc8e9a8b2adf5f2cbdec4512ca09a8215df1d3fa72c41320a01a6febdef2298a4519bdca01a643edec2065c89fa4d8a01a5745) Kq
private theorem omE:opJ 1751519 1803985 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xe30a9f1fd145414901b86d0e2aea8255afddbc901b6cdfe25861b9136c0f88f9b5586e203adc9eb5cb208f9b3e2de1af8d2a3f037948f9b26d4e165aaff84d39688f9b1213e119c6f89dd008c8f1afd52e0d9aa11fb483dc8f1aeb29e09789216358c788f1ad900e05f9bb19f94b5c8f1ac96f) Kq
private theorem omF:opJ 1803985 1870661 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xe6c449e41a4a2c0911c8b44e66ea8138607c14911c742be6167d3aa0d8590911c5c90e5b6c742321ff48911c4231e55437790674d84909c2730e4ef4fd1ac5becc909c0b89e48fa7cfa4b5a38909bf1a1e430d8a4a672128909bd727e3cdfaa785b0854901bbc19e369628415c6490901ba073) Kq
private theorem omG:opJ 1870661 1910834 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xe905d5e1f6be144921d2831e8debb373d25efc921d1d93e8b7a3896779fa0921d12d5e888be44b099e5c921d0620e85742b6dd788b4921cf93ee820dd3d2e34a28921cea49e7e9f1cda1c61c8919cdb17e7a8eb471b3e154919cc9b2e760211180dff44919cb5fbe714c863b6f01f4919ca1df) Kq
private theorem omH:opJ 1910834 1939526 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xea9a97f876dfc34819d9845ea61118b718bca0819d88acea2f6868dad5428819d7a61ea0060c94775ad4819d6d79e9d6f40e4cd7394811d6206e9acd0cffeb0c04811d566be988445422f2b88811d4c59e968f39965a5a48811d4305e949a4c72abc424921d3a75e92a57ddad8c7ec921d31cf) Kq
private theorem omI:opJ 1939526 1992020 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xed7eb596a70ece0829e6553ed2a08c74659208829e4dd3ecd0b4d50c7c138829e355eec804afe23348c0821e1e8fec33887c4e62898821e09a0ebe48909237d0e0821df404eb9dc3cdfb713b4821de094eb5708266a30010821dcc98eb18b2f8439b9c8819dbb0eead6c29ae3008c8819da918) Kq
private theorem omJ:opJ 1992020 2051047 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xf0ca4a107b638b8841f4be6f0822e725e5e170839f37ccf0322bd9b7857e4839f2288efdf8b0a8b2e4ec839f0c09ef8a7eb78f03b80839ef43def351d1d28d2a6c831edcf5eee2a376ec6555c831ec669ee8ae5b8df60fec831eaec1ee311ad27de48b0831e95efeddb95ddc689e58829e7e2a) Kq
private theorem omK:opJ 2051047 2088263 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 10 0xf2e3c6b5955c2dc849fdd46f2be44962fea468849fd355f298c5097496cf8849fc8e6f26b3fe6ed29904849fbcfff23b116de4bb2e0849faf6ff2058d755e145b8841fa116f1cd62283c6a694841f91e9f192905c44a8098841f81dbf1526cf44540530841f70dff1125127324a088841f5ee8) Kq
private theorem omL:opJ 2088263 2139313 0 6:=
 shortAgreeF (xs:=hWN 60994 697 58 0 0 6 0xf50cd788aeb3d140020a4b0f3fd687b94d24d000204045f36c7f9a8ad6bc400200a40f34445af6e81e38811ff6f3f326c7c05eb1870849fef07f3069d44bbc49f8849fe6c0) Kq
theorem opS:oiP 560 6 6:=⟨61000,22679,379596,697,75538500719558290212,oiY,((((omB.join omC).join (omM.join omN)).join ((omO.join omP).join (omQ.join (omR.join omS)))).join (((omT.join omD).join (omE.join (omF.join omG))).join ((omH.join omI).join (omJ.join (omK.join omL)))))⟩
end
end
section
section
private def opx:List Node:=hWO 1 0 9 18 64 1 4231061 0x16ba55f2d048bda3d38976b86dc9636edf232b99791bbe4cae042f75959df088de25c443330a839af6c7c1b8d0a3a4c520417ca104ef600d700278f0bdcdd237c3d3352eb6623925389be3a0bd2f1ca10971a09df2226ebe0d58a4b6928a60fccb5ed262e7217d609773492f8d9495eca76c4c143ba972752d2e4ccc26093c44b91db29722ac530424e25c7f554b8f3e2971d4bd303763a5c690c4b8c7b298174ed2e2b98a5c51904c0959097111d92e1f0825c37ed4c061fe9707e152e000026000004b80000970000130000025ca69f4b947a896 (hWO 76 38296 10 19 42 13707 8755567 0x1c7b2f46e3b5fa371c84d1b8da2e8dc67c746e2cc1a2f1705d1b8ab3e8dc4eb346e23a5a370fd4d1b85c6e8bc2d8746e11c7a370631d1b81a2e8dbf7e345df94ba36f8ded1b7a6068dbc0e746dd681a36e3acd176fda68db63eb46da2f5a36c91cd1b5ed568bad49f46d5265a369b9dd1b460fe8cbd3057d4b4d09880000000e0a69ca94cad31248884b89367135257ea629125130 ([]))
private theorem oiZ:oiO 560 7 6 122000 45691 742890 1480 1215801716401999039926:=by
 have hp:opk 560 7 6 122000 45691 742890 1480 0 4230784 opx=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWF:=hQb 560 7 6 122000 45691 45691 45691 6 6 742890 1480 1215801716401999039926
private theorem omU:hWF 917497 1184586 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 6 0xc34d07223e6778f97b921349c23c20fafbcfa1057b11caa7c0b76b7be7c957557a1162e4bee7b6545680b82d7910e660bd1ae75be007cf2d789069dcbba7a9c898e722b196900219) Kq
private theorem omV:hWF 1184586 1313419 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 8 0xca947ef6846d616157940a8ac9856e65420219ed5713c1e8c877f6b4fa9e47b556137946c76b5ab92dc4041d559330a4c685828dbdd9e2495512f262c5c75c30f2510a995492be80c52f118eb939eed5549294fec4694472b461a2457c125e84) Kq
private theorem om0:hWF 1313419 1417682 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xd07fc2765b0c36f93495a1d1cfe7824928284d3d3415784fcf62ebaa8615ff49339553fecef0b577596613bd339534ddce9474b8f241d93958151aecce3beb4eb8ad928d59950393cdc66337c05b0ffd5994e472cd2912e09e6bcc995914baf0cc6691a9eeeb693d5894870ecb7cabf011317399581448cc) Kq
private theorem om1:hWF 1417682 1546517 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xd7d33b40e43d6ca139179914d74a0c87f3201375389774c3d6ae5c0cb292512138974b41d5feff5e55f196e138171c8fd53c0e41c88848053796e8add466e041227f314d3716af9bd3924c5804d7b2bd36967689d2bf5a2baf3a783936163d77d1eb95a01a1cfc0135960465d12bc11442bd36713515d083) Kq
private theorem om2:hWF 1546517 1640155 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xdd19c102bc0881d1179906dadc58c4c5181a7be51718d2f8dbac3b256ef9b1751698a446dafff20f4cd4292916187594da67fdb55b2d1ca115984c12d9e1c852d393a8c1151827c1d9701c078f7677c5149808a0d907ddf96aad59fd1497ec17d8ab5087a4e1a0113997d226d8489724b1b251153997b835) Kq
private theorem om3:hWF 1640155 1741098 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xe2df7291e75304d5189a9129e286a637dab3fcad1b1a79d0e21aa21971fe68191b1a5d47e1a5b8fe46612ff51a9a3e26e11c6612ebab3f291a1a19d5e094829bd41214411999f584dff84c379c9479f91999cc02df491e5586d1ded919199d50de9b7820292786e518996e9eddd9c9b4a3df185118193abc) Kq
private theorem om4:hWF 1741098 1840714 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xe87778898fc2dda8fb9c1649e7ca626a2b678bc0fb1be797e71c42b82f627148fa9bb8e5e66fabae970fda7cfa1b8a33e5d6bdd9b42526d4f99b60b1e53dff46dec4d014f91b372fe4a425480eeae2acf89b0dade41f4e99520526c4f81ae95ce3ad9a05efef2aa4f81aca3be33ae2dce561b9c8f79aab1a) Kq
private theorem om5:hWF 1840714 1922398 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xed2232b235581344dc1d555decc5804b4efc88f0fe9d3b6cec8f3cc491b436d0fe9d2d28ec58fef114f27fc4fe1d1ee3ebe3542ce60031d4fe1cffc2eb6dc454c4dd26a8fd9ce0a1eae5d7f8e68c8f14fd1cbc50ea5e0fcb151a7dc4fc9c97ffe9c15d1b28821ad0fc9c6e7de9262b62bcfc2fdcfc1c44fb) Kq
private theorem om6:hWF 1922398 1929703 0 6:=
 shortAgreeF (xs:=[⟨110993,1920,1929702,4279208463750738794,0⟩]) Kq
private theorem om7:hWF 1929703 2028716 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xf3218cac23e6e2fce09ef4abf2879366bfb7b080e01ecb72f1e8619f38046508df9ea0b8f143fc42248ec648df1e7470f0ad3d4654224b10de9e4bcef013f9428c5b1a00de1e224cef7ae1d198dc2bccdd9df8caeef54fa2ea2f74c4dd9dd479ee6f1d523406bbdcdd1db028edfcf4377531ba3cdc9d9107) Kq
private theorem om8:hWF 2028716 2088341 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xf68bf35f67c5e3c0e39fdd94f656ecabafbec5a8e31fcf51f5e77fa2946e1768e29fb1dff5a6508890d28ed0e29fa0b5f566849668f89e3ce29f8f8bf5230b569c9a8a04e29f7dc1f4e03b96db6de1cce21f6bf6f456036facc830cce19f4715f3c684ec09a60434e11f20dcf3740e9fbdc26aa8e11f0ac4) Kq
private theorem om9:hWF 2088341 2112561 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 7 0xf7e8837ccb963040c2a03c30f7b1fe8924b131d4c2a02d8bf77d0fe0c5bc6724c2201ee5f74bd3a56f8aea30c2201175f71d88f45ba62bc4e3a00404f6f09e828ce6e3d8e39ff7eef6c25b7090389cbce39febd7) Kq
private theorem omW:hWF 2112561 2174340 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 10 0xfb62bbb7144e51f4c5a12d83fb1641e8136787f8c5211903fa8672c310fe8b90c4a0f224fa3962771cfbf46cc4a0dd69f9ed1e206a10753cc420c8aef9a59f2eefaf82e8c420b57ef95efbf2ff0639ecc3a0a24ef8e02634cca28b80c3207fcbf89e04ece1d97370c3206db1f85b12726b799554c3205b96) Kq
private theorem omX:hWF 2174340 2212382 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 62 0 0 7 0xfd8bb5ab679155a0c721c21dfd3b5844801b38c0c721acb4fcec02bce7d75168c6a1974bfc9bce7cfb364834c6a181d3fc4b195141780640c6216c5bfbfc70bf1a2792bcc621572ffbae84d12db17578c5a14202) Kq
private theorem omY:hWF 2212382 2261719 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 63 0 0 10 0x200bff6dee712f131934505ad002824e3113f9f40c92274177ff3fa5c0a8b02786491319ebfea4c249b34cebe322894989fed4e65024c25911914483a6ff2bbc7ab236100cc82231447f730aee0c44464064110f56bfa81de4dbecb87d320883059fc3890776ee4e1718f43d1d6fdd42ac07fa4a49cc7a1d584) Kq
private theorem omZ:hWF 2261719 2317589 0 6:=
 shortAgreeF (xs:=hWN 121993 1480 63 0 0 7 0x40c0f6daac7aaf630008d745204e425a575b4e6f80046581901707d391d40134c0022d56c809b937602c2e69000116102c04134cf1c9825413228aba76019ca57d8f65fd29914540330097d749953004b0c9a29195) Kq
theorem opT:oiP 560 7 6:=⟨122000,45691,742890,1480,1215801716401999039926,oiZ,(((omU.join (omV.join om0)).join (om1.join (om2.join om3))).join ((om4.join ((om5.join om6).join om7)).join ((om8.join om9).join ((omW.join omX).join (omY.join omZ)))))⟩
end
section
private def opy:List Node:=hWO 1 0 9 18 64 1 4700474 0x1627ddfd16f24bb4face7ae0b6ff12df4c48b6326d53397fa8652fe422812e14ad99d1f9d7f61089ca80eba667b72bfcdd217e0067001320bdfe5723bf9d5d09857969cd1d30dfdbc97990dbb04c8656eff03895fc647525b1e1f3377a7efe8a0b394b43d4cb61297f65d5efe4df6a6497854c9242898239c932446ea6084f94c90028991e931303b03264701f4c0d732991965130005300060294c0b68899154693027fca644a314c887d6980f9d5321c10a6032784c858be99084f530000026400004c000009900001320000260a8864c9499097 (hWO 1 478 10 19 43 13824 9046397 0x3df0f733ef31f99f76b7ccfb7b3e63dc1ef33eda1799f6963ccfb099e63d852f33eb99f99f53bbcc7a969e67d34ff33e8e7399f3c7dcc79cd7e67cc82f33e4b0b98f20adccf8b63e67c2fbf33df7b798ef2edccf7239e67b412f31d853799eaebdccf4c41e679ee2f31cc6eb99e43a1ccf0fb7e65bfae398b9ce98011da2252508d4d16e782fe6c8bce4248a84d2d38a5fd6643afc0000000 ([]))
private theorem oi0:oiO 560 8 6 122000 46086 745420 1276 1312715544513337135061:=by
 have hp:opk 560 8 6 122000 46086 745420 1276 0 4700197 opy=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opA:=hQb 560 8 6 122000 46086 46086 46086 6 6 745420 1276 1312715544513337135061
private theorem ona:opA 1048568 1258165 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 6 0xcac005197aac3899c29332b4c986ba5b2ff414e1c212dfb1c89de73fbdad4589c192a16fc8156f902b56e3f9c1127d1ec7cb24d3c5b193e1e992685dc656ac9b881c97c5e912080c) Kq
private theorem onb:opA 1258165 1429499 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xd4b1ca88a1b04319a195cffad3c765ebd8799891a11591b8d303d5b2e5518c19a0955dd6d268215fee588cb9a0153454d1f5594f853cecd9c6951533d1551b0b817d8dc9c694ebb1d078da55f0262bb9c614b29fcf6106afd33b6b95c59469fdcdfb94d70ebc52f9c4940c9acc4981e45bdb5a55c3939a77) Kq
private theorem onc:opA 1429499 1547041 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xdb8ac94f05554fd5a6179b20db30845255ad1491a59783c7dab866b7e63a6da9a59764a6da3fcb3c287b95a1a5174585d9b56a0ac4be7f89a5172134d929b13d23bd1079a416fce3d813026c99474441a396b441d77536b405057ca9a3968ac0d6d7541b017d92fda296613ed5c35da8eae8dfd9a216189c) Kq
private theorem ond:opA 1547041 1586224 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 7 0xddcc492eb92d88d98198342fdd744db0888767c581981cd6dd1da92829389e498118057ddccffde407a7777d8117f0bcdc84eb1eb0c35db5a617dbfbdc34cf0dd14b8ef9a617c73adbe4c11e9cbaf8fda617b279) Kq
private theorem onf:opA 1586224 1685836 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xe39052cef2393e818599b94be2a26bc6831ac00584997b09e217d16f2270080d849956b8e18ce235bd1d04ed84193267e10357cc3aa9e1c984190e16e07946c25462aa0d8318e9c5df8e4869d2b5127d8298ab83df1867dd9bb9e6dd82988c62dea2c78f83e67cad82186d41de377bdfad06f005821850b8) Kq
private theorem ong:opA 1685836 1740292 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 8 0xe6c3f72ed19aef3d879a8e03e6741b2be4614485879a7942e622fd6d4b264125871a6481e5bfa11c1b3355ad871a4a90e55b0ade4cedddbd869a309fe4ed7f452384c9e9869a1416e47fdd2d4f55e6fd8619f78de4087b78a4c4cfb58619d86c) Kq
private theorem onh:opA 1740292 1809358 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xeab9b99c05e3e905661b9bcdea42f8349e40dacd661b7cace9ce0b213a752345651b5d8be9586c0636e4fb9d651b3e6ae8e1feab34c94bf5649b1f49e877813ebc1e64bd649b02c0e80bcaa3813d500d641ae637e7b5298c262199fd641acedee75d480f3c9621c5639ab785e70ff1e1ba09300d639aa2c4) Kq
private theorem oni:opA 1809358 1887720 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xef4b0314cb43b901691ccde7eedcf42b37b44281691cb15eee6efcc26a012051689c94d5edf819098571b72d689c75b4ed8098a143d4c44d681c5693ed092b91cb3b068d681c3772ec92a3b22c38ae65671c1851ec1c00cad3ea030d671bf930eba51e4252cf8c55669bda0feb2f44e6c525153d669bbaee) Kq
private theorem onj:opA 1887720 1948818 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xf2d46588105466d1489dbc91f273193ce237b455489da2a0f211dedd82bc99a9481d88aff1ba27ccdba9d99d481d7156f167e3e689cb0d016a9d59fdf11705d5cbf5ef3d6a9d453cf0c78cfddf761aad6a1d307bf06d5c31c24502956a1d1922f0133b037d1a48e9699d01c9efae695f342e0d3d699ce7d8) Kq
private theorem onk:opA 1948818 2027180 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xf75d436e4a39f5754c1eeeabf6e6935957b430514c1ecf8af66f9516788b9f114b1eb069f5f867ce3185590d4b1e9148f5824f09a066c4614a9e7227f50c00715aeea5694a9e5306f496cfc95c91b8b1499e33e5f4215bca65b0b95d499e14c4f3abb8379dad06b9491df5a3f33f3c0efa58188d491dd91a) Kq
private theorem onl:opA 2027180 2098902 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xfb934d0fc98c93214f2006d5fb37e1be43e639614f1fef7cfadde7a07ee5a2e14e9fd823fa7a4ddad82786594e9fbe32fa15642658c424c14e1fa441f9a892ebd0b670014e1f87b8f939d7c487361a514d9f6b2ff8c2c53d66189bdd4d9f4c0ef84b59c2c36f83e14c9f2cedf7d3c9ef26b1dc114c9f0dcc) Kq
private theorem onm:opA 2098902 2170624 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 62 0 0 10 0xffaf59a7ba98c2c930211effff3806e5895e51713020ffdefec2f011e449761d2fa0e0bdfe4defc06b6286712fa0c19cfdd7a3f2b6f260c12f20a27bfd6c8f96bef22cb92f2085f2fd0049184afc14192e206969fc9ef79d5c6077392e204f78fc3dd427000e29052da03587fbe675c241f890612da01e2e) Kq
private theorem onn:opA 2170624 2247488 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 63 0 0 10 0x20853e35491a5288a6744967f03be1f149158503d33a22f1781a930186918306099910977c0b7f95ddc1a30984cc87d49a04d9ede86b52803a6543aebb01f5baa2450f087932a1b7db80be4d17e39aa8c098d0cc2cc0419530018a08644c685e61a0121bec30024c0626242b567001fb26a880598c931213cd9) Kq
private theorem ono:opA 2247488 2313208 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 63 0 0 10 0x20fef9487397835722c4697ef0790fd519aab0c85162330de8395f1b49612aeea8a918ae241b2ae14b13b45904548bf04a0cd67bf5f4738f4a2945c4bf061184b597244cb114a2ca9682dd58b456f1e0c49a915966c1562c55f78f5f784d48a669209efbe095797dbfa694500f70492224d2c4a776934a265dd) Kq
private theorem onp:opA 2313208 2391194 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 63 0 0 10 0x218f6bdf7ecc0892a3348f9330c0c74e82f5b3d2119a45f2a85cdeb8801423b0a8c5220ddc2cb14dcf54c5f36462909346157c252062ca92c230480fcd0a43e8944e3d39c91823e76f84e403d3315c91f68b91e37bc254cf925a3474e745c8ea10a11bebd098e5fb18a2d47131b086b85a10e192b6516a36ac2) Kq
private theorem onq:opA 2391194 2463918 0 6:=
 shortAgreeF (xs:=hWN 121992 1276 63 0 0 10 0x220f77e5c06f4b860044b315b102e4ac8fc579c8402257b9887f06fe3137a777c8e12af4143df08ef9f94a1b54709511ce1e2eef5309a89f2a374a54c70ead48f5998208191ba50ee587220e8276cdffc28d5279b3c3738aae15b4bf5746a9353e61ab385ce348ee4da34496d170ceb76311acf8a151a249992) Kq
private theorem onr:opA 2463918 2495865 0 6:=
 shortAgreeF (xs:=[⟨107907,1276,2495864,4932203663004607909,0⟩]) Kq
theorem opU:oiP 560 8 6:=⟨122000,46086,745420,1276,1312715544513337135061,oi0,(((ona.join onb).join ((onc.join ond).join ((onf.join ong).join (onh.join oni)))).join (((onj.join onk).join (onl.join onm)).join ((onn.join ono).join ((onp.join onq).join onr))))⟩
end
section
private def opz:List Node:=hWO 1 0 10 19 64 1 12472163 0x6b37bebb51eef5ca8c05787e0911ae81aaeba9333de25221cbccb5ffd7645c8eb89ebd9773c6d6f2c2e3dd7399f78d131c0af37887baeb89edd75a5ddebac25b75c8ac157866cad1ad3badeba09355e240478bc9d193d74bb4feb87687978e77b6f18af5dd7281568d4cffdaf0f9f2fae75625d7166a55e4ada0af0542797828b8abc13aba5e097bcaf00032c00247fcbc118585e08640af0401e1781e9c2bc8e7d05e06d9e2f0339f57818324bc0b4f65e4539faf02678578118c4bc07ec25e038a6af218c89780aa62bc007aa5e000002f0000017900000bc000005e0ce032f065d7977 (hWO 188 91137 12 21 42 33949 22710430 0x11969181c8c84dc0dc6324606e314d5039183b381b8bf6a40dc5e68e06e2ec7303916e2781b8b3e640dc58c660722b34b037151c181b8a4a040dc508b207226c3b03712b5581b890db40e444b6a06e209dd0370f5b281b8738740e434a7206e17cb50370a7f481b8489240e41cdde06e0a93f0370340d81c8059c40dbf7daa06df5b9d0367112c3b02cf0f97a00000000085a5846e585812f315d298bc856b442f8ad81e5e655c5c2f2 ([]))
private theorem oi1:oiO 560 9 6 298000 113164 1911096 4409 49790982885403936184534:=by
 have hp:opk 560 9 6 298000 113164 1911096 4409 0 12471887 opz=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opC:=hQb 560 9 6 298000 113164 113164 113164 6 6 1911096 4409 49790982885403936184534
private theorem ons:opC 1179639 1546440 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xc981ed3d5981ba50554e98c9798c7c64dea9d1540b1f2cecfd8a974b28c3b5e71f54cac3ca658058816e3a9d217e31a682c72e887b1186166d61d7a5df2329628de8ad1d98395f719da81dba3a1ff0ddccbb1181958df5d867d8ecce280c104fa55e01539d8ce77d5acc713ce3e16019dd94d9b6d115cf29d77d53b686c85db141973dc03c6ac3ef4b138ed85207131919) Kq
private theorem onM:opC 1546440 1667583 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xc879fd054568eb8427a7d3c1971fec879fb72d2032cc6691013c1942fdc65bf9de660b3a094d2c1381913fbc65bf84ca77ad63d2bce53818e4fac715f6b9cfdc8740122453618b5f8caedf3f0b0456ab2774cd34186267caedf2b57bc1d5b38c8c934183d43c915f17c4b2ca7f00bb1d3218181fcb17ef8d6bdf9dc9257cd8e17dcb2cb17ee64e6e63f9f3e0a98e17babd) Kq
private theorem onN:opC 1667583 1744952 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 8 0xbecb03a5688e564a336b8a04d501bdf658197b1618b55a32c85026a14eaf3040ae8a9c906517d5728134d4797982043b2324e94c81afd409a4640bc2f0180c68ba6bb4408a9f8d1121de1780677decc154bdaba4fc67e48aff6c006bf93ac310ba2d27a33a0037fb5fea17f15c532607e93d19a100) Kq
private theorem oob:opC 1744952 1839471 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2dd34271a21c1432a1bc89e33822dd6e9a121b4bbcffdc80864f19be633b213085561d5462cbf72c77cddd7c590983d8b2f0aaad7f5c83be6e522efc8c1c2248e7861258bc9db36dc3b7e460ccaeeebc5caf52eced9b47b0bf1b05c181818b11378f475cd90a15f8d8298850811dd4516f3ae6bfc6afc14128140f98df6624b9d335b9e37e0a083f57bbd896de77ce99abe94) Kq
private theorem ooc:opC 1839471 1926924 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 9 0x165721f24dd6b5db57a378f91d670bb2b90f13f218139630a587c8ea50b58bd874afbd23787c50063e474b482c5ec3816a3ab3a3cfbe11f23a180f61861aea908aabb0695ecf71ceaeeb0c30ce5b261e29db87fc7b8e64ead909862ae122a7d587d693d672a2f2c84c2eca87f05222c0911eb3905d35cde161f5ca75eb72b48cf31c5d15) Kq
private theorem oov:opC 1926924 2017071 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2b24c55a570ee6256679a15a3d8e5d59262970a615b82ebfc7cad1e9df3a95714086039917e04e32558f3a5c54ab89b5c7b721b2ed7ac2ac79404ace7c4b2e9013a70821c51523c56d7673e245f5985c07ad7220a91e06c5b38311936817b62b1e1ea538ef10f59c18884a5b508652693b29c77062acd8c41fd67949463ec6994b3b41ed66c6200a05586fa4c092ca59d8401) Kq
private theorem oow:opC 2017071 2102787 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2a12c6c596af0fa961b7f96d402c055096353ca3de126f08e48b69ffa64a72d1a25d16f1d4ae8e165a4fef62d3968ccdeb2073f6945c92d27efcd29784644d6d05745f278c1663f3f474bc230ee5dd6f12bf4480b31f7b90a6b717d96911aabcc4bbe588fabbe535b8b9f22787e0a481ee2c47ccda696fc5a877ef89b00e3e395e3e1eab4b7e2c0d1bcc3925b9488af1eeb42) Kq
private theorem ooP:opC 2102787 2194753 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2a92c842a6c69377af25c0dc42fa81549640c55f56a066623586e2155eea1111fbba7dcd2df202c234d0974dd0888f89847c92ea57a431a6841d26a0ac79a5bc03cf6823df8d341bfed50563ba98a5980eb397d069a0bd02a1571d4188be13324818e32d04d0750ab8e56a18510305072b19681dc6a8f6c7063112a76091c7d0c740a84d47b6372974ae6e93824f863a03514) Kq
private theorem ooQ:opC 2194753 2280946 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x27a9c9b07a223eb4de9e88ec459be33d4e4c7d20efa20ab37d87622afd69e0325badf0d95f74730c3a1148ddcf01929bc0e55127cbb031d089ce82736492d41fc2c9942c148e544ab0b39b2484060c39fdb840b472a2331d9c19238a4d08ed461eb603851085ace0c917ae9da6d769a7e81c287b936789c8982a4bba75cb30e8dd4397cb3c4e436e630324054158c6ea1a493) Kq
private theorem opb:opC 2280946 2370054 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x281fcb2183de1c3352df786048540b40fe57c5d09827f66ad4c302403ec9dcd2b3f4adb69ddb4e1c1651eee94ee6954e454f46055e2b90b28edee680aca7e56920828d8b8185547233f405652d204456d53f3d482aa36fc1973728db680c5a6e28e2e1411a6f1cb9b9425cd88f2ddded2a0a08cb0167d049ee6ac4f2cee3ea484d46144f3e824e74b26c706221d9426a2ec0c) Kq
private theorem opc:opC 2370054 2458138 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2598cc96f478dda22d0400724b04332cc663b8ccf5553eb5328392564ee954b315d4f21646cd12be1b92a3e1caa5986644e70805e5aa00dc9499b6527cc0edf1ce428ccacd86a4a0a2f293e5f560ed41b9f6a6ec3524e3c1935b2f1a44ceab0cbf70c19926135c9ad973acb9de2e2dc6220cc92714a8574b734d27ac5e97c7a06448ec7142ba5a54d435148fc2e843224501f) Kq
private theorem ope:opC 2458138 2540272 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x263dcdecc8e26f2fc583b0004d85df31ee6e4c749dd0eb4c0700026a21f98633699964ee4d7625b8001340a7cc319b067178e639092f60009981fe5f34d601d28ff2b57ddc8004c7f5f2f9a69e94869c335ffd2400261edf973334686c3723ec6294c0012ff07cb9999ee12867b87659900009774fe5c0ccd40189bf6bbe60e8004b78df2e0665a83b08fe338bac800259f44) Kq
private theorem opf:opC 2540272 2624272 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x26ed4f4dc6f7fd519bab880050161f376a7953aecef26e0b4880027ea3f9b2b3c1c29e2eacce2c2c0013e4b7cd959dc735bed0cabc4140009ea27e6a8cec03c6010aad5b658004f0f9f354674e82c899a65e4dcc002766ff9a1539e6d25fdeaf23aac0013a317cd0a9cacbf12ce6092dd00009c957e6614e331bd8dbf4d6f7c8004e091f330a707ea13ca0739b2cc0026e3bf) Kq
private theorem opg:opC 2624272 2674141 0 0:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 7 0x48e1a0464f39455e25ab8000a337724175004c8667963d4d8680051640120ba7f41ed596be752bd4002897f48f933f2f0fc4d31480ef400143ef3c7c99f58a3dd304cd7ed2000a184c67264f8c025e417cc71820005088f739327b663a47df9881ee4002827c5) Kq
private theorem oph:opC 1179639 1531278 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xc955eb40f13dc3ae36f158a975d8dc92fe81ed7fde25571b05889700e8d5c7e485f2f514d3b7f5d86169706d659e0784a47c3084028d83961e03de01dcde523b5af01c6958195b272dfebda039be05fe2572417f955c64dc53d7fc120884203df79de951dced9c1d4954cc4a59eaed0ddc94b9abe57bcf21d456542a10e3dd9941973e5e5c6ad0b806dbb5747e05931919) Kq
private theorem opi:opC 1531278 1661760 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xc3fffc4b0fcc894f2fe5139195b3fc3fffab92543ad86088dd39192c7fc55df928e58dde21df85d3918fdbfc535f6619e81c87d3df553518aaa2c535f4fff0bbbe70325c135188114cbabf39ace7ba1f86176d33185785cd69f1664dcb29ab8f8f131981507cc7defae5c14a8ecb36998d97dfd5cc7deea55296bd17bb07d8d97c16fcb81ed9c978aee8ccc2518c17a309) Kq
private theorem opj:opC 1661760 1721974 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 5 0x175fe0443b5b9214967a393f1a4675baff018607e44e674e9e49f8d11555d7f80752cc4dac6c26664f667fb7eebfc00e7a08dd74275a1a7b33abef75bdff110e0e0610adc3d3b99ad0f) Kq
private theorem ont:opC 1721974 1801002 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2ee5c1d118a763537823f1da36f653772e0d4cb8323b48e74aced1b5601bcad0607c28a983698756758d986cde5682bdd196187dfa15b3ac6c3f4af3ac13bd8e97150862159d335dd9579d608e601f26454f33fce99ad16ebd8103f6917d2985a1dfe740d5a095ec081c9dd374fda02b893a06a7256f0040cca7c38a47f16cba82350a317802055536a077cac6db9411a65c7) Kq
private theorem onu:opC 1801002 1897643 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2b674368cd8445256ebfa1ee39e9555b3a1a317d2b6b377a410f71cd4aaac8d0c8d7d0d7c5f865ac7a8e5a54d64685f7ba71b089d6eeb3d472405ab02c2d45534774f1530f1e638d707581615662395d2140e198f31c46f0acad0a157dafa26e91254790e112ed65684b12b7f916da150e3c86fe242d2b422b1ab514496ab451de379d87695a0ff25b6c8983bcdf8ef1ba4f6) Kq
private theorem onv:opC 1897643 1972376 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2b85c4a00653aacb25a4214f3c312f5c2e23d64865d0b96f274a79df5b5af231156b0ce0e2a94a18530ee969579188696525ab2a4a53129876cf42bd1c413fb95f62a4c88f1483b299b5e8e1fb5c08b282a24caca41d793daf470f6d0c50d7e92ced67cceaed657a38780e3e47a74ecece3e67514b2ba043a5b3823e53878981f13a59575d021c3a6de0ab8e03c6cf89d10ab) Kq
private theorem onw:opC 1972376 2065585 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x29b6c627e511367bbf1059643f09614db630165b8e8fd1faf24b21f625aa201177720ba41d98ce7c580fa001d1008b718e9f2bfbe877e2c07c76b6bbf4592f700c602c881695f3df6ad5dfa2b4792cb206f24890af9ed418a68714fbf4a3b00b07d9855cf566cd3438a29bd256515a01232ae7a166ebc0c4ea62193308313b09573cbcb95e062629d5aa42e142294ab9e3b7a) Kq
private theorem onx:opC 2065585 2141987 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x28cd47672341c79da6f708cc415e45466a3a1ec6f974b29a7c866208ddda3471c826980f88da39ec3210364c51a38e0263c07fb59d79b190813c168d5c6e1eb75b38b5629a0c54062e546ae36312dcda663eb3c462a01728a8831aaad405a1893c08c5acffe6f54418d141bce94f0a7e8a2d67f7b4e881c669884b101ba78381673f818f440e32486b1d69d0f63c8b39fa2bc) Kq
private theorem ony:opC 2141987 2237802 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x258848f9d9e4ee9675f070e1444ad32c42468b26cb9f790da1470a1fffc959722a3811e5634ef7b83750ed474acb9101276b898ab688a1ba86d4868fdc85788bc9937befc38dc431f6747ee417ba3e57741933a46e216a46a439201c4d5e48a1986183610a26c521c8fbe786b9202436571b0847dae7b1c7b74753a5c6dd2e20d041f3fb3d8e3c7b14f748a9bbaf06820d490) Kq
private theorem onz:opC 2237802 2316919 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2639ca448e5d1862aa88085146b4ed31ce5112b7031831dd5a428a33a3a8a292803d3b76c820257013118cff451493bd5c93334c9c51f0988be70a61bc9bdf201b631d16368ec45b30d30de4cf5d74dab204675c7622bcdf98e525fd6c88a691086643a51501bcc7292c0835cc1b9112241d28a0e425ca4940fbf8f31d52b598e544cdd12e5248ebd882d94092c9872a24629) Kq
private theorem onA:opC 2316919 2409754 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x233ecbca488be1a84cca7866498a3319f65d195622059a0f88c3324a0d699872dec9085bb395cea818523e494cc396a836c1d7a9a89890c291613e673cb2d10b1faebd051c860486817339e58333f88add5b718430240fc899e72b7d1e824e4f88ddc1711f5c24cf3957160aac926861a70b88f1d06639ca91cc00ce41dd6cc8554745fb31ce535968d8e9721ba082aa37eba) Kq
private theorem onB:opC 2409754 2488443 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x23efcd14e49e007cc74608004bf0f51f7e679d68f89e51004840025d93f8f593349589eab562be6a0012dd01c7ac9961ffb12914743d7000966b223ce4c9088bc95903a6790714af7191e726392daaefb703692438a55fc99157314fa70b46112c1e81b92a202c8ab9863066364cc52efc0dc94912a3bd4c0ee437ade9cdc8186a4a091f1dea5f65a45834d31b2543524e4d4) Kq
private theorem onC:opC 2488443 2568398 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x24684e639e20ff55c1a298004e619b234272114e790091d208c0027119291433882565e5a5102a1e0013792b48a19bfe03de7a500fa630009b4c6e438cddd79ebc7ced75708004d67bf21c66ddf93ab8a439f910002694a49085366a87117cc7a2c5200133ab448429af24d072881035830009958b6408cd57b6e349e7a046d0004c6de3204669b23f56d27952240002617b6) Kq
private theorem onD:opC 2568398 2646354 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x21ddcfad492b4abd88e9400050c2a30eee7c7b84b4a78aab4d0002845fd93053dc4d055a019adfb400141554c9829e9ec85c8cea8fb6f000a02dba4aacf2d9fdee8a5b1e638004fd8652556785edf7eea9ae1bc40027ccf792553ba88d2ad9de471c40013d6ddc92a9d912de92ae50ebb50009e3a0247e4ea6ea9a9ef8e52ad8004ede8923f27429f5be16e9577f400275009) Kq
private theorem onE:opC 2646354 2674141 1 1:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 4 0x8a85408fcc66bbe37bf4c001466ee4433a0091b816a8b9087a000a2c4261f6cfe912cb6d763b5c0800512ff30fb67e59495b6b99808e400287ca5) Kq
private theorem onF:opC 1179639 1511614 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x197cbd15967f90b518796b102e217adc71e527a26a423222ff98816a93b6c7df0d7fd35a28fbade6c1cb20dcb894f78d99622961c7b966065768ddca9fb64ef81d20fe2df12ff2afc6ae7ebd8f0e66496dee81f181953b4a7268ebbdc82beac3f4fa8eeca8756b7af751d829bc4444cd3176e52d5d1dedf9cc575c1337710b93b12806070637c5c2e6f7e861148be0592ff76) Kq
private theorem onG:opC 1511614 1633544 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xca89f89bbf78fe245fe513698ed07cbadf5eac23073a1a097d34989c70ccb9f3896af73b9546941329854cdccb9f27b3586c13635425329834f6ce4df16dc67f91c47f81d3218151fce49efc847579dd942da58d17e22dce49eeea75b661672ae7d8d17c8b4ce3bee0c21b35e93a66258c17af3bcc41ebbdd3d445a29142d8a176b4ecc41ea3573a4111b554c58a173e06) Kq
private theorem onH:opC 1633544 1697369 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 5 0x1716a01071478cb1736a353c19e658b8b4ffd8350afd60d44409e0cdf575c777f964988540ca9d614e8665c132163f74c8790e960f736271328f6190b1fa219a25101495ba938991a5c) Kq
private theorem onI:opC 1697369 1770222 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2e5b41522184dae4547f59d33605db72da099cef1c7466d61d0e99ae61bb6450455be014cb8606c673cd64a45b2281f45fdc9e0c723a139e6abea6e9c40dfffdda8b4a8d3e281352c1574e206393bf0cba34ba29409a7f44b99702b8ed0e6a3dda0b09fcd343edccb811a7e862680f2d394fe69287ee4b406c23509ae7894bea7c345783725a023502dec8a0cfffd3e1a090d) Kq
private theorem onJ:opC 1770222 1863568 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2be542d8fac454bc47ae49e638df1f5f2a15931c46ddbbe4c40f31c4ba8ae8f0a2e9efbd323376dc788e13e0574784bf05a19acaf9af13c46ffadee00c2330fde8b5f498aa9e237ab5d700610612f57b3009c9d4f11bb134b8070793938bfa409aa02768dc65d5c03837bfbc3613ace4e03b46da102e2fc19714ea7f8993c639d636878d717e0ba5331cda0870eb4eb1b235a) Kq
private theorem onK:opC 1863568 1938277 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2a57c413651ab323b48791473b26c952be1fb60cc2134fba6a4a39d7856a9a90f6ef7ee10955aab87bceaea3d4d48782c4bfa160e03333de7514eaa5043a73923127685cf71f03a5a5b52821c4a329d43b8ca598f81d11b0a8cb0dad6e6eee146431c7b4e7b19d4658692a819fb19506cc3da735b26b8c4326c3bf07b4ae6b49ea396ebd5c6217ff99dca27f45240f51c9377) Kq
private theorem onL:opC 1938277 2028371 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2656c58c29b9e10f2530d9583de6a532b62b1493e3922ddbae8ac1ecccd9f3114e39e17e8d5a739a558f5323cf988a1f373e662c15d822ac79ff0aa04c4e5ffda67344e27c1563cb2795026260bba7cff8a088f4ab1e36fea75512734b79b1008c344538f0a6053aa88f0c8958eeb5d62529c77ca0aa3b4453dee7c1293cfbb14b3ba08951da219d6741dd5b21d78a59db1d4) Kq
private theorem onO:opC 2028371 2106297 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x26ef46d44dfabfece21048c9404771377a35c987b6e774537ec64a009ea9b331a787e92e7ffd6b6a5a4ff80e4d998cfbd723d8c6e26e02d27f4a7a71f465dbdfc62fb0c9721663f6a4138fa31ee7c5a264c95b80b31f97a29a85187682f41170e36f4588fbd124d428bf285940d187d3d22c47d61c269745d4a635feff0f70115e3e6d7734ba2d82ae91c197d7958af1f1507) Kq
private theorem onR:opC 2106297 2192220 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x26da483a005c950c357e88da42e6b736d24095fac5606cba5446d214e9e934f1fadb4a6b3482eef4349094f0c9a78f888e4cd69f7f23f1a48414926bd479cc0aff675abdbc0d241c0cf35ea3bcfcab5eb5cfaa986920bfbf9b1f1d5c1216eed2741cc32904f8bcd8f8e68acc7b518031be19481f9be6dc4711a1beb9514fef40c740bb8f36e23797b67713457418063a040c0) Kq
private theorem onS:opC 2192220 2277156 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x23e649a1f4f5e0de7cc648ea457e471f324c1a550793a5f22847522a3039659259105160383ce2e239d14371cb2c9282eb820a919e3b91ce899afa414491e95ce9e99472c88e3448d3320a247dec6436b42cbd8871a226748e2d236403832bd5cc0b837d10327c71691629a20e45bf35c71be87864a6cf4889131bd788542388da4379ab367a430a6a81cba998bdc6d219818) Kq
private theorem onT:opC 2277156 2362431 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x23f4cb03503a3d020b24b85a48187d1fa656e905505b01366342d23e8a68fd52adc1b0b2bb2067d81651e286c7ea95223f311119f13430b28e85d63d84a6b0da645499700385246fbb91ec2522a2e5b3b5bb0ab029235a448f9d287d6873706bedfec13919b55c7ce93fb94cdc2bdbe83909c8c5c1e3fe49dc63583eacccc6204a45eec71ff24df4efa256c693cb42522db43) Kq
private theorem onU:opC 2362431 2449000 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x21f5cc7170726158625b286f4abccf0fae627d63c564f60845837a53f4284e930b6ca457471547e21ad2900e42749817ed737e0a52a010d69403de10ecbea21f2a189d0fac86749c3a308765e1ce372788fe339033a4be39862b2e7374225de4d060818d24d50431596ed420e6359682380c691dc223a0cb4fcb1a2a25721b505e48a6df1d06594becfd3d37a77d42f242fd7) Kq
private theorem onV:opC 2449000 2525741 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x21894db1aadb643a2d6540004d14590c4a6c86bb4617284622800266b8485fb35c02e7d6cf7601c80013266dc2fd9a9e87f15804b87c000098b8ce173cd2e840f5429e36440004c1f150b9e686ce8818d0c4ae080025f0e285a333b3a411470cdd9320012e91cc2d199987238b70c3cda200096ce46170ccab8dde2a7fa3dcb8074b29d10b866474e96dd6dd587a403a579a8) Kq
private theorem onW:opC 2525741 2604226 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x21bd4efb7d5f74bab02fd0004f79830dea76d21f44e9c084b4000279e1986cd3ae4f6961bb9273a80013bfb843669d3076cc120fd260f0009d83221aa4e77408c50495a0d98004e843f0d5272b24f718b5e165b800272377867d38d56c3e607e207c400138267433e9c28e03a9ece42a410009b989a1944df36184c64329f550004d8efb0ca26e941286c954cb8940026a8d5) Kq
private theorem on0:opC 2604226 2673407 2 2:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x1f795021b3e02c6a1aea38005195fcfbca804d189854585734c0028b5127d773fc6657d2eecb042200144f933ebb9fac8aff0acc3f0fe000a21861f47cfbacc813feafd44800050da14fa3e7ceb6ed2295fd8cd400285237873f3dffac8d90893ec5a00141bb1c39f9ebd8c75edcd768d6000a062ee1c6cf3da8b5d57c97e630004ff4250e3678e47a6b53e5e111c0027db6a) Kq
private theorem on1:opC 2673407 2674141 2 2:=
 shortAgreeF (xs:=[⟨286405,4409,2674140,184798537334691338149,16318⟩]) Kq
private theorem on2:opC 1179639 1499846 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x1c1d3ce364cd8d8265327b0d2dc58adc53e3a7f97f3a75133e984167bda6d94f01c20d062ab295eac0cb0a77b7e0f74a9612c2c60f85b5fe56e5cddcc3b56b98fd3a890026afc2ae086f3e7d8c364d9185c9846d7d1535b6795debbe2afc3da6d02deee4a8756bcaf751cb78bf3c380ad776c52d5d207a79cc04e5622e68a80baf2806071489c5c3b81038a4341920192ff76) Kq
private theorem on3:opC 1499846 1610323 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xcad3f59b8f8bfa425a30d33989252cad3f46d4201adcfd9dc933986e9ecd3bf33c16d7eeb688bed31984ae9cf2ff157dded96b0491e9301811c8d0f1efdfb3f67377a48618c97e414d0f1ef2e60625b2ed62718c97cfc4d081ee7c691b7c1b86a898b97bb74d081ed7b34d942f7459c18b979de8d19bec78f8ed652aa48258a17805cd225ea2eb59051675a04988973cd2) Kq
private theorem on4:opC 1610323 1672021 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 5 0xbe1bfdb249a1f113ffe6539998354be1bfc5a562b55bd7e82539995b29bfdbfafe9ab453da7be25379932fec899f84aa8922333333d53598e2a8c899f6f4989e19e2268fd3598ba7d) Kq
private theorem on5:opC 1672021 1749945 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2d56c0ff5d265b598176a9cd3567716ab60736e5ca3f3ef442ce69a9ca8b601033b8062a82d8db009fcd42cbdb00816b78c0b9ab4f2bc4fe69ba1ed7b409c9e6284f016337a7d34aeed6bda03d9986020a82f2e53e9a38b6b66f0166f71441853852e9e8d0cfadb3780674d3f7933d63ac4f467db42f47c00d13788f90b3beaa7733a7557a3dff0f98cd82f788f993b99ab7f) Kq
private theorem on6:opC 1749945 1832816 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2a82425880c172cfca2a81df37eedf541211874f65ff4ac5cc0ef9bd27eb0750823b6520372c073676cdd6c6d83a83c324c2311c5d5dc3b66e2272c7741ba136332ec096451d736c75763ba0cb86c0206651db90eb9b42d5b32705d0624425696e23674cd90ff599382aa52da09ff6145f3a66c133ad1541362d0387e86e9f69d035cf3b68aa08d5268cebcb5b240e81acdab) Kq
private theorem on7:opC 1832816 1914343 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2851c3b1981b550561a539ef3a6bcd428e1cb5223e879bf0eb4f79d1d27a1630deed0f420da19e1c7b4e823450b186ba166baa624a1263da73a0828a6c33e1e9405151f0d11ea3997b1453618d9eba94807a2da0f51cab86a7570bdf6044041e3b8ce79ce4599d3ab85a0209ca497cfd4e3ce71990aa14c2a80696ccc243c619e33882a350a61402bd5fdfaa4aeb0f19c1c60) Kq
private theorem on8:opC 1914343 1991372 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x276e44f0fcac3bbbe5e3a1523cc5973b72265b7809a0922dcb0a91e3f909ec912975d509b7ac8cee538f0e2acf648908d5c6175c9993929c77f41278ac4633be3cbd75090f14a3bbb673c56220fb50475adf6cb4a51dbe62969d1083fe904f68bea5a520ecf88cb4e880744c3c364625a7290760cee83843e5de51bb1beff6a9503acec941c21e5e77b1b4c8c9044a81d4ea5) Kq
private theorem on9:opC 1991372 2079307 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2422c6643b241faec587e9653f74952116321648362e5c5b5c0b29f9b77968f1884479a4d53dd0dc588fbe51cb478bf61263860b53ef92c47d65a2544c5d4cbd876a3fc72495e3e6c5b2a262d76d1d326db1d3f8af1f12f295ad16225cb0d5a9c36f0568f77dbcad68ac5c71c923b176b12b47b31f2592c53cd97c34c0ed0dc9563d52832c9628b9d75dc52a38140ab1e8606) Kq
private theorem ooa:opC 2079307 2153751 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x23b5c799fc353d56b0d6d8cd41ba2d1dae3bad278a32586320066a0baf38f851d4584c0857efd34e32504c6847c28e6236b08f76dd08d19281e9e232347111722b8d56983d8c540b841191a37a3dc131ed7e7a5c62a0412790731b5f0fc087295e5843150131748398d76bd3234211986e18a802cd6427469efcdf791dda0ef1683fe079213a340de0689ff73f998b41fd543) Kq
private theorem ood:opC 2153751 2241141 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x20bbc90984e8b2ccb9c5e0e14464e905de472549dd1e243805c70a21051831922fe82e71240546963750f717418c9135b20abacd8d3c21ba87302e1bd4875c08884be4a9308d94353d10dea4288576f882fc22a06ca187c58ce120b06025baf4307e83550b2d14670900f3834e240fa1301aa850dfe3aec7e30f159142b12740d54242b91d763df4e0a1c3b664bb86aa0ff39) Kq
private theorem ooe:opC 2241141 2317095 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x1e084a4760937d9ee289284f46b64cf04251205f003779989b827a33a13788528041e85f460d5cb412d18c803c4293c3b76524eb7308d0968bee6a0d149c28bbeb36dbb7d105245bc67068a4d38131d1b72c9d482922c4118301262dfed307aaf383c3a1154f7418092d6145d5f4333a0d1d08a30420c9494a5f38e3e4e3b468e444dc63064a495076e54c86b590472225053) Kq
private theorem oof:opC 2317095 2407847 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x1df54bc392c74fb5f4422864497b4cefaa5d02b8f45770b3de832249d1880092df4408770a4436be18123e45400496a9ce6bbbd0a69920c0915d56063cb2cd591dc99b5da385c486441031e5826ac02113501c342e240ceb7b0d2b74987fc2831deae1611f3db3d86956aa3b3ecb7eaa8f0b08f0a0609cca8d60d6d1a3f2b5d053473a9904e653511a75f19d89d8029a37c39) Kq
private theorem oog:opC 2407847 2484935 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xefe6683f8e232737215200025eac6efe6674b67ba959ebc4480025ce4af00a6658bfcdbc169454c0025b1cef00a656644da99ca9ef8000259552f006647955853bcd6e748382578d6f00663817cff66bd2226438255c5aef766287ca57fc3e8f80c36253fdeef76616d0cb85761a60c436251f50ef92605112b02dd71ee8c3424fec2ef925f36c74bb9ecf26603424de34) Kq
private theorem ooh:opC 2484935 2566970 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xeebe72fb98028525b7a6000272b39eebe71e7c37040c2fafb800270b2eeede70d41e71a6944e9180026eb22eede6fc0b05a417aa8b940026cb17eefe6ead720f032d7aaa40026ab0beefe6d9a6ad4bba88ff3800268b00ef226c87932ce17df7c6000266af4ef226b764d6426489a8c800264ae9ef426a63dd62bac50900000262addef426951a4c42387c833c00260ad2) Kq
private theorem ooi:opC 2566970 2644903 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xeeb27d41bb54fd350565400285ba6eeb27c4dae9c1816d21dc00283f9ceece7b5baabcf1605ad9800282392eece7a6872bc1c49f619800280788ee627976cb8b34eee1a3c0027eb7eee627861c5e12ca6929980027cb73ee7e774cef943d8f5efd00027ab67ee7e76384f374ee6b5bec00278b5cee9e7523ddfb7c80788fc00276b50ee9e740fa351ad7a8f7f000274b45) Kq
private theorem ooj:opC 2644903 2674141 3 3:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 5 0xdfb2812bd79ad505416ec0028cddcde7e8068a1bf1a1a6b0440028b78ede7e7fac526b3690714340028a223de0a7ef1877793057da6400288cb7de0a7e19bd689625cb0600028742f) Kq
private theorem ook:opC 1179639 1498706 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x1cb7fcdf4df373194172130b2dbca2ee81e3eee3c90badc8abd839684447bc7f03c42dcd31ba754ec0cb0eacc005f75a554136eec935c5fc5707760f57b5eea5ed98219561afb2af15b0dedd9046d1a22e1c73197c953e2087e1ebdf50b7fae2c1c56edca8b8bc4f7f557c6bf9c69ffb4d7685346ca5a1f9fde156a3b4341c23af28662b4761c83f530f44173dde5fa934c5e) Kq
private theorem ool:opC 1498706 1591220 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xcbb5f328c5d51b18a00c9321847b3cf3ff22c46567e0c5d0ed30182a05cf3ff1637dde1ef30c84130181247cf8df09af652425b6b3193097fa89cf8deffa85bc2714bb7f93097e78bd47def5ca9de830f4ec958b17d48cd841ee100784acf607dc98a97ae8fd9e9ec55f523432c9974589177be8de85ea09b467fb8a1a38d8797385ede85e8847e4b0739afd3d87970b58) Kq
private theorem oom:opC 1591220 1654371 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 5 0xc055fb66bfdc418372ea137193e62c3edf8e107ef6a2287b093518f344c3edf7a080914a2fc66f53518cdb5c317f6602c9cc0fead6fd3398a826cbb5f42438add91c6575d32186560) Kq
private theorem oon:opC 1654371 1735420 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2b8bc0c46c4f004bad8f127e34f5f75c5e0566c5baf2523b5593f1a656bb0d10254def9655b12e329f0d27ed586880ec32c6f89a685654f868cc66cbcc056a1d5a0283e716279342cb165e60198cc88ff14f9f253c99f57bb9eb003c6f7e5ee50fff09d8cea4f5cf57fcd4fa9912b1c4c84ec66bc3ef373fbdbe4283f545b89a7233130179b9fcac2690852f2f329391963f1) Kq
private theorem ooo:opC 1735420 1803218 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x277241ddc43307c32eeca1d73707a33b920dcfd315ce608fb9ceb9b623da2b70658276899ca32b6e754da054515b82ec7ae6a048f60413aa6c8b3e93e41568a743d9a8e7011d23609eb49f209d3688e426aa50d0e91aea6daa6f04788525b74ff9bc2744d67f25537820a7548a94ba64023a26ae13ab3dc0ed9a9525c3b01e928035417159ee06c7fd46e54376cf9401a8dda) Kq
private theorem oop:opC 1803218 1890525 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2686c34d1c2a78c4ef7c61ea39b1b93436194a56de334353638f51cb7ce9cf30c14df118ebb8f5f679ce4b604e7985c371ac1b05a282f3ce71d6ca64dc2bdfcef77874f25c9e338a949326e14d2df70c4362b6a4f19c3396995309db17c8e122d744477ce09444ca9849c935672d89c06e3be6fb3068aa42256dcad9158528d1db378df54552100ba8d4c22875670ed9ba566) Kq
private theorem ooq:opC 1890525 1959740 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x23b2c46e4fd1454e1a1cc14a3bce771d9622699e36de7e5db94a51dc818904910b0c8136b9dea49851ced47ac824881d9bfacb80723dc28e76352240043f19d4bfc5505ed79473ae33520021ed16ee929546dfe0a39d5b7693e50f0daef62daaadce27c0ea2a8c9f2874fe50c060c605573e074b00e4d9438c46e1453859bdf9ed3a256926ca1b6696f9ec964fc20f69cf5c8) Kq
private theorem oor:opC 1959740 2047418 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x204645ddcd06797d42f6415d3e7b7302322dc03a0813cf43d6cae9f1ab2873916484e9641ad3b8a4564f7bd5c39c8ad8c24e96b5c6bbc2b27b5292268c54695caa9d6b32c39563d633b13462908fbf711fa6042cab1e8e9685a313ee3c18fe3138dec548f35c7c2d189ac5bbb70f41b8e32a479222236244b08983e3d20048694e3c4b031b12247b80791d9f980a0a71e065e) Kq
private theorem oos:opC 2047418 2118059 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x1e2fc706b9a255c0e8ad08c540a354f17e37562aea9d9ab2b2062a037457e9f1b3b7bb434f11d26233500e703f4f8d6c4a5a594897dec19a8015a9fbf469d6d3d1387d24e11673fdbe6fdfa3400f7067e3206f50b39fd3228657198b38bfdbd0f83a2594fdc28c32b8c83397e20bc6ddf42ca7e66ae019c620538322f51b38a9613ef60b00ce2ff8fecf656c3c694b09f5c5f) Kq
private theorem oot:opC 2118059 2201674 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xf08e431ac9def23f869d86c219849f08e41fd8f1a9b549f5606c2176e2f43e40dd488faaaa701886a21557af43e3fbf36bb70bd68fb06a213413f5963e9fab3e6b0993294682112abf5963d8359c98eb9e19086820f144ed923c65df5e2a697a81466a0cfdced923b4a8aebec4949cd466a0ae75f5ee3a2d7e64cf815158065a08d0df5ee3932a4fdbc2f7521065a06f5c) Kq
private theorem oou:opC 2201674 2281042 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xdf564da01496240a3d8a474a2ce51df564cbfe8afd2d6404e474a2b4bee2d24be0f1caf7ddee95473a29b2be2d24ae2e8343b9a1d95873a27df1e05649e40c65cf2cb2e0871a260b6e05648c181634445d104071a23f4fe196479fd7bcfea62e39c6fa21de7e196467dccec2bb31d0186fa1fc80e2de455ca27666c7a56986da1db18e2de443c61ef6ab10cde06da1b9b1) Kq
private theorem oox:opC 2281042 2366198 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xd11e58a5cb01a211a7ccc2d241af5d11e576d9d8c482142d882d23f68cd9ea56353593a361d8e882b23d223d9ea54fe1f88394ef77742b23adbadb6253c6338ccb02bec0029238951db6252b271cdfae7ef698292368f4dc9651a003e09e399f5cc27234896dc96508c92c0f7c04949c27232839de024f7ab091dea200b90252307dbde024e870dcd3d59f32e42522eb16) Kq
private theorem ooy:opC 2366198 2450376 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xc80263c5aa5d649804f94372563c7c80262d2be42f5141e0b0372547e7c82661df01e1dd103ba7835a52c07c82660cbbe4f943cba17035a50c2cc8e65fb5e4811455a984033a4ec50c8e65ea198ffe0f8c604033a4cc75c9065d8da999e4dacda4831a4ac99c9065c5338d19a021c6c431a48830d06e5b184e6a756f023f82f2463c7d06e59deff7803c8ed8302f243f5e) Kq
private theorem ooz:opC 2450376 2527088 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xc48e6dc551bc50aa5833400268f6fc48e6cb935134226b147800267013c5326babe5ed18f928afc002650b7c5326aa02be752490ce000026315bc5d669934011f7149590c002611ffc5d668868f84778f4edb40025f2a3c6e2677b5ae8bfdbe86680025d347c6e2668cb5088e79362000025b767c77e659f86b62d72f06b400259b87c77e64b1300aaf6eec2d000257fa7) Kq
private theorem ooA:opC 2527088 2607368 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xc19a785146b28858dbf480027c907c19a774341fba76d641180027a9abc226763408bf1fa50ac3c00278a4fc226752664dce39637c3c00276af3c2ba74178caebb3588de400274b97c2ba7308edfa7bc28f16000272c3bc35671fbd33e26aab31bc00270cdfc35670ed96991261999100026ed83c3e26fe0de87cc646da5c0026ce27c3e26ed3044da8575e2cc0026aecb) Kq
private theorem ooB:opC 2607368 2674141 4 4:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xb63281300421c61118e040028cddcb46a8057fc296bbdf6f040028b53fb45e7f98e7935995c61d400289f76b45e7ebfa04873c2347f800288690b46a7de5152b34c4c085400286daab46a7cf549bc346eaeec00028523ac0fe7c0696e713cc80734002836c9c0fe7b1a1418ad3ec956400281b59c17a7a2c5111b999315f00027ffe8c17a793eba3ea6bdf32d00027e478) Kq
private theorem ooC:opC 1179639 1518496 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x20b57d320e5706a9a9350b0b2e573f0653e6fb06c5dec5c6aa98416df3888e0f202c1774c26cbf26c10b43f34864f829586724841f2c460058906a4febbb59427bf71546ad2fd2b96c9281bdb100c6469994a00d7c957c8998f8ec7a4c01d6b4c499cbf8a9eb9cf89f5e3018ab313977c0766544d92cb77a8503375b4974e3a3b0296685a975cb4faeb5f69f882b9db93b2e8) Kq
private theorem ooD:opC 1518496 1599688 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 10 0xc879f44a24574d0fa5cf9311868c7c879f3601d3075d0aa8c531184d3fd003f273f83d404aaea3d2f9831b6d68ff0fd9121d4d5ea1012e9805a8dc2defd2f5ca2e72f09313c17e269dc2def5b9060908d5b0a53c17d450e27feee19098967812ac98a17c636e27fee3e312aa438982c58a17b369ebdded95f926599b461798917a09cfa33ebda0ae4d73c13ae587976e79) Kq
private theorem ooE:opC 1599688 1651229 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 67 15 0 4 0xb7bffb061d7ebaacada2d3699321cb7f3f8afddd6bdc636c093498ec6bb7f3f78775a3b7ca3960d3498c993c03bf65b4b4da1621012d3298a6ba) Kq
private theorem ooF:opC 1651229 1738589 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x2624c0d3011793b04ded9a7e350eb9312605e63611a507a4d2d3f1a72f09c1b02996924a6c9339049ecd2f41ce0d8119dd11a9993df8c4f6691cb281e40736c0f2e32648e4a79345fa940f202b3e279c97aaefd53c9a1527a5ed00e5519f16e13f7909dccfd3cd39f7feeb785ea44f10704e866f5fa9cfbfd1e9214b22337f5a7433354d5f99fd5f17e78b8939421381977cd) Kq
private theorem ooG:opC 1738589 1788932 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 8 0x8c97068c2bdaf2dd5cb54754da601c64b830845c542bf7c89d3aa6cbbbe47bc16526cd8c11fbe4f1d23623b723de0a4e364c5a26e9424e91af802922d04b9cb34e991b5966738d6f14c916822c358535fe8130b39c6b1cbe55ec0fdd70517ac407cf9cb35606b2af60741622e7a5cb70b0e59a9bc9) Kq
private theorem ooH:opC 1788932 1874244 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 10 0x1e77c3091e698281de49f1e6393286f3be17337fb5f0b5cb798f31c79107e5b0b0e221d7ff4cd408788e2c6ebf2d854165632b96a84e53c470e2aa029427e1c488d7df2e4a1df3830ef014a12b46a74b5700395cef9bf3aa838908bbf8735b79fbf2c76cde76ec1c48417e0fdfecc94df03b66eb89e2ccc1e8d64e721b5476a9d7371ae116660e2f93414d2254808eb9b6cba) Kq
private theorem ooI:opC 1874244 1942626 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xdf222141732dfa8eb5e04a31da461df22205d5d95be04084e8a31d896be3421f78f6c0e2bfc7ee8a19d6e74e3421ec342e123443beaca19d58e2e6921e11a59f23dce2ec8f79d4350e6921d3a3a7614db3c6f0f79d2aa9eaae1c6346c82f58996f4f61d1202eaae1b6d23b23cdaa6ca0f61cf5d6efca1a78dd064c708a380f49cd9a9efca1960f4cf11ba7af80f49cb976) Kq
private theorem ooJ:opC 1942626 2026099 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xc9662c24cc41e1623bcd4ac1eea72c9662afef584245ab1010ac1ec853ce3e29d9bee8d7eaf1528aa9ea633ce3e28b5a2d149d3c9da0aa9e8414d252278fd49f31916dc70a89e61f4d252266d7272f0165e660a89e3fd5d6922549898b0f7e2b23ca69e1db5d6922446c8982ac78106ca69dff60daba23448e501acccc70ca51de10bdaba2242ba5729e6e54bca51dc2b6) Kq
private theorem ooK:opC 2026099 2101408 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xb876361f2540f7413986cb4a0109fb87635583a3e8e62d0d4cb49ff9c3ba76348fd924158236b28b31fe2e7ba7633abc19e141bb2820b31fc8c7bce232c906320500f68a8b19faea7bce231c4713595a6b112cb19f90ccbfce30c20442ba98eb01cb01f72f0bfce2f99ef163fbf48dd8b01f50d1c38a2e7241acc2e1436acae1f2eb1c38a2d4bee39d08651e28ae1f0c92) Kq
private theorem ooL:opC 2101408 2179376 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0xa6e64034469eb9036d2546921412fa6e63f1d5b32fc241c318692120a4ad9e3e07b2a361a1b8f1467210018ad9e3cf112369c315ffcc6720df8db0c63bdadbc4668e6321865a0bf01b0c63ac719d951f274e3c65a09e76b38639b1904d326651e9c63a07deab38638bcc7370663f5d9063a060fcb62637c73b2c9aeabd9346220440eb62636ee0b6f66f7da73c62202a57) Kq
private theorem ooM:opC 2179376 2264021 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0x9bfe4b5f7bc19f5825b5872a28bd49bfe4a6ac7ce808873be472a26fcd9d86497775021435e50a4712253c59d8648609f51e862bf544712233bc9f76474af13a97fb122c86f2213b39f764635a78b4a6066cb46f21f3aaa36a45209a76b98ba739c6da1d3a1a36a43e4d8c2773fdbcfc6da1af05a3e642a93869f01650e1c6b218a68a3e6416e89c17ccb6ca1c6b2165cc) Kq
private theorem ooN:opC 2264021 2343173 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0x939255a645cd676a431e82aa3c10493925477802a197ba0a902aa39d8b9576534780105be62baf828a37a129576523bdf6a2cdbe417c28a35a8a971a5130223649ed3206426a33b02971a5024a9b94fd9510bc26a31b7a98f64f1997905f28d607824a2fbf298f64e2c73b264fc0cd3424a2dfeb9a664d48365303143a21074a2c3e39a664c55479acd7b886f074a2a7dc) Kq
private theorem ooO:opC 2343173 2431712 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0x8c46614cb26b1c1c1a40835251adf8c4660407253429207e4c3524fbd6875a5f315138e32ae589c3324dccc875a5dfebaa98c8c5ee983324b95389fe5ccba65f2dd262b84312495da89fe5b9a091fbf0c7ef7c312472618a325a671361555e7422c2ea44ee88a3259366e9a045b99eb02ea42b6f8c16580632facea9bb8ac2ca407f68c1656d52c7a764198e482ca3e47d) Kq
private theorem ooR:opC 2431712 2506695 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0x815e6b1e19baab84f9d3800263fc6815e6a1938a9c3478cb74002621398262691328f84ce624950002602ac8262680ea60519877b8440025e41f83966708f450e213b6fa00025c592839666211bc4a0e61c2700025aa6a848a653964fe56c82593c02258f42848a6451d77bc1952cf900225741a853e636a6ccdf9eae356436a558f2853e625b58f96ea3635c836a539e9) Kq
private theorem ooS:opC 2506695 2584905 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 14 0 10 0x7ce2755fc51ed60d4a0f4002771487ce27457b60cd2f01b768002752bb7dba73512e971192b6b180027342e7dba72497c780aa33ee44002715a17e967143518f82348af1c0026f7147e96703bfcb9ef8b31f600026d8877f7e6f362e962742f40d80026b9fa7f7e6e2f375fb32fe337400269b6d806a6d29c6719ce5c87d800267ce0806a6c232d2ef40634c3c00265e53) Kq
private theorem ooT:opC 2584905 2659203 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 13 0 10 0x39bb3f99ac7fd540b86b6001449c173767e482313e61c5d9d8002878c7f414fabcbcb01cb4b61700050bc19e829f1dbeaf0150947b6000a10d47d433dc73e528a491db080014144b7a867a86b6c86ea7efec400280a09f694f2fe379b644b325f0004fd6f9ed29e1d94f735e3f6d930009f33bfe093bb78a35a5d25ac720013d7317c127666a8bdb557bab3800278fd5) Kq
private theorem ooU:opC 2659203 2674141 5 5:=
 shortAgreeF (xs:=hWN 297991 4409 68 13 0 3 0x1ceea04c97ec04adb5816000a337739954064896c093de00a4001460e9732a7ffd77c36c1a07d680028aaaa) Kq
private theorem ooV:opC 1179639 1556045 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x22fdfdd172583259eaad1b0e2f7c991bcbedfe11a318648c2a58697ae5490b0f6442fa39b2a0aedec2cbc1dfcb23faa508112d3c02fff6125d2be278c7cff5c81891f402c43062dfe893c63e64a05046e93a2ec18316cccca6e2f2455781a3cc84c66c08b4d2a5818f8284db8e46f36d875fc589be2f6cbb96c17d1e24a56252f92b67399957d94b3ef3499791515cf154d11) Kq
private theorem ooW:opC 1556045 1560133 6 6:=
 shortAgreeF (xs:=[⟨265898,5191,1560132,142699689910055604364,35831⟩]) Kq
private theorem ooX:opC 1560133 1624538 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 67 16 0 10 0x3ef307bb89ceb85e1a693193b2e8c3f659e40826be57e0d3118a7507461faaa661fbb790f1d2988c444f0002fd19cab8a1628f7a84c461a7ae2437e536ec2c85d25a0325c30719b121bf1e2e0a6e5f6ffee52e1822f98610f8968654d1fefcbfa974c069243087c269efcfad4cce3a4ba5feeb621fbe0093e978f923ad82582fd46d10fdef8db07e0a98c54252c17dc3d) Kq
private theorem ooY:opC 1624538 1701892 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 15 0 9 0x201c0d9fac3880a3813b19f8030001005d52ca7d9a159729d8cece600007fed3b6224c24b88c4e666ee500003fd15232c740f36792733332180001fd6118de8ab85d6f1381976830000fe1c0b15c835e2d529c0ca9fdf6037ebd7ea31586e553d4d264c5cbb01bf39ad9087bdaa3d7269321dd40001f8be8e90c99d6d0e13498ec61) Kq
private theorem ooZ:opC 1701892 1758041 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x8247d249ddda3993b39a6b4d6208635ad1ea489c35ce69abd3581ea1ce772c33307f3966a9c460712adfe4a2fb7fb0e59a955b819fe59a071f861cd4fa6a0e9605cfa95b0cc2e91113e9a6f678147a92bbcd484f634f6696ca6045479ad76d7688313d9a440780e2ea116e069f9554f268b39202a6b49a4eca825013c9a1274) Kq
private theorem oo0:opC 1758041 1837581 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x84de5aa01dbe633743bc70283212490fb4aac5db050ef1be697844618310a8d78f843b46f0c8a0fe88fc396fde936ced1b9fad83ae769f1e654c4253ac6df0e20dac89bdc28a55124eb1b5cb48328417b5c118937b3a66cf4be0bb30eaadb138dfe0e99b212b82b13daf77be944843a06c149e09f0e347c55575560e81aec40) Kq
private theorem oo1:opC 1837581 1913561 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x876148521a866be8a3dc74cb621cb6609f5f9199d3cf71d1b1886f9d00e8edef66633d8740d621afade5f1910ab304f61ce8338683a66775d85ad283d073343a1901844eb123ab710f41cae0885fd03d5417154fca3ca723c0a16e800ef185cbdf98f29c6ffc8576ef5da4f2912e43c47143da14aad9ecb4ceec570f11c2d81) Kq
private theorem oo2:opC 1913561 1981828 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x8996bcde64202d7e929e78f60e253f4668cbb1f8b64a79e1c3a8908cf4efd830b1cc29677ebc623284507a41ffec30a59ddd5b888b2badce8a8dabb29076ff12214deaa1525758fb0a41da577881bd42e36318757c28a762caa1fa9b95cfb403463ca29d73c987bc2b6747940cd4c3e07571a21e3a3a72f83b8eaccf81d47a0) Kq
private theorem oo3:opC 1981828 2064907 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x8c51b473b4b32b5ac2c27e082a3049a5b5b1b225180b09f64eb8bd34e64854c177d82bc7d1f2e2e2db918eb3b4ae6caf1f26828b435f0d2fccf36ce2b47c14e62bef9532914efc2f4ad1ee3f08ab404a0c62221a842ac7b0a9e29b2807b332bfc3b0ab1ea15e8a253eddc4ed3f09c2a47a00562777bbe2528246c50a91e5ecc) Kq
private theorem oo4:opC 2064907 2135266 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x8e9d890f37e39aa7819082538639835a562ce689e34642078378e23d4c4c3d8d773518a816e32379d66a5fb2d9b8d062a03ee28daaacce04bb1e5eb1908088de35d44120276715c98642008bc8d3f7cf5b4b16b3352ce7fbd02341f2d26edbd031f4b39fd5c58cd04e785330112e32c87ef12632446ec0ca4b377a4b21f9f2a) Kq
private theorem oo5:opC 2135266 2221688 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x91712a7a9ad79dbfe1b88799de44b33a29044ae6e686e21c6b990e810bd09590f9161b0869bee4268582ecff543b086c2182b4904c06dfe22b6b9561a88579b63ff9317e42bf1ef246a213a268fb09b6c0b2df81a61a084577e3daf2b27b4cb267886820f5a08f26f47dc8da8799e1988355823b88cc9342d5cf7186620b521) Kq
private theorem oo6:opC 2221688 2294851 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x93d82ff762b0c565c0948c110a4e797f8dd740f8b002522e8ec93679a8d5e42ee0051ce8b36564cca0658c121b22f073a2b54892fd711258602e83f1cc8a73ee4b038caafaf411f9c7322813592845e74ead3e22961c68995be48fe5d72d33df610c71a245b191fa7ddfba6e5f9b71be8897ce46d70dd34c0516ba46fa20635) Kq
private theorem oo7:opC 2294851 2379485 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x9699efcea1960dda10ba913b72593dbe42a15e5b9802ea42c4396056486ca877482b0b29026aa56ec5859da2fc40782ca3e7119571195cb6e9e631b0aa8f11e2549d4394f02d7c8782aa3a1df94dd63a085d1e22910a28dfd1a52701547577f84fe828a36085945a8600b9ca4a5f909a8d07125064a5c44f91b37f426a32303) Kq
private theorem oo8:opC 2379485 2459472 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x9940064c0af97fa0f0e0961d3e6418eb74820b6241438256cd398cc4d6483481679c0da95495a62296623d61801b7c36a53411984846c2fe86a17d80d294572e601aa61625a25f81434a4f78697c4c7437ef4ca06f0cc9365025de8d448a7b3fb5403324b6a7972f10a6cc102a1960c292503a5b917612eb12241e430a47175) Kq
private theorem oo9:opC 2459472 2535752 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x9bbb0a5edc72d8b260009ac51e6dec0535f622ab7380026937b9b3b0367759d5f45400099d6be6bed9d20bfedac618002657e39abb7fb842d7feed600098e85e69ee8d88dd3d235f000261c4b9a3c28b3d1f8e926800097f9fe67f18b42a11d6e7780025e0b399bca835b02e8a4ec000970b9e65f53c8b36b26c0740025a51b) Kq
private theorem opa:opC 2535752 2612032 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0x9e3cc10b9e2fbb21b0009f6cfe77f1261dead6b8d140027bd739dbbdcfc8bde0efc70009e7e9e75ef4a73050abc3f8002781db9d3b7c04af49f3b1d0009d903e73ecc1d47feea2384002746439cbb46f323fe16b040009ca1de71ec45d2f9b68b90800270aab9c3ae70deef1d423c0009bb37e6feb1f0ec4ed1859c0026cf13) Kq
private theorem opd:opC 2612032 2674141 6 6:=
 shortAgreeF (xs:=hWN 297991 4409 68 0 0 10 0xa04cb1e3f650d4bb2000a3377280a41133fb82d10200028bd98a0055a020a078e7f1000a2b5527f4b46c768d8120680028963b9fa050058f77e4a7c000a1fc867d9bacf51bb697bd00028650f9f2e4960e010adfd5000a12bf27bd7750e06bfafc50002830ea9ebd7973deae6e991000a05b5e79f3b06e80829d90c0027f90b) Kq
theorem opV:oiP 560 9 6:=⟨298000,113164,1911096,4409,49790982885403936184534,oi1,(((((ons.join (onM.join onN)).join ((oob.join ooc).join (oov.join oow))).join (((ooP.join ooQ).join (opb.join opc)).join ((ope.join opf).join opg))).stack ((((oph.join (opi.join opj)).join ((ont.join onu).join (onv.join onw))).join (((onx.join ony).join (onz.join onA)).join ((onB.join onC).join (onD.join onE)))).stack (((onF.join (onG.join onH)).join ((onI.join onJ).join (onK.join onL))).join (((onO.join onR).join (onS.join onT)).join ((onU.join onV).join ((onW.join on0).join on1)))))).stack (((((on2.join (on3.join on4)).join ((on5.join on6).join (on7.join on8))).join (((on9.join ooa).join (ood.join ooe)).join ((oof.join oog).join ((ooh.join ooi).join ooj)))).stack (((ook.join (ool.join oom)).join ((oon.join ooo).join (oop.join ooq))).join (((oor.join oos).join (oot.join oou)).join ((oox.join ooy).join ((ooz.join ooA).join ooB))))).stack ((((ooC.join (ooD.join ooE)).join ((ooF.join ooG).join (ooH.join ooI))).join (((ooJ.join ooK).join (ooL.join ooM)).join ((ooN.join ooO).join ((ooR.join ooS).join (ooT.join ooU))))).stack ((((ooV.join ooW).join (ooX.join ooY)).join ((ooZ.join oo0).join (oo1.join oo2))).join (((oo3.join oo4).join (oo5.join oo6)).join ((oo7.join oo8).join ((oo9.join opa).join opd)))))))⟩
end
section
private def opn:List Node:=hWO 1 0 11 20 64 1 14927921 0x1092df230d252ce82762c2bb82093918ce0c4e8c66e1874bf91ec8c7d8c4918319b039d8c309d23d04ec8c483325725fcee749d82724639ddd48b00193000e2f25231bbd064615d1a1d140b71576d2c3d23148111d10a2598e963081918bf11d2304a59c73a49c4ba457d7d91865662ae883b80e8a7945c8c4a6d491838e487486e454e88d5df1d119e213a23207c7446051ce800068000173ac3a22c9fc74455830e88a36c9d1137683a224f6e74445f24e8883d11d10f7413a21cd567443577ce8862721d10b3ba3a2144c674424398e883fa19d106bdb3a20000074400000e8800001d1000003a2000007447f5f4e88fbec1d0 (hWO 1 472 12 21 43 41943 27797434 0x2eef0b5d9770f1aebbb61ed75dda58ebb2ec3d75d775c41aebbac2c5765d3efebaee91ad5d77416eaebb9dced765cc3c2baee4f7f5d771ff2aecb898e575dc1e06baedfa0f5d96ed3daebb6f2b575db3842baed7cab5d96a8b4aebb4999575d9f61ebb2cc26b5d764411aebb12d257657fd6abaebad695d75a8f6aebabb9f57654eaa2bad50bb8aec8b75248d0db858731bbdb8e95134f091851fe02b91b5098e921f0f52310d3c891600000000 ([]))
private theorem oiR:oiO 560 10 6 361000 139815 2014380 4819 116088221739577251935739:=by
 have hp:opk 560 10 6 361000 139815 2014380 4819 0 14927645 opn=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opE:=hQb 560 10 6 361000 139815 139815 139815 6 6 2014380 4819 116088221739577251935739
private theorem ojd:opE 1310710 1683062 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x20ac23c45337d45c21037f58ccd73ac299c6e58b12461f8691a6ac99296387118c87add73a02656a5d513148a30a2116d72a4c0b2ad3fc6a9260b82214422be7525c79a261949524bff5c42d8c544c87f619d0eb83f1697cf67829989530e34468c7bd60e252ea2771a510f649d3184f9e1f48c3c5aa40240a21778a9fc2201caa0b854af45e4c0c42370017a3b4b86bab6c154eec) Kq
private theorem oje:opE 1683062 1717128 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 2 0xf72d20b64ea4a348b40eead068ce1fdcb47dbdf3a688e81fbfeb419f0fe) Kq
private theorem ojw:opE 1717128 1893970 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xeb0b2ddba1dc14f27a147968739947ac2cb298c36c75237fea25a1ca72af91b2b695e84395409dde95c71a00fe46ca8d6228da193bc0e6571c28dcfcbb28fe68a84bbdc6a7b9486fa6d7f2ec9f320ac0aaefd0b5a521baa8efce52699538eab25ed3049386dad9ff3b491ef5107cefc5ffea4a1afb21fced238c67f421cf0e6959286b24efeeb48a89f119bb2a6e6a2b79a9754) Kq
private theorem ojx:opE 1893970 2006196 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 8 0xec99362769d22e81be9ec7f07a72cfb264d3f9afbbb9d97e44dfc1e5f82ed0933d4ab76e790ec2fe7e0788947b424cb3a21404bcc22b95f81debedd6a531cfb2efef1c353b17cc76d6235a94c39c7f00e6d6f2f39f31d852fea752ffec008edd6f0816976755357a9d4bbba43dc1e138d01e5d9d1d93) Kq
private theorem ojO:opE 2006196 2154521 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xd44941346bd236264abed69a838063512500460b9f3fb6d1485a6a0a3dddda53eec669cae85fc13568a819e877694f7ac9acf55be4cc09a2a03217dc573cedfd07f4e42c3e68207ff233715cef97e563d4666c39e081fc702ece13ad67cadda54135a08167e45dfb384e6ad85c124370ee6a059f5446eaf1387d7991203e70a728047c5c57abc4dd4fe22a2066f704e011ed9e4) Kq
private theorem ojP:opE 2154521 2301006 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xd13b4c1bd3eb1324420af5588c713744ed2c7a76f59845f29bd5622e799cfdb4a24a900dd6f0ab606de8acb973f6d2484a7a73dd3b3d61b7a27e31dfd74816afe99633cb83d6d28925f77f5d1bbdf43507b49b93db4a20d42ddad45c726b800f40bd946c087441b76b512862f3f0d8db94edb02194cbdeeb437a2bc3c175fc5536ae85623f7bad095826ec89fe8ab85aba11c54) Kq
private theorem oj8:opE 2301006 2452791 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xcac5576d8abc7fd42ed4f5b095b4db2b15592622ed9dbd53a856c2531eccceb55223ffbb137b676b59e93da8733ad500150701a92dc5dd67a4bb57ce7552db54965b28fc94d58c92003339d546e906894ccf7aec9632444c2d29b509734137f696bbfa57a9025df4a6d3dddff0e64153f2515ea3ce2dcfa54e5818e14766c8e895688e4b8b3e9534e7c56e0af7604e55a235798) Kq
private theorem oj9:opE 2452791 2605884 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xbc5762c85a6212e6d616b4809f0ceef15d86bbf3e0e91872bfd202789c8bc5f609302a4bb80009f446c9d4152f17d7d4b07c6af1fefa791b270eacb56d5e12dc35a9b68c1c145a9b340ed5b57351df76db329106516a68b5bb6ef5b94bd8082a1c1b0f4489926cadbbd69ed7c6950d3dbaf512260f55bb2b5960aee486b9c62e643a9753e2ecad619f7c220b7ec4b190ea5a117) Kq
private theorem okb:opE 2605884 2763987 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xafa96e84e64042e89ce3b362a8b34abea5b527513e690b1701cd8a9ec31b2f36c0ba8410c4ee03f434ca6ae3ecbcdab436138a1d36b980d3296aeeac096997c8636e7fff28e33aa4a932b025a17fe662a56be94b8cea8e9abbb736723dcc23d3c74e79326a2a426edcd983cd9411e27de848c9a86f96bc8b6501088c327051dc1492a0d88af22d8f993180f610c6d7d24a7fcaf) Kq
private theorem okc:opE 2763987 2852417 0 0:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 5 0x2cd6dd390d8fc2e0647000002b8640b1e7732299cfc93e93974378ac6feec79dc846fea83703d8ff0de2ae508b08b710232afc895ea965376aab856c22dbf15d5e272d9733e8ddaa6d74) Kq
private theorem okd:opE 1310710 1641015 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x21fae360357c86b0d32627558c851b4452c626707f92dc00cc16a7188b2688a58bc4f3980e2066ee8d4e30a55b14f91678e576ff0c4b7afa8e6068d2206a2a279d166a8252f638acbe774475f44aefbd242b50139271397566e91b187af03177781e9c0e61c2d4e6325550c09eba77f2b89052c2457dfd24fc212cbbb1766107da01828ab5e1ce2441f895b42092b596e368951ba7) Kq
private theorem oke:opE 1641015 1677609 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 2 0x2144a3b7a271155ade4535578ccc94428947182198996da8fc36af1951af) Kq
private theorem okf:opE 1677609 1876796 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xe9e52c95224f1ee0c0a8d95c728cefe78ca98c40f581870963a539c319df9e32926c87ee18081f3294e6fc2c7e4049fa8c49e4ada76c624f9bafc4e65325c1e698610e385dc92a6cf163994c93295010745809c9e4a9b090cfd7523cc7acd8e85faaf49206b56ffe9e48917a4788dedcd3feb61a83abfa79213835db71cf82c94ad86933cfe3b480a46e4c4512fe56eb29a163b) Kq
private theorem oki:opE 1876796 1956782 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 6 0xe91f3284e3d4336eae9d17d4776eb7a47cc656cf5369bea0e35f51da9f8e84f30b3276b9ff2a9e9797875e10fa13cbef7a0cac213835325e1d468ee6972ec65db2fc773933296a7453679a5cb6bce7d213028c3d25a9cdc0a) Kq
private theorem okj:opE 1956782 2102674 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xd7e53d6e357550c712be48208056475f94f201fa689ead61f26081fe567da5b3b906069e8b0aeb938147ed4f7696cea0a630cc2e04c242051f7e32e467396f637b03639f51a8067d1c9b919ce0ef5b429b0ea8502019f083ee3b1370737a55ea49a7067f27b25578ec4d755908fba63fa0f9fc9e8a6de85534a20a9f995ce772c7e2792e13a154ce4f240baa88940a9f89e1399) Kq
private theorem okk:opE 2102674 2251785 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xca5b487b0cb891d5fa9886d0897023296d1d4159f46af698b01b4221f14ccf746226559c6ac0ff1f6be87887f33dd13e4f98eb18a4ad51afa1a52bc69f43d039ce285b810606ac85a0db1a7d0aa0ce66ae7b70f19ab212b42d7fb417b67c773fa9c66969a83b9375fed01d4b64e33e7696b5a6a0b81ed0c33f7214a8199bf7aa068a8207bf430cf9b584ca592213ccda2a04bc0) Kq
private theorem okl:opE 2251785 2398564 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb9bb535f340c0be255d8758c92658ee6ed48ea16d73f38a729563245d63c9055110db5e21279dbcf57a90858b24153fb5dea7c45a358295ea3e562b7d74ece0a23105e1ccfd5688ea586df5d36af9d36e720ac4f95a236d61c9a74c85dd3066a86431b5588cc583269d2e16e5c72e10ce92d5622fc0acab94a8b8055dcd62092e6e08b1ad32ae526122ddd8a7357765b822915e) Kq
private theorem okm:opE 2398564 2543529 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb63d5e21bf31d823626644589b3ea2d8f5740b3e3783614d63516269498af095be58723278ce5adf44699661ebc256b20c60a10fe0447111a61e77bd3f59a7d9bce43e99e1d436978d9af4fd62ae3583362dcb9250da5aee6bc6157b5022a6ef0963745ae95e996f1855ac670956bb3593496ba545e5bbdb55ad323652f3998a15a0944592ef6d521dfd925dced95596824d564) Kq
private theorem okn:opE 2543529 2694734 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb259695e3d4a2df6e781c338a47936c965a103a9de1e683c9a0ce28e33db189672333ed86febc431326a2a0b2c625981d8b72fadf913c8c9a86d1cb08d64f15ce9ea197dcb548ea0c82ec2358f3a1f82121b00e4923a7f6fbafa762a8d15cb19bb1af347c9eefaabe9d861e44b50c06e66591f2780daaebf606462dff7a708dfe46a9d1726bafd7d103951570d7151d1aa70ab9) Kq
private theorem oko:opE 2694734 2852417 1 1:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 9 0x2a0ddd3a1f54d518144c0c002b8640a73372eedb4087b12f022384ac429e9ccdc741c4c84036b8b94e12ad683aa8570ad734adf5ff98e0372aa717eaa15be41f36f089384e10dcaa623ba7d36e7142790b003adae360a8a05e9f4db4b48e60821ab1f4cd829e5a5a3636be7518024f3961ef34aa68cca8d8daa91d7abc36e8fd50d2a960c0) Kq
private theorem ojf:opE 1310710 1648240 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x21be23721939d36b0f0721554c9337c2a046508b71e28f0418c6a698ac748c1f8b99578dec02f2f09d4830800d183f1662d1fc0ed9c6343a9060529e326e2b32d7b62c1113f4b8acbf4a3c5cf44fb0c342f8a38643f13179288933188bcf6951529ad687e222e28b72f8b0e400a2943cacf2dcc2e59b07e6f82161e29aed9006705d84cae1f1d1a8c23e30564eda601523651553bb) Kq
private theorem ojg:opE 1648240 1809037 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x1cf7a4f18d8b607b28b7bd26cdcd4639ef499f1acb29b0fff12e4d9b624474a892b5b3ba314874a7ac943653f8e951247b1974ba4c9a5f69286bdfd5f8464725b8863eb26d11f5b8d62f6bf08c8b325973a0595ede2b71a9de77dfd9102b084034227e07d6934ebc30e0b203bce3eab7812b99acc6869961c163e22905a253bf7149598ceeb4431447794c1c683ab20ea6af99a06a) Kq
private theorem ojh:opE 1809037 1923004 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 7 0x38dfcc0591d3262deb9a165c1d57bbe37f2f2749d8cbedacbd3970749d0bc9dcb8c9395fd6ab0c5fa5a1cf6c8f2772d22e0a4713ff56ff96872fd8b8dacb05117b5c2d450182551c87fbf17f29f208d39eb970ade9467064bbc5fca2f86bf3f2c8068be519bd9dd) Kq
private theorem oji:opE 1923004 2079792 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xd0453bb994768bc0123e881a7ef0bf3d84eabd9e60c5e24f47e031f8681dffb389b80b1d9d574a307fe7c6c977fecddc4e4efb8a9eb9e5ff9eddcccf9d3648555bf1ea9dc837ea7a81cb3e74d47ac3f3c548d2c29fa9e6319d32333f3ed08e09729a967d87896ff4c8ccbb23dba7b42922ddf61def37e35131e173566eb8a0dc17ca76e2bb8d44c3e18f6e7c90817f5f29d8835) Kq
private theorem ojj:opE 2079792 2205506 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 9 0x335dd1413781239d6abf3dad21a741cd7743e3605a56ab1321d6b485af42fa9d0b0fdef1670d460cda8a1305ebea741a4190ed0d16172b6a283d3b71c05020ae70a502d00d85a420b97bc7013f837ee6f143756a66908212932584fa12d4a14c6ed8acda2204fcdc9613da3b350f0f3e11106888083574114f3084d3baadfa7e7a069ff1dd) Kq
private theorem ojk:opE 2205506 2345789 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb2194f74a06e94abf917d56c8f2cf2c865396658aa65ef138895b2390b9bf514d3c282dfbb46055c55c8d58dafd453107a9f04830ab95157232233c3ef4b537a061dc51ab586e48bb8c30fbd294b3a9bf42ff944db922ba2dbef349509c169187fd3e76d48a18aafbcd2142514b05614c32db5225227cdd3474ba3bc203e103c06c6887893374d18a546c1ebb0eb009b1a1e2b3) Kq
private theorem ojl:opE 2345789 2491365 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb09d5a49042e79c431c29438980f92c27564cee43d15db467050e25ca4cb12b58277d2c5e12b3be15b09642cec4ad5cad86724bf8627d16c255d81b9e5562aa4bccc170965f5a294a93ae795542fbb3163c85fa6168a4efcbb91553ea2b3ad25cb290659092d522e4554b3114f41044e9d1564247ac5be7b51ac06c76fbd6186b57e91010af9ed423dd46d023c766655fa405bf) Kq
private theorem ojm:opE 2491365 2645260 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xa49b65cac87be9d5c9b4a490a1742e926d92c7c75544fd09f7524282459a43563986f5f4dc18f4e74829fae9e90d58a08944fe799aef9520a7b2f5a3ad6169778d43353c6854729de90e8eb580b5a7c82c0d990791ca73978a3f55eee6017cb957b84645e9be2b28fd576cfbb3b5f39b932117a6b7e1b1035c75b30c51db22c7f44a99dc56c40d6d7c734ccb8547f4d12a63d7d) Kq
private theorem ojn:opE 2645260 2800830 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x9dff71517c956a43a611b376aaf2f677fdc0fd493f2c5c79dc0ddaa84ee98a36f2b470c2d67d5f1c364a9347e628db7ce523b7e0982e0cd92a0d5798396cb96797ee6141890350a7363e60e5ae0ce7d811d200d54d4298dc7a05f6a4a7794f5bf66f66342a537fe817da45a3ac9654d6bcb4d0a90e37a4f967e017f0371a9d2f832aa339be93e59b3d4fb8bfc258cd8caa895bd) Kq
private theorem ojo:opE 2800830 2852417 2 2:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 3 0x26f9dd3b04525a150ad1d4002b86409aa77365e3ed90041c81a012acc0866a9dc97aebb364fd77eac04aaf66f) Kq
private theorem ojp:opE 1310710 1623256 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 9 0x43c1466f0d5e42cda1e096a618c4d78f338bde9c6457bb67b91d4730b80f21cb1629a281970acbca5a826020b647ea2a0ce6a53c48e212d89cbe598ca0344c8bf88734b9fe5171117699d959788512f797a8ab65f561a2dcf053a510d502c89c3e2e0de7c2458e822a69a14bdece6949cc2953824acfea580b422f05c7a3b409b2f7609547b6) Kq
private theorem ojq:opE 1623256 1794951 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x1cee24d0bc01091c5b58a9268db1c33a93495f85994d4f22c3d2499b2d1e7526924ac3ba52382722a49335f984fa6523aa2a5ed948813f79306b3195f4ca45e001bea8dece77d260d52dabeecc88db70654e4ba24aab41a7f047f98904062d73cbaf0f8ad63344d2aff311f5f8cab630eeac2dac667ae821e2e3c71ec52b91b4c1db570cd855c47ac6fdf8d32631854586aa193ac1) Kq
private theorem ojr:opE 1794951 1892447 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 5 0x3753cb730b8b30f86acea2579ce05edd4f2cc16a9711a4d229495e72a7dbb534aec70bb20e3890042551c738ef0a7299c71f9fd9ad39dc946701afb9dc49e33b04a701cef2224d1b99ee) Kq
private theorem ojs:opE 1892447 2036449 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xd2f9387b0c4826d646cc98047c4b833cc4dd6d5e2adfd4a3761fd1ed84dcf31363ed9fdfdce0a9e27f47a76eb5ae4d47d566615fe86a35f81e6327d9073326d0b2532a1e7ae7d677ec17641cc8b16590aeaeacb0df59dc6f4db933130f54af9399d2c07c2764b8f6e4cc1a32f1e7ecb30cc9f09d693cdc4d2fa361a23d8a60a9c96a74fe537134bae1f7a640250cb8e5a9d0ff9) Kq
private theorem ojt:opE 2036449 2159688 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 9 0x2d50d068f9bc68f1f337ada620f447b543408d7b4f10b5cdd3069882ea7f064cfdd4a4ef648661d71a1a080f6c1933e7e8d855690a10906868136db0e1cf640d5c9b1950df7207201a75c3873c932607dbae6490681c7f9cd712d4ee5238c77e96ef5aa039fb3f4c4b53a986fb1d39a09b4b80e7e02d34be4e6643aba48c17f74e011f4d73) Kq
private theorem oju:opE 2159688 2299913 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xb02d4c15411f6437d73bc5508c6022c0b52c8bd6cb6942dbb255422e595b0bf4a3346cbf58c9eba26d88acc86c2fd24ebfc007d4c42c89b62280aeb0b348406c13b591ae4326ca8938eac2cd1c974b2bc544115cdb2a21492be054606f6e8b349601b26ba876ba6f81513b852ceb6f9776bdaea1a141be6b43d2f932905ddc6416a8859e62f9ad0aed2a7fe8932b33daa212df0) Kq
private theorem ojv:opE 2299913 2445208 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xa40f56e881e5fef29fab15a6953e5e903d5745e0bf46470038169a516d6ac4354b6ed2dde4fae0ab596937852b10d4e86a0bd3c63c156965a4a553ad6f5289af632ddacc12758491b246b5bd45d3ef7ecbc35e1f1612433d0ad37505f6c294f4c0bfba5728fec3ab4dd3d320b6ebe2b805555ca3c24da6134e39cc0da85b8628e5648e262e984d34a155e2f6cceeef9592350ca) Kq
private theorem ojy:opE 2445208 2592200 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x942761ccccf9b3bc4f1394749e371e509d82658dbaa047073791d274eee97075f6382ea0a53dc3f34629c40525c1d78cade158030f534518a6d13b9e575cfeadbc62c248a4d44c9a4986795d6fbef3c86ba64858513265a839d235ae18ce3b8cbc2833442988a96748d67534603b878eef6d10a5eac7a0cb58d5193ed2795f4825a896cba6832d5f7b6c77e789497716a258140) Kq
private theorem ojz:opE 2592200 2740018 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x87d56cc49da9aa148eb3234ea73cc61f55ae5bd481e84cfb084d3a991548b2b6a68d5dbf4c73423533ea54dda2cada4f6c396348c9e4f8cfa9159993516810cbe69a9c8c2f332aa35eee4d459c1e03f14fda9a4b0caa8a0bd9d65660c8cd4d273031a8496a1a6fe759593f588a87ad149e2925a832c1937f63eba145dca47e78c4849fef0e4dfd8b765ccccd340a9852127c4c5) Kq
private theorem ojA:opE 2740018 2852417 3 3:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 7 0x2271dd3bd6dba672c4c954002b8640884373b3f91f3d5463deb00aad02ae210dca7910066a5471c0002ab03a987bd71865020982adf024376ab1a9e1ef5c158574c75b68c2c4ddaa88ca87c36f2306a5ca5fccc7f362a92bb21f0db7d3006d9e66279c0d8aa0d0f) Kq
private theorem ojB:opE 1310710 1622748 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 9 0x487e466cb21bedefae554ea598c2db96278be2c188d129a9b30d4430ba69334d16605a395f5ea165fa80604d1a766e2a8d1a36a901f98cd894bec10d128c4fd4f8fdef79f345310979489a98f88d056598ac3e821261a2e38bd693f0e89ccafd84775e89c2459f096f12616f8d5e5e01c2a6f3824aedf663494245c06646e1964ba357955bbe) Kq
private theorem ojC:opE 1622748 1795818 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x1d74a4d32524787b3a0a39250db374bae9496b9d387cad10311e4a1b367079229261d41cb9e08de74c8e360becf24523f4caf70cdab85fb91c6b6b7def9e465c8aeb372d7f7ff5a4d57e43df3c89c3527f066538f8ab49a897b7f1390d861190e9d1cdd756534c65b03231fffc13c74c0fbf24abe682e8218ee3c2462d9df6dda793564cd3c8c592c6f82887a6b6247986a9193536) Kq
private theorem ojD:opE 1795818 1879581 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 6 0xd62b2cd91497ba0cc602595072b87358acaf32f8cf2568c366e541c7794da9b2ac15b29184e2ffc294271042f6a6ca6dae3e901d9ac7c2509c0a83e13528ab99bbee9e90a229386f4feb84d49e8cec2710b33e0aa4e1b9d72) Kq
private theorem ojE:opE 1879581 2003548 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xc277360ab686da0f238937e47a496f09dcd42a6a002910ff141f91e5d84bf7b340a111590b455d307d678a2b2fdeccc2c4cceb16fbc665f59df3d5c9ff320a9cdb40badb5e17ca76fbf727fcc4a4e49a20883a0a1f29d9005cddd304f0e8bb2b48703296c7584333774be00fadf41938604a5b1d374cd2bf2eaffd78ac5a14e4396274362f4afcb716f5b321f9668c6589cddd4) Kq
private theorem ojF:opE 2003548 2136762 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0xa40b3ff73b416ed41d9a9688826ae6902cfc016bb027ae43b69a2206786af013e15c1fa13c8ed11681a80d14ebc04f4ce8ea6edd00a9fa06a006d0b0e13c519b8174128d8cf8127f6536c384ed4720280ea871d8e049fa54ab5573a4f7090202f4f6718047dc51ad55ce544dfb8bafe05aae011f3d43be3d384fceb80e3f38c287f87c24fef8f4dcbb358c224ee165dfe1ecdcd) Kq
private theorem ojG:opE 2136762 2280525 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x99254ab44e45009d6c59d6d88b3132649526ec509bd5d3e8869b62299e79a5748c0f1932381809586cc899e06695d1e9a42a1f6979562db3222de8a4834688b3b5b6fab54466bc87d13e920d15be082e0e29a426daf21bab6a4934454e29fcbc782d3c6aa860476924d0cf38e3cea88cd1adaaa14784a30342245f6ca36d66ff169c8437ae8c0d0437ab4b753b4dd55a720d452) Kq
private theorem ojH:opE 2280525 2422440 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x90c7553424ca377f9f72859893da9e431d5079f0c3f52719c3d6624bdf58d895306e16958e44fb4a58692150e362547c9ac6be5f8733c961a44c91926f50dd0b7d48fdf79b2574904f7e49bd3f247e045c7ca451d5d23db2d95814eb59c1e5240d524a5688e89ee5605368fc91940187016d5a2369c998174c9160c46be1524215548cc45e605d2e7d50091db3f75755522feb2) Kq
private theorem ojI:opE 2422440 2569728 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x7b4d6020b6643750793124649cd7fded357bba959ff98e8d5891926f7377f835dbb479bb0c25f1624549ae1bdfe0d722c715787ca7c55d152679a77dcf5b5a59b6acbcf17eb43e98eb7df73d6932c16f536fcbdf90fa603118709593f55b04747d195e42e972d0a1c25614511ea288f5d0850ba599a787c1576512fbb83ae3b525a895a02e1f055938f1c24d0b780b96a252f59) Kq
private theorem ojJ:opE 2569728 2721406 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 10 0x37f7b5b1972a13bd390151a3530cfbbfbda8df5ab1dab30b2d0d1a948b1efeed21584ff3f7d6e3846654857277f767e0ab6442d6008ee332a33463cbcb35b217d277fcef5718f511e97e5e596b7f1e4bf677ec0cc7a8585cfbf2c951928471cb9d16c915410b6fdf9639ac042bbad8ad8348a9fa9fbd2ab144db56ca83babc223c4f671fe95585591e4566b20fd651e2774c7) Kq
private theorem ojK:opE 2721406 2852417 4 4:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 8 0xdfb6e9e3bc3cb9084a41a0015c3206e35733b93928562c5789000ac976775eb91b82e3a0b4f1af79bb55d3abbaf5c4acb11538fb7f5b4ddaab3c2dd8ae03f90624ebcd83086d553ed7eec56ef0b0737716b658736aa8ff8f7adb6dfff2a6a90686981ab54042dbd6db248afe5fa77d0f38d5a9c44a) Kq
private theorem ojL:opE 1310710 1672772 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x248e63adf337131da09f9155ccc321ca0bc6dc1164ff134877bea6991db7a6088cb60fdcbd48b5ef5d47316a575e2717a6ac9d407fa8546a806160f2ccce2c7e1071d6d804433500c06f1db60454f5efd93dffbb02f0f97d7d0bd3f89ea44f80cea2ceb3e1b2f1f6f91cf1194bd7af44a0641fc2a5c716f7b0a1d294cbc596b0484d838b4145f111c2b0f37cfafc988ad34415b576) Kq
private theorem ojM:opE 1672772 1792382 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x1b18a4cbe117bd46d54d8b264dacbebbd9c95c811ed2ceb76dce481b294077b39251d3809a7d2c4ccc9035fcc0e8b123d6d0a215e068db39126b4dfdd1624663d611c792ccfb7224d58993ce848a3f8aac917309e56b31a8ee4817e909cc01ea1e77b9f5d6134949302fd205872a4c8f5f0b01ac26872320eda3eeb31740e224c897570cf767c1db479d77d09a7e627386ae19ba89) Kq
private theorem ojN:opE 1792382 1912393 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 9 0x2c0fcbd6293988e0b5b26a591d2e48b03f2e6e6d66c1545804c96473fb36d714b6099657c38b4a33a561ccf51b5c52c7851cb686c89233958726436f90cadb357b7a93ff693a511c62c9be432a62c369a167aefe294470b2173de4a5603e8aba10c7eba4e9bf641cf7928504cca8c46d5e3193a6efff763149d1f3d19af306694a4c9b89b9) Kq
private theorem ojQ:opE 1912393 2036742 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x92ad3889d7d22e8c0588c7f47c50164ab4dddbad5ca0c943f55fd1edbb097cd3662efaeb2a1af0b07e67a8d6a5f34d5461eb4cc32cb5fdf99e6b059f85343f5bfe9288c2f077d678cabe7e14cd35c40183116cb19f59e009ca42f325b3ad9aaa89e8c97c8773a2290bcc6148d146125f07e1f21da205aa1530ba796b47e6f6d9296875d606a854c026bc11a153675965a1d51e5) Kq
private theorem ojR:opE 2036742 2165693 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 15 0 10 0x7ba1421d35844690ae292698842ef1ee850453cc9836451aa79a620d527808f400ce5caa8b019fd5688827a46023cfc8c2ec68f257ba11a2206e0c846b3e3b17c4e449a1ef06b280f61e11acf5af27e6c73ed9c91aca0126687eb3c9b66f4d435a78c08127f9d161faceea23f5ab6b2221ca049fb5fb8ca73ab3b22382b1e96178047e12c2329ce67cffa58f4fa8742011f4c5b) Kq
private theorem ojS:opE 2165693 2298440 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 10 0x35f4a60077d694755528caa746248fafa52c6bd72d2766a90ed53a2e285dc6a94713158adde28c32dad159616e35494d75b564c7f053f6d68a0c038c4a430117940137fc3d36444a67bc6251d509b97ebc057d61b2221ca8e9168c8d0186f23ec8766d710f309748b453bf97288c9599a96b886bdf7ba6a2181bc18ce1f1da5b5442f1cfdd350c9c82c9ff46cde89aa214252) Kq
private theorem ojT:opE 2298440 2445868 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 10 0x2eb0ab7d7e7ffab6347a1ad24aa457758557dac96a356882d5d69251d48bdf6a9e1947ba41885bd6b2927432defb53c9027d0eac57a3959492afd30a0a94f6f751573fa7a22c148df05850545e2ede7bd2369a5960a43311cd16a0a23a5d57e94aa3eae11fb4fe68b4f2bfab190384ffe35708ee8bb4a3a70381d23b2f5ba93aaf46fb79a51d340eeb43a4f5e42e557a34802) Kq
private theorem ojU:opE 2445868 2591410 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 10 0x29c5b0e0fb92987e8b9812394f15634e2d827d9daa004436ca91ca74f32a8f6bef52b51ff78182b88c1389d9d47b5e58f86f33c1b1e8b4609b60d2b2bae9b06ab153f15a3e2274d396b595d7057fd4e1a6df29a113a66136b476b5eb381881b8e9122879312dbda3b59f6f12ea412f88fa43c97c352de8ac7cb5fc3c4ed00b7a264b77e36f455febfb9f9f18d337d1325870e) Kq
private theorem ojV:opE 2591410 2738481 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 10 0x262db6555b2852bfc969a9a7539261316dae36f156e7e9b97a4d3a98ea09acad4df77f503a6f65c86794aa07cd65695394a828cec9f8933ca465fe74ab41c132b731a9b84019551bddd3a559c75be4244633199ccaa8a45e9f86cc248656cb333c0d6921434e6cfc365101ed8973077f69490a0d6fa84fb206c20fdf649d7fea4250035f427d8ba563c4fd4b0e3b92127c630) Kq
private theorem ojW:opE 2738481 2852417 5 5:=
 shortAgreeF (xs:=hWN 360990 4819 69 14 0 7 0x45e374f3447bd822bc3e7000ae190233ab99f1896f17c27df69ba563d5319d5c8d19e308353161e4dd2ae90e8e26e255d30ec3f02782e6e5559b94713700aeb941c17dd24a372a9e38a3f6b77490ba92f0fcc919b0547ca31fb5b72aa5384ea5fe98cd82a03c1) Kq
private theorem ojX:opE 1310710 1715887 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 17 0 10 0x574fc828ab53bceffc7e62ac1a2eae574fc7efab7b12ee592426ac1a001b5a00c7b55c375d4b93ca2ea919d1885a00c7747b091f36dc86c2a9199c4e5d9ac73221cc5865fd5feaa519671361c6c6af50f52c6969dcfaa318fc9e6633462d1878a0ac203b32a098922969eac5ba18132152dc69c29f983388715e455e2859b1cb2f30cb0b97e7d4888844d6f14e659bc3d58f079782e4) Kq
private theorem ojY:opE 1715887 1733771 6 6:=
 shortAgreeF (xs:=[⟨327343,6199,1733770,334453630783602321205,4⟩]) Kq
private theorem ojZ:opE 1733771 1841632 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 16 0 10 0x65418baebd3002f4cb280e0cef8000ca40fe4e89bdf36a4e501be37b000193fd2ef6c4be4e412c98375a2c000327104961f55fea3a09306df2f420fe4c4bf73a81603b76f244da631841fc955abd058828e0272489b216995e0923c09190a5de3e2ec8735ecdd2bc123d2d2166393a6c7f90e6b50300012468e955d5b12ed1315a0d58d5000248abd93b2be414529ab41a931a) Kq
private theorem oj0:opE 1841632 1957147 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0xcca8ff8de811c56cd5f29ddd1acc724c9d67fbb10ba1f29daf8ecc3b9fa791c108a1c1ef1d8202cc0fe69dcb06adfa61ef1d5d92cbe4731c217dd3840e599d3922cbb127f5908904232e599d0f7dcb7d864f36d65c231e569ce5d8cb42f380ae0efb1a6a569cb640cb084feef906a059f2539c86a8cac5ca510f9e35f3e6539c5044) Kq
private theorem oj1:opE 1957147 2094058 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0xcf36e7e300cc313876051ff3e9cef8bbf2c49b8caa92051fc179ceba30787dea77efa6019f8f09ce7c60ee7737a08e66019f5c99ce3e1e264cd32bacb5fe1f2a29cdf7cfcfa2b215847dfe1ef084cdb126179fda153045fa1eb6dfcd6b1d1d7848614879fa1e7d3acd24ee00d8bb603bf5f61e4395cce7189ee4e21b7ed5f61e1058) Kq
private theorem oj2:opE 2094058 2227865 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0xd1b00e660fb686d41daf21fe98d16bc4ff5200e7d771af21c6bed12741d484a52ce449ab218ee3d0e35e36ab23172dd5ab215709d09f28f7cdcc11675da7211f2ed05baa75e7e84f9959a720e754d017e9e939157dbe01a320af79cfdc35a66b066c5071a3207dd3cfa06ded563fa287119f204c2dcf6b6dfb5b0db58cb59f20200b) Kq
private theorem oj3:opE 2227865 2362804 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0xd4308b549aa49cbcfd5d240db3d3edd3684e56ba4e115d23d6b9d3ab08bab0cef079fd59239fbed368b45b7ff93d7edd592368c4d326592cbf9ce636b954a331c9d2eb8a60ea18bac84154a300ead2b2c4d503040d4b71b6a2d00bd2766a1d684059a9f5b6a29f2cd239b595156ff49d19b3226e4dd1f5054c4d4c21f3bdb3223673) Kq
private theorem oj4:opE 2362804 2505303 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0xd6d67bcb5bcec3681d0fa63a56d6952283bf932d2bbd0fa60438d654041baf7e7f63e10d25ce1ad612fab6883bb6387d0d2597fcd5d25616bfdd83ca2169a561ded58fd3314f853b489d69a52bc0d54ca339f3c380096965a4f5a2d50a593e674c70109d65a4bf84d4c799ff198c6f41ad61a48966d47c309a97dce5efad61a44b8d) Kq
private theorem oj5:opE 2505303 2653364 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 1 0 10 0x5997b3682000926360c7a87cb35957d902c1d60a14c4c7a8476e5917bfd6d9639ca61121a8122958d660cf9de50dccad21a7dce4d89445c5217b54f7411da7a79fd849a7d17602f6c5fd1da76abed7fead5e84e7f663d519272ddcd7b4a878cdb7f019c11926f0fbd76a226d655ae012f11426b419d720640c1ca074efa514267738) Kq
private theorem oj6:opE 2653364 2806779 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 0 0 10 0x2e3976c881d496f9d66ed569fd5c292bb42078519d0cddaa980db7bde6ccc4ee7f6d09b254b83f6e5679846731d15a5364a880cada5ebcb3a8f48a9066a54f2225b02c43d7d6d543cbcd4a9a857b57333aa01271201d1a052d8d369c3bea0f8c424a02340a4c1f2d141ce7d5652a290465d47a4759dff6fcc8f3e8c148cba8b8a1) Kq
private theorem oj7:opE 2806779 2852417 6 6:=
 shortAgreeF (xs:=hWN 360990 4819 69 0 0 2 0x2e9e6fc15739bc0d2a0015c3205cb972a01df77c3f7401ab1281) Kq
theorem opL:oiP 560 10 6:=⟨361000,139815,2014380,4819,116088221739577251935739,oiR,(((((ojd.join oje).join (ojw.join ojx)).join ((ojO.join ojP).join ((oj8.join oj9).join (okb.join okc)))).stack ((((okd.join oke).join (okf.join oki)).join ((okj.join okk).join ((okl.join okm).join (okn.join oko)))).stack ((ojf.join ((ojg.join ojh).join (oji.join ojj))).join ((ojk.join ojl).join ((ojm.join ojn).join ojo))))).stack ((((ojp.join ((ojq.join ojr).join (ojs.join ojt))).join ((oju.join ojv).join ((ojy.join ojz).join ojA))).stack ((ojB.join ((ojC.join ojD).join (ojE.join ojF))).join ((ojG.join ojH).join ((ojI.join ojJ).join ojK)))).stack (((ojL.join ((ojM.join ojN).join (ojQ.join ojR))).join ((ojS.join ojT).join ((ojU.join ojV).join ojW))).stack (((ojX.join ojY).join ((ojZ.join oj0).join (oj1.join oj2))).join ((oj3.join oj4).join ((oj5.join oj6).join oj7))))))⟩
end
section
private def opp:List Node:=hWO 200 0 10 19 64 1 14211307 0x7086ac8f7bc5647b96b723575e2644161464b5f5ce47555da5a2a80600e92eec8f3cb0644525e001a30672d646bbc8dda95b229d3dccac178b91dea09c8ae4aae47694032346e1a64b476464aaa1b645093765a20ac400cfc55c8e65e0e463bb1000750fd2d46241c8d432bb2468b34c97da1991bad0fc88b39719456e14c92a12864945733249d109924ba88c9245e6649171832485879923fb6cc91e624650e5ec3246c9d99233190c917ed0648b248324528319225e94c91144c6487c89324378b994183f8c90a6366481f71324000019200000c9000006480000324dad71926c430c8 (hWO 200 95175 12 21 40 38104 25605498 0x4aad6e27e54d7d13f29fb689e94e5344fca5c7627e51e3113d28af189f9421e44fc9ebca27a4eac713f26d2789f93119c4f496b3227e4a11913f2436489e91cc2c4fc8b23a27e438cf13d20f2d89f8ff3d44fc7a8ba27a3b08513f1c25189f8d410c4f463dfe27e2e3f513f14f3589e8965b44fc40fb627e1a89313d0a2d689f8346b44f9d85f0facbb8826460000000022dd612d9707bcc8c5aec63221687f0ca ([]))
private theorem oiT:oiO 560 12 6 298000 120333 2050953 3570 66418940848104739647689:=by
 have hp:opk 560 12 6 298000 120333 2050953 3570 0 14211031 opp=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opF:=hQb 560 12 6 298000 120333 120333 120333 6 6 2050953 3570 66418940848104739647689
private theorem olb:opF 1572852 2237921 0 0:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x3631d2e363666443aee544e2444bc1b0428dea7e1598e6880226a213e0ad63f427f6fb1a301bc2955f502b1a738c9ee73a27be3941c3eae07db97b9cd4e4d308237d9ec1e95633d0d11cfbe697cf27a0b089c917099d9eb2e1e53019b7398280a9939814e5b6e7baa9566f138f4bfd2327bf06eb79fc644991145ed8e1c2704eaf3584c5df463ffaff21b3d4dba434f19885b) Kq
private theorem olq:opF 2237921 2779489 0 0:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x2bdedd577dbb0b00c5c7536954d2c15ef6e592e8814e9a1ca1db4a9e6f8b577702e70baa8957294ed5d4b24859edb5dbb526df11d08f07daa1f2eac94d9c40d0a9a5c5c4e8bde4f29c97f82c4e1e6caf9a17bcf5e7a6ad0ec9215df4f87c75b6acd7d1992e29c665caca5b3a6645489d288bc93758b2c6d52cf150a8696ec5d44e47eb19b06ea06aa9aa703f128de77a30db6) Kq
private theorem olr:opF 2779489 2837911 0 0:=
 shortAgreeF (xs:=[⟨291215,4456,2837910,217880305484131669532,21874⟩]) Kq
private theorem ols:opF 2837911 3208969 0 0:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 9 0x13f7b2c06bd8e5cc9e2db00030f708989b937662d6bc38af668a5182d91cc4dc867dac10ba75dc65528bf57566166388bb3e8384c560f2835ea10d43cb126a56a5422db1ae5862e4fcaa1e586a3626775fd3dd08c316e7b64fdec2049f1ffbb6d517f5f4b53c3a8f95fbb0c50b1042f32c2ea589ca547caf8ce85a401446b16d752bcdf4) Kq
private theorem olu:opF 1572852 2179937 1 1:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 10 0x6432a38e04bd098190adc9a4850d81ad1a85a8991348137387ebea0659971bd9f6b81cdc390022e4ae27e81d9c4d674bb1a661d6221f7ab41ebf2974b59b0595ff20e4e687ac22777771e20e64c9c21f8377346df039d299e763696cdc08b1f5ee3fd2bfc70e52dfbc251acc2fe073f7a53af89b48f88367928b41fcedce30c2ad566a22d618b23de3f59075fcf3b874e995516) Kq
private theorem olv:opF 2179937 2714523 1 1:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x27f05c1731a7817d4cb6035752d735572ed7350b2565de2fd35f6287602ab97692777b08c60c557cfb13fd9b56b1b35637a4e9e66eb097b89e01aae5d5872d6864d9576b1a3cc4d15a5710abb2afd20427f359da34a5b083b8095934b58bb9588d11516d26b1a6322aa1ea802755628f0a8968f72d741353fc84acfcb9a48a24e945fddda46696fc73f7b1c6be4b66fa22127) Kq
private theorem olw:opF 2714523 2777395 1 1:=
 shortAgreeF (xs:=[⟨289480,4442,2777394,215154655619798670994,20735⟩]) Kq
private theorem olx:opF 2777395 3208969 1 1:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 8 0x94479609794060b52724200187b844967c950bb48cc54e7308522c0c40a466e35d0bb9f073b4c02a805e5a5537c71179328e9a722597d852e37929d7d83c8c05e94e7cd4e6be56a0fd4b8bbf741d8b550e65ec15d0b1318a865de8b07344cf2e2e3db7756ad95432eef6ee537b3231e53dbbaadbfe) Kq
private theorem oly:opF 1572852 2162770 2 2:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 10 0x68b4a2e5e6c89444d137e99a840145aace83ca16bbe28e751c6bca0363970da9ee9a9af23014d654ae07db085ca4e7277a5ecf681b51d6b01e852a75169aa65ad2f5f360979c2276df71ddfe633b9ea29ab060417039d015d7e1b9660aa77d0ecd306ebfc703825e9e251055105b9495edcaf69b35be8756928da49d9c284214ed506a22d62f463dedf8de0d741a4c74f995516) Kq
private theorem olz:opF 2162770 2680120 2 2:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x28cfdb6e8b1d95bc5f26734f51ca6f5276d2d892bd98cd4739df2a808eba93b66ec1ea72a4fa0dbef953c584d795b2326f147757323d67a89c349abfbd7ff03fcc374c666b3c64c5ab5774eb73551881ae56792e30a54d8eb70f5724d8586f38c2f05155236e15fefa95c9650ab832ce3b8968e37db2f453b61bb9b3946519ace9458e0f8e16949baca5ed282d1ee6ea1e3ac) Kq
private theorem olA:opF 2680120 2743565 2 2:=
 shortAgreeF (xs:=[⟨288496,4433,2743564,213647580912529223029,20026⟩]) Kq
private theorem olB:opF 2743565 3208969 2 2:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 9 0x115872c1b88b3c31b0f3140030f70884699508c31b1d7d90ac4a61853abc3abc7fea523cc2acbc19510beb02a32062c509bb184ac27c12765d686b24630c87f1c19bc00554180adbc608f9b814e00a8233c6db4ebc566245cb82be3372dd9c368422b5beaf32da5c15e7ed8503b06232ef2df56a1993b46ef21eebcb1c476d01b7aad4e1) Kq
private theorem olC:opF 1572852 2156472 3 3:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 10 0x64f5a2aba85fc97549ce7994839edda31282c78cf14e8dfc2c6bb201bf56aa49ea6b547686fec919ad47d40cdc76e71579fd18b005075aae1e675574f39a58476ee200543ddc1a766159f282610471f85e5cd94a7009cc957827495e5a995cc82d083abe86f731620364f84026b99ac1c8bb569b0a7c8e00922cc7c0bf9134e44d4c6989065d723de838d6091dceccf4b995516) Kq
private theorem olc:opF 2156472 2671766 3 3:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x24fedb4f54e96ccfe3bca3f051892b2afad1607596e7997b2e9f0a7e2f1a049642f42b188419da64f49380a6d12bafefab181bd09e58f8c0987ea6895d7664956ef5783142c604b5daf598ab6a477cff7003d1ca2fa53e05aa0756d2b2450f929343114922e30da83a92ee826e1d2758768868deaf6f11d39db2cf35a6af8d84e5456457844e93c158885c65a81466da1ccf1) Kq
private theorem ole:opF 2671766 2736750 3 3:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 2 0x243b5c87046dccac4614e35c5384db21dadf3a2e3592c4ba019ae294381) Kq
private theorem olf:opF 2736750 3208969 3 3:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x1dfce5849c90ccd7f8c7480061ee10f81b27d2f9bd162ea6d154ab06f2678498f3edc2871828e976a157c2f13e7cc526d874cda8af39d4e6ba3009f3e61f71fea6e12065202735c1e24fa930ade5b97ed17d17257ead922285e380707c142b6928b80bb564c21440bbdc210e9047dcf8e05c2ae798a358ddcb10092adb451d8b6d55808b1ac6e94f5dcba205d067db6aa4159) Kq
private theorem olg:opF 1572852 2134754 4 4:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 10 0x6032a1da88d53cf4eb518990824b858f22809c202a1e2f8c5bab89fe48d69609e2855ff9ae936aaaac87c7545c3ce6f99deb18b68e86aaab9e399e77289a24e127444c7ec6dc14760dd5f8026139ee6302e8977db001ccd4c874c963983d741a0d37e9be86ff476484e50a8d3cda45ead4fef39b2cee9e7692ae3dbfc1787628ed466a561ac2ea3fd6e0c990650b4c34a99885b) Kq
private theorem olh:opF 2134754 2673809 4 4:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x1e61db52d175d38275534b52519920fde6d5f4d5681d9c39d71f42853e7876b66acda1cf81ab8240f6d3beb345d9b0e8dac966dfea9407929a21023f7d76710207d648f26bc644b5caf2e52b277da500cf30dcd22c24d46e9e6354e88031d532b4ef51291fd42d1eda85c98fc5745620529da8c8272b955315626bb826cf3c24df448d676a868ffec63c35bb4291a69a16cca) Kq
private theorem oli:opF 2673809 2704697 4 4:=
 shortAgreeF (xs:=[⟨287329,4420,2704696,211939940506607393828,15555⟩]) Kq
private theorem olj:opF 2704697 3208969 4 4:=
 shortAgreeF (xs:=hWN 297988 3570 68 14 0 9 0xb9e32d585c559d4237de94e30f708bb5323417b013f3e7b7e1462ffc99bb531de0a01e195129309462f74dcc4bf1875e9f764cec5b053daeed1ecbf30f274da0197952045822dfbcdd7ab057586748886060d17aad0a7cde5afbe2c629407b4967171ac192be1eef28eefe10153a2e5db9ab27daeb1ee8e01866c521c4fadb22a3689) Kq
private theorem olk:opF 1572852 2147679 5 5:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 10 0x4f70a25d109bd3170eeeb98c8315795fde823378792c9e3c71eb7200a975c949e6a3ae5153f3da9dad27cd485d5c6711fdb6cde8a016feac1e5fab77889a7708a406ef5fa59c147687b233f262f8a4ef12b6377e6ff9cf9429b2d96cd9ea351ae7f48bbe470e1feb06e526b5b400aeaaac5af29b5c32c1179306b22c6d909345fd386aefeba632417ca5b9c6fbf574b4699bba0) Kq
private theorem oll:opF 2147679 2714574 5 5:=
 shortAgreeF (xs:=hWN 297988 3570 68 15 0 10 0x14dadc1b4bfa05c07c26535552d79aae1ed7e2dfc72372194e5f5a8831e5b99674523cbe7ee71d7ef6d3cd37b10fb153870a291ceac5c7989ac701a08578ad6b8175796b814684b9222dc3ab404e4fa5a0de9c7a2d24fa3c760d554fc58796c0565ab12d206ed3e6aa8a627f89e0137eb59de8ceeee22c5343cb61e3c6e75a5ce244d33921ca91bea4da5ed95d9c26b21977d) Kq
private theorem olm:opF 2714574 3208969 5 5:=
 shortAgreeF (xs:=hWN 297988 3570 68 14 0 10 0x74432d57e3489cc326b894ab0f7087c5723ab8248ac07902b946b006b97f7719f13dd39e08aedcd3e2f12557f7714e201acc013b1e313e2e917f838b10040e37a5ebd033182ae10a98b5306cce2accefed45e17b2d2b9e8b53019dbefd79a0457657b2ca8bc917efc67527a30e1262d5722c25da9636f36f5f01e6a9a6b51ba2b3d2b9b92ea17aebc5d4e3bd51b22a547c) Kq
private theorem oln:opF 1572852 2194899 6 6:=
 shortAgreeF (xs:=hWN 297988 3570 68 16 0 9 0xa90c1e79ce1f03388269217dd20002a220807be08fea61a98a82b0f400128142c2fde9d2998feb89ff1f100049e3019f6d92eeb996ac87c741dd9f27040e3d1a94ca702aaa1e481da58e9a61c2976bf33d858c00767722cf526356fb8e526ee57aafb1d0660cefa96c62f0f5bde60276bd670f2036af652356b6b033a0608b409b55c9) Kq
private theorem olo:opF 2194899 2706691 6 6:=
 shortAgreeF (xs:=hWN 297988 3570 68 2 0 10 0x2dfa4302d9d6b5d7eda9a94d022d6ad1bcf740513879f4a864eb2cd5e42b1f8df52271eca77cd42c42a6027383e19f21e52694bd2bf9ff9956bb7d160de52620b2abb338044de90ab3ca3325aca6ab2eb4cc672cac974e2c24de58aa98ff3921f66eee3624a3f291aa187fcf94c34a195676a320fca991835e347e2086166fa24f67) Kq
private theorem olp:opF 2706691 2766106 6 6:=
 shortAgreeF (xs:=[⟨289104,4436,2766105,214686160713330524062,0⟩]) Kq
private theorem olt:opF 2766106 3208969 6 6:=
 shortAgreeF (xs:=hWN 297988 3570 68 0 0 10 0xcb0bbcc25d5f50599000c3dc232c2b8d270c53840514d30d9d4c8b33002d81dfe21a516bfc37b18954d1fd99f740a93d2eefdac4e2baa02b90ed3f44f4b9bd630ea5929c622a87d5981adeed6c15e82b75e417e5ae5e6b42983004f96c679d101cbd79ac87d4bec7a60c13cc0d6f35c4b0151ef22582a4f1fcd45a9b92b1d30) Kq
theorem opN:oiP 560 12 6:=⟨298000,120333,2050953,3570,66418940848104739647689,oiT,(((olb.join ((olq.join olr).join ols)).stack ((olu.join ((olv.join olw).join olx)).stack (oly.join ((olz.join olA).join olB)))).stack (((olC.join ((olc.join ole).join olf)).stack (olg.join ((olh.join oli).join olj))).stack ((olk.join (oll.join olm)).stack (oln.join ((olo.join olp).join olt)))))⟩
end
section
private def opo:List Node:=hWO 1 0 10 19 64 1 14520481 0x2ae2663201cd4aba7567e2a765d8d94e3b31f386bfc59626be22808a62cfea6c7311d97c4e8522544ce34c75e83cf8ae32cfc2005e400b4aeff158114f89147b31accbba55a6365f140787c687f8298f363bfe29518ff10e88c319c749639101d3e24e27329996fd639e697fc4e3d63e22b6e8c71500d634a2adb1a4e9f18d25ee2c692382630005c800463658d21a9cc6901996347ade31a3a6e18d1bb1ac68d13e634626631a2e0d98d157d6c709ea563448acb1800164001094cc68777e6343520b1a173b18d09f08c682a85634000031a000018d00000c680000634d920b1a6b7018c (hWO 1 453 12 21 44 34831 24286974 0x4fc1125527d6db2a93e42a9539f06c4aa4f63b254e7a9c32a93cc2d9539e3a3caa4ef69e54e76f792a93ad029539d2ef4aa4e674a54e722692a93838c9539bc924aa4da61654e6b9d32a934add95399dc34aa4c99d654e627632a92fad0953971dc4aa4b17f254e552ad2a92875195492fc14a9c8dd0a55240c212a71d2eb9548ca9e4a9a2cb312a8e63f87c616b360c52db0098e1c5480f8886cc84a62ce5718e37b879f11b9afcf88000000006d57e3e2 ([]))
private theorem oiS:oiO 560 11 6 298000 119426 2051339 4104 63654918557086475790183:=by
 have hp:opk 560 11 6 298000 119426 2051339 4104 0 14520205 opo=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev opG:=hQb 560 11 6 298000 119426 119426 119426 6 6 2051339 4104 63654918557086475790183
private theorem okp:opG 1441781 1945367 0 0:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 9 0x1baea60b19c30131e20f25f31daf166c4796b70945e95d9f2ba7bc746b8db3b6531f6a400b2d13e91e99c5549729592db516fec7c891427906e3ebdd90244cef3aba6f5d65aa419ae00973948fab4f7c0246d283d8f4690f9dd57a3687796cb1f08c86a379973ba800d8b996eb453c6f443d8cc628e36014228b6bd766cadc358294980c26) Kq
private theorem okq:opG 1945367 2445567 0 0:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x2fda5587d310382ed5560a374aa1fd84eea4540399d5d6e61b517248710b4854e469e969840e32c68891de916084a538b5570f2bcc17658a8bccd32ebd1b8d52360a9ee7eeaba447f6b856a85d1a6daa34e8fc7957217291cdf33eef359461103e956a85052b6e61f9dbb68b00ec578c5d6987fbc533dfcdf8632d18046317d3423e717797a267b1ee86125796c199a9e6855) Kq
private theorem okS:opG 2445567 2841700 0 0:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x28d0dd03b2a36dddc91308c056b8c75566e3dc8397fef8ad918a62aec94a6116e0901965f84404c84fd512e7d308b5eb96404cea00cb027ea6d0eaaa35a67f22522cb75dd112e5285496e6acb975e7906349f328e2a878b6b7b761d27fde738dc499e6e53d7645a23aef289bc4f2cc22253569b936ad8fd67fc3985b2e4a27319f4c35d96c7eb023801bb32ae27e0cfa5b5f5) Kq
private theorem okT:opG 2841700 2986130 0 0:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 4 0x9c5d7f03a25fc1a7cc8743696c848ce2ebe64a079544f342541b4b478c2800dea1e9a9d3fd4c84f0ca59579d4686ec6688256cdeed95c602bcc31) Kq
private theorem okU:opG 2986130 3030693 0 0:=
 shortAgreeF (xs:=[⟨289958,4104,3030692,222665757675818655217,20191⟩]) Kq
private theorem okV:opG 1441781 1923081 1 1:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 9 0x1b30e5d4debaf54927e289f01d58086be395939a8431e5ac3387ac7296fdb55e4e608b4c82b78c42de51bd9fe71c691d81cf895f0de3b97866c9381db3241da433bb9da57c5e3e9a93fb76878ed660f7541f695748e867b98dfe5633eafe050343daf4a3599312383968b26738f922eabe468c461cf8e11ee27da9b8aeb5c6db629317f5b8) Kq
private theorem okW:opG 1923081 2374418 1 1:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x2c90d42f5015c833bac8ea31487623703e9d42467bfed7b81a910a3cf18bac34b0535f4ee673cbecb1918792610da39d349009810bb3a56c893cc3232d0de87502be4385be2b2431e7994f27f86944abdf8331a95120cf48c9e13c8b02790d3818830d390125469d19c960196eaef845da6827de8233804d588ab89d40ff55933a3d6e1194ba6342c3966dfa66d9d959df408) Kq
private theorem okX:opG 2374418 2402059 1 1:=
 shortAgreeF (xs:=[⟨283190,4665,2402058,195320044374097574401,22817⟩]) Kq
private theorem okY:opG 2402059 2923080 1 1:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x268fde8d1778f2fdbb0400c859348f369eec50b4e5cf19a52c45d2bc909a46d722b8c2ee90ea26fc53157be5d20eb7086e446d58e06c027aa89a3691fda8011d24758dfd0213152aa9f494ecc1fd531c623103a8e3288411aeb762623aff3c9f392686e93e50953b9af1f83468852237d535a9bd606be6d6889fd5b9bb7387919e4c41e15d56ad11aab5a2fa4d2bd1e2563fd) Kq
private theorem ok0:opG 2923080 3030693 1 1:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 2 0x24a3e092b4abb460cb7bf8075c7d4922c6fc9c81e290a213f4c6b2d6b85) Kq
private theorem ok2:opG 1441781 1880747 2 2:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 9 0x1b66256d83aabae0fada69eb1cb2aa6f7c93ccb5b14420fcbca7966fba35d5ba4873527a1330c2279e01b403a788190cbd31cf61d6c5cf8fa6ad311e47a3ce94072eccd73bc63a1a15617b508d729c9dc3908f6468d6657ce605022eb8ca0dd089f8d7a3218a9118a1e8a65578cd984b98968b660925a23fe26bf099e04884c07a9117d8e2) Kq
private theorem ola:opG 1880747 2338480 2 2:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x2c0dd381e7b2fecc14f6421e475d5f6e629513deadc5c3f68b56222f5efb85546e736fad045cbc98ad111e97e114a1a4f2d56800892ae5588611bef434feeb222b17bfe03daa341975f87a6793e4e75e0fa4197da6a02776ca0138ecf7d6a04bb3b1ed00fb5e3ea089aa0a865b72f6cf2266e7ac0633534c69c3478b8f372f232a3be8d3b0be5d99101454e0fc1d9ef9d5e43) Kq
private theorem okr:opG 2338480 2805709 2 2:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x26205c59d53817d79f2bb148559f99310adacb5d21bfbae6d909d2a033497d9696f039ca024246404b149b4e5071b2c7b3a3244da556b384a1a81290258621684a9b22cf591b64f3ad93e5abb1cc047b2a3d5170d526d0d4a647599b6e17438b6d44e6713021e56e7ab0fa027ac4e50f1847095397eb73d505f013f5d1328e5a3849cce756f2a41e8de493d95efe117247e87) Kq
private theorem oks:opG 2805709 2858085 2 2:=
 shortAgreeF (xs:=[⟨288982,4288,2858084,215203169823226439999,18355⟩]) Kq
private theorem okt:opG 2858085 3030693 2 2:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 6 0x218de093df4d24147679d8075c7d490c6f007c50546159474e403add096854b7e252c6a33bc88d883556b143c2a5bdfbbf98cf634e3bf1aab3ca2e30cde70eb597a6dab3bb0c759051f1866ef186eb55c7b3621c63ac0f7a) Kq
private theorem oku:opG 1441781 1806007 3 3:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 8 0x75e792e0e773ddf52b4d978c6e3ad9ecc2457e80c3985581979dd1af2937c6f904ad92d9ae3e322a8f06a0415fcee3b36d0e31c3c6e3763819e99d882f8d1b0e2fcdd5b25be8d064f24e38322db74607cb10d75e22f988f89926b8a51b684e390afd0a8b06070b65276271d38a39727276e28f97e27f) Kq
private theorem okv:opG 1806007 2255891 3 3:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x2a4fd1f67493805f190752b544d825676e884a9ba3acf79fe8156a1aef5afd5407e0d26ae6d682a6a81078ec5dfe9ea9936209c9ed97b69c8126faf92ce80c4636573952a43413f434992866c7e81d8dc79303f19c9ee186d1ed3286f14d64c16b1b0cb0f10b46aba97d212ab10b0bf3477c0761edb625cb26f707eb54b90d93d739dc09c1e65255a4d15fab37a05e71c3e5d) Kq
private theorem okw:opG 2255891 2651665 3 3:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x23655974b3cd1992eb3d01c250ec211b2ac79a37589d77b0718e1280efd92e161c2b4bff04b247be6d93d3f549d5aedf9e2bd6bbdce533549b67125fcd6715d7e5497d969a19c4c173d31deac89c8ab3d42d82fd1ca5545fa07f52acb1a6e9b1323348bd24e90503fa8534927f0c91ae4545e90d1aa701d3a790700381f4894a1f479767511e9639fbe13ba4085416223118b) Kq
private theorem okx:opG 2651665 2757213 3 3:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 2 0x223e5b6d8fb341deec83b13b5424b913aad36c4d2368d655e9496a94436) Kq
private theorem oky:opG 2757213 3030693 3 3:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 6 0x1d8ee094d7c76202e8ec48075c7d48f0b6fcb5aad49cd14d0b06b2d6c887c237a2b345777d9631e832164b493e11bbf753dc7a05ec1f7190b08a75fd75d6bebfde143f29c90b7575d510b72e38340ade54530588a3aae082) Kq
private theorem okz:opG 1441781 1822023 4 4:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 8 0x75ce937e50bc08946e0d678a6f3519f01247c015aa8c8d87a61dd9b2c47814990b8026f4a9c2ce0c8f06aadee20163dc4a3104f4f0c7ea389a2aaf8f2a8dc1cafc3c19cb1ac8d265fbd2643a305223e05ccd993ea2f18d339a18d8abf909f2e760296e8ae61275a9b6e280b82385527492d28d17fb54) Kq
private theorem okA:opG 1822023 2258350 4 4:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x25d15203e91c0ac0387502b944eb5b38b2889bc10d96673648156a1b5bca7d34095c3d47c2b07972a8507ae5d6979eb07fd0c76d86d7f69a812cb6dc04e987d5032e8b8237b453f670974be6dfbdb23bc17d76e99d9f0630c48933a00e8e21d75396acb8f2c6e667c983065852fd4d3b777c076ae2350a4b689bad436de12f0bd93a41bdbf5a5508af915f135ddade81c8264) Kq
private theorem okB:opG 2258350 2651264 4 4:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x1d20d973ea362ce4340bf1c350e8fef33ec449899b4a440ddc8dba7ba82799f60149a486ef7470106dd3a81dbf29aefff5d0876ec5d183549b97cdf94d6fd270b29c50f1769aa4cf7590326b3ce79398108857e4cf26116483eb564a8aa95759aa2688e12aa39c401a94b721f1214a3862458925e0a419d3bb0241868efbb44a2247b52328fa96c1400d9e1017e2962231da0) Kq
private theorem okC:opG 2651264 2758392 4 4:=
 shortAgreeF (xs:=hWN 297989 4104 68 14 0 3 0xe0d2dba27a65f98389f349daa16f7e47ed383b3f7ac69cd84c972945bbe47ecf804aa2046fc333c9728dd1d) Kq
private theorem okD:opG 2758392 3030693 4 4:=
 shortAgreeF (xs:=hWN 297989 4104 68 14 0 6 0xc56f04a8e4b7a3852bf50002e3ea4be9b040b2cd8c30e67de86d2e25abc012fc1489ef8cba180446a2d5be7cd56f3e6540ecc44f1d6c632c8aabd04aebd0290d28c208f485c2bb96fd226e3d97f3466e863f18a4aae833) Kq
private theorem okE:opG 1441781 1863483 5 5:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 9 0x1cbe25451e1074790a30f1e69c6f3a85df935d724f86dc491077846f023a384647741f90e47289f71db9b254a8f0690ce0d6ef2cf7a10a8ea6ad17a7d223f2a024d20ac93daa369a4ffea73d8e77c7b28c5397d808cc6728a6cb3e32dd6217642a1323a2e9917b8bd1e8b2c20e75d99268fd8aa61e46b0bda2855b056d69d5a8067e9805be) Kq
private theorem okF:opG 1863483 2288809 5 5:=
 shortAgreeF (xs:=hWN 297989 4104 68 15 0 10 0x1bd7529b3f355f2afcb07ac145d950eb2e8e4a2214423f804fd5b22460d7c23436e2876abf5f1222aa90c3d2c2ec9fe0709966d19b99553a8324f63484f233ad35142bf532b4a403ffb326e72700b97f1f961b859f9f76bda6c935e9b25aec9d683facd4f66bed87899521b11400f5341965a7890f6eab4bf46ab2fa24e108abdd3b1b97999e5a5815ca659b78651eb1d0810) Kq
private theorem okI:opG 2288809 2690656 5 5:=
 shortAgreeF (xs:=hWN 297989 4104 68 14 0 10 0x985ad16677cc7b543d62894a90e5f985acd5dc6dad3f950b8094a8a4f29d62c963fb6a5611d8becdfa83b849d62c54572b4073df6274dfa7d217a42ec11cc998861a32c8cd92768a9af82b8ed8ff5acb874d28d1a695ceb626b1e6bfdcaaa06fdb120a5da60be1aaa811f716b17a9c891aa51ef2c8aea32e97d23468a1a5514a46384d3869bedad2c626ce96310e23a816) Kq
private theorem okK:opG 2690656 2798614 5 5:=
 shortAgreeF (xs:=hWN 297989 4104 68 14 0 2 0x8c6ae1cf69ccf5e9df504a2aab41593cad98f06330948dde6c9ba9e13a) Kq
private theorem okL:opG 2798614 3030693 5 5:=
 shortAgreeF (xs:=hWN 297989 4104 68 14 0 6 0x7abb04ac64ff2565bbeac002e3ea478a702739b24e7a8480a46fadfd087fbefa3da34df6fc6624c68ad2ca67feaf2054715320d6ddf8612c59cb870ae9e339607eab42dec5aab86f0870ae5dc35946653f0b785aab1d83) Kq
private theorem okM:opG 1441781 1947062 6 6:=
 shortAgreeF (xs:=hWN 297989 4104 68 16 0 9 0x661190f79943e7334d921db5b50001970af1f50bba6ef077b274d15e64fe561ebfcb78cb8eb19e49ca07d00079426fed4c4e73048b79070328e9e6a4a93733100ded1c71db9b78c9adf5915ff6fe91eaafc277606bd572ed6e416cdbb5e7594a606341a8c38dd908ee8a82193fc2c6028bc680023a4ee330bca4b1df13061a51991fba) Kq
private theorem okN:opG 1947062 2351560 6 6:=
 shortAgreeF (xs:=hWN 297989 4104 68 1 0 10 0x34f151cba960fba8548811f0e3e977b45b4048a1426162232eb5d27eb08e1ea3932782c445aa59a41a2383e14c4ec0b57289ee8f44b39319b89aa9480ab90e448e82758cac79e7f6c615121157fcf785281e1b53101a34d40c4db9d5e614a3e0cf50c56887f0d03372cfeb6fc63081c8ce4f86aae674f3a1e7debe3211969e576a) Kq
private theorem okO:opG 2351560 2403132 6 6:=
 shortAgreeF (xs:=[⟨283163,4661,2403131,195415137855840419628,1⟩]) Kq
private theorem okP:opG 2403132 2809970 6 6:=
 shortAgreeF (xs:=hWN 297989 4104 68 1 0 10 0x171c77bd0b22827f6e52157038adbe75578cc38cb7749daa1d3e5af2be1a6763c044393b535b67b4d0011f66b4e2bce258a4f8a365e3e35c3336b67d070d43bedec3f76a9043b81be00db27b18ed7878f35ba198b88a1a94dd683ad25b8222ca2bdc943369893d356f1690a9f860065c8ed2ba57ea9f4badd4ac608b811da50ff5) Kq
private theorem okQ:opG 2809970 2916158 6 6:=
 shortAgreeF (xs:=hWN 297989 4104 68 0 0 2 0xbcde625589c92008118ab1fcf6eafe8c67d988f304c5b2ba3a4) Kq
private theorem okR:opG 2916158 3030693 6 6:=
 shortAgreeF (xs:=hWN 297989 4104 68 0 0 3 0x304acf1a5c5e62a05c002e3ea4c10349d5cef672ac51bab89626fc0e68e29712d25386a2d5ad6) Kq
theorem opM:oiP 560 11 6:=⟨298000,119426,2051339,4104,63654918557086475790183,oiS,((((okp.join okq).join ((okS.join okT).join okU)).stack (((okV.join (okW.join okX)).join (okY.join ok0)).stack ((ok2.join ola).join ((okr.join oks).join okt)))).stack ((((oku.join okv).join ((okw.join okx).join oky)).stack ((okz.join okA).join ((okB.join okC).join okD))).stack (((okE.join okF).join ((okI.join okK).join okL)).stack ((okM.join (okN.join okO)).join ((okP.join okQ).join okR)))))⟩
end
end
end aaa.adH
end
section
namespace aaa.adH
open aap
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
section
section
private def orJ:List Node:=hWO 86 0 9 18 64 1 6200654 0x18108d66fc7aad5e5dd594b2f0aedfd82b6e1f7acc902f032494c036777566c631ad1182a008b5ce0757b9569963c56a167456a5766b5432f566790bad4cfc7593ca60aeb3062b645a2acb8af9041bb28010f9cd660b90ad0cb400063ac206ef17d6912ff569633c566af9eb4c7fad6498af2b928225723a34ac454f15c85012b101b6571ef68ae3b0c15871a52b8d79a5619c9cae30e495c5bd72b0adcc5714390ac25e215c461b2b88010560ea9cae1a471582f062b852445708c14ac07fa95c00002b000005700000ae0000158bcc22b9722c55 (hWO 86 40764 10 20 40 16397 11065658 0x20222fb680681eda008dbb58020ced9ffe6fb67fadfed5fe8efb67f526ed5fd06bb67f0b7ed9fabdfb57e92eed9f93ebb67de5ced5f6e4fb67d436ed5f425bb67ca61ed9f063bb57bc46ed9ed0f3b67a962ed5e871bb67951ced5e2da3b677e6bed9db813b575ff7ed9d306bb5739ffed9c8dc7b670821ed4cab59b0283f456800000001dd4440c9e1b95a1386c2b4262d856 ([]))
private theorem opX:oiO 560 14 6 122000 51781 686866 1524 2308223288309640425605:=by
 have hp:opk 560 14 6 122000 51781 686866 1524 0 6200378 orJ=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oqw:hQb 560 14 6 122000 51781 51781 51781 6 6 686866 1524 2308223288309640425605 1834994 2737864 0 6:=
 shortAgreeF (xs:=hWN 121986 1524 63 0 0 9 0x17246d5967916b0fca8a9c6c7b5674de4a38752986394289ed8a465cd929054c738e9ac8cab5a465c2481fa119c24a795153704739be61d41d01a3c71ea6469bf2de3456e87ed13d8ad149c86e6cd0208a47a84162e7e4287e5c0a0c882393fc60737bde02a7a46b60d3e1e6d79) Kq
private theorem oqx:hQb 560 14 6 122000 51781 51781 51781 6 6 686866 1524 2308223288309640425605 2737864 3565521 0 6:=
 shortAgreeF (xs:=hWN 121986 1524 63 0 0 8 0xd9e7b6d2aa61452829db33e86b91f9151f0b6d78140d56faf4a66bb55f67b7310d1672bc19c3e834d5c2a90506231e1fec9f53357b264b4943e582179e2eafda14d004ab3260ba8fa30629d3144273d329245a09bb7acd8dbd94aff60caeab65d2) Kq
theorem or5:oiP 560 14 6:=⟨122000,51781,686866,1524,2308223288309640425605,opX,(oqw.join oqx)⟩
end
section
private def orI:List Node:=hWO 1 0 11 19 64 1 15175899 0x379f540257e986620f60a68d94e900aadf63332aca03374e05c02d024d004a4c70cca3cf0cd7250ec01770d499d3aa199ac1bc100af4a3400002ec002e448c02b42dd0051a7e99968bda9a2a7af40183f94cd082250cd9e77700661a3c021d81832dd0df3358afb30093f23a6633d5e669f0a9402741dd004b0d999a2adce668a590199281986689a5d999254026688f2b19a223b8664834619a1f39e664771119a1c24c66400440001a92e664643219a1762c664574919a142ea66849f199910de06683c9c9990d8086682f3419a0a11666418c699a00000664000019a00000668000019938092668dd51198 (hWO 1 451 12 21 43 36954 25630142 0x291ad133f4884a99fa416fccfd1ebee67a8edf933f4707799fa34c1ccfd17fe667a8b45533f451ac99fa233c4cf50fb3a67e8689b33f428fd99fa0d58ccf503e5e67e8029b33f3efba99e9f079ccfcf3a5a67e7751333f3a28d99e9c6434cfcdc83267e6a5b333d3349599f98865ccfcba3fa67e5755533d28af699f9299dccfc851fa67d1deb099e7641c4020ba68065977f00cd8e8bf88024541d2661714d0cd9c9a1d004e2af680200000000 ([]))
private theorem opW:oiO 560 13 6 298000 123186 2090042 3422 74236648519080688562650:=by
 have hp:opk 560 13 6 298000 123186 2090042 3422 0 15175623 orI=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev orX:=hQb 560 13 6 298000 123186 123186 123186 6 6 2090042 3422 74236648519080688562650
private theorem oqb:orX 1703923 2496663 0 0:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 10 0x683cb8bee48f0f5d5d553a8c986259aaf6d62fba9d2252248729924ee826fb7b264a245da384f563a3c8f11b9c1a2be99d0cc02286730ae2a2bb78742aac6d1177bc7dd9324b628632a1e046a53352a66b8dc23b32e205dd874e6a613dbfb4d3d11b8ac927cbc21fbde8bd3fa7217dd1e1bb7d9e0038841aa00e54a6e388e7a46dda73cc363e7e7150aa95c45684f27c09b8c29) Kq
private theorem oqc:orX 2496663 3316692 0 0:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 10 0x29f86d2a95df89bea96e5ae96537a74db75a8ab04235a736b11b4b133f3a5f7a63017ec37522d200d457f4edd7f9cf9b70080d94c2988684ba7f0ec076614de73016cbe5793c45aab57778722abdd24871954081d92c0b93bcb38b3f661f5a1dc828d0f95731462a9c20eda7ae7a803dbb84ea65b4b0ce5f7e0f1a0fe2037634bd50d97d8406ef40cf5ab1d1fb8b6562742aa) Kq
private theorem oqn:orX 3316692 3387245 0 0:=
 shortAgreeF (xs:=[⟨299765,4187,3387244,255128268750479569319,20658⟩]) Kq
private theorem oqp:orX 1703923 2474512 1 1:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 10 0x64f7b7d42b058b69ed380a7c97083da392d2c614da11885e95a96249ca56d71b1b05ce03a368b3aeb9e8ddcedb926bb8b95a628c9b73aadf22726b6e61abbbb77f4db8edc00b56852161d522a3fa8c220f576216b2c203f637d8ba5c041452e71c35b0c8c7c4251fc568a9484c5485dd5ecb7b9de1c580139f67303d807c14111dcc72cbda508a6f26270c9d31c649fbd1b58e4) Kq
private theorem oqq:orX 2474512 3273445 1 1:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 10 0x25c86c47b8cfb94580f632dc63e5c93aeb550789bd5213941e1afb0b30a9c7ba3b27980301a14ee0d257b998531bce8e38c7f235535b37a6b8cd5a954e59151613af6bd3a33bc59e6f964431f66e7e164e782872252bb3a2bc4b8994a6f5675f55bdb0e154ba95eedc15b1b98ef3e39328846a54992f295f2ebe90bd01a40d44b85063217e66eb74abbf23825031a5326e779) Kq
private theorem oqr:orX 3273445 3387245 1 1:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 2 0x2790ee77b1a76eb6d3288800675ed928bf709088182d045b0e17a334384) Kq
private theorem oqs:orX 1703923 2459066 2 2:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 10 0x6176b7325ab4d6c2f0bc8a729616e58f56d037d8de8114a698295a45e036da7b0ffe82269abdd76bb948cd935ca6ab7553ed83d47ab68add220e9775b4aab6ad48c93d6a98bb46839b85d64ea11211e48eae6129b291ffa4f801fa4e7abdb7e0d4ade7c887afb860646881367fcd70f0f8df791da67f8c7a9e955f4b587477b9ddca71983e60166d027d3d3e4bd3e33b89b259f) Kq
private theorem oqt:orX 2459066 3265014 2 2:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 10 0x21da6c1cda70d3a22c6de2db63a3eb236b5354fce6c9fdef759aeb08a7d912ba2b3aba38ad47ebbad1d7a182cd13cdf7628ee1d5349ec79cb7ee36920e53c0673f30cb79243b759682b5a9b1c60cbec8074ab192232b6c9daad787f7039a048b88f790c5524c3d979c0916983a97c0a148988a3f36eefbdeb1c3f58d88f87a9cb34faa4b80e6e909f0b17ed63da8a4e26ad6f) Kq
private theorem oqu:orX 3265014 3387245 2 2:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 2 0x23c76e796701b635ab4d2000675ed90feb6ef694c5a384e754578b31d2c) Kq
private theorem oqv:orX 1703923 2438404 3 3:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 10 0x5ddeb658f4c45f6e13ab9a6694d40d8196ccff81f9b7aeec05692a410426a93b036604e1436601dbb888bae05bafeb45c0228c80873e6ed921c6c0743daa160dcfc5a196642cb48287fdef7e9d2347b8b607821cb259f9dc583aea4218d61ebd8220eac7279d17a1eba86ba06ac9cf8bf373771d867294369e48af8532ac26dc5dbe7124de88ce6bed652f2095a1027b39b0bfc) Kq
private theorem oqd:orX 2438404 3244062 3 3:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 10 0x1fd3ebaf9cc9d6bcd33502d363003b006b4fc97abdbfed2b8f1ab3036c4895fa0e91b998e7f7229acfd776b5c53dcd09b8a841401162078eb6904a527e4c51ae01b9405a653b058b5732cdf18865e599424b43aa1f2b1160a2ef853fea6d27c61e0690ad4e403d2c8bf9daf17c5b6214ab97ca28d1ac115e3de9f0baffe4325cad4efd0b6acae5fdd8826b518dea6a32659c4) Kq
private theorem oqe:orX 3244062 3387245 3 3:=
 shortAgreeF (xs:=hWN 297987 3422 68 14 0 2 0xf6df73d63d1c8060d46f00033af6cf6f76c656aa96c36df07d7632e05f) Kq
private theorem oqf:orX 1703923 2405849 4 4:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 9 0x15a6ad40979bb70b65978a94a4b5d85e17b1f29f2ce46dc5c9db988e29c5948abc5375e5087cc2fc2dda2804e6cdcabdad2d681996a187b4e854099d41aa44006c4458fbaccf29a041c97eb6a62ade79a4eabfb2ec847ccdb22a3a8d3ee2e3e76e33dcb189e250f97e5a10ec27c5453f1165dce753312f212781c652ee3d46ce03a99c2c60) Kq
private theorem oqg:orX 2405849 3197164 4 4:=
 shortAgreeF (xs:=hWN 297987 3422 68 15 0 10 0x19f2eac2d20243418daa6b606191d6de7f47edca928f7ed4b05a4af7d5c72859d23c8ae008f20f1cf45718e6bc56cb6a5b1fd3a5be3b2778b42c55f88e3fb0971264c6b256c4a577485098712f9c4fac9a3237e21a2a8edb8c458328506aed000c3550814b1ba4aacbe796ad0b7a5acc6096aa0e03674e5da5447d1bc2f1ad34a24e194d48cae0d834adc9784bc529f25e13f) Kq
private theorem oqh:orX 3197164 3387245 4 4:=
 shortAgreeF (xs:=hWN 297987 3422 68 14 0 3 0xc6d773dd71df67a7ab5d40033af6cc61f710704b6182a739c17a334beac40b63c42fa0198ad741d6fb2147a) Kq
private theorem oqi:orX 1703923 2438014 5 5:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 10 0x412bb65c6b44d8f421954a6294cdf5216acd68d157aa31304aa9024179c4e9fb06d131d387223d68b868beeed65b6b5927f544fdae6d52d821dfda676daa7d7dc5bf48a1322cae830fe5ec96a0223b82823c36c1b259fe0de9137a540fad1ab869391ec727b7546a7de8a42f6714a43deba3749dd9c4bed0a00d60b850d990b9ddb273cc37c25e72eab607836687613829bbf6e) Kq
private theorem oqj:orX 2438014 3228332 5 5:=
 shortAgreeF (xs:=hWN 297987 3422 68 14 0 10 0x832f5b327ba15508b371994b142ab882f4da297aa452378605a930034e92ef4023621732e10ef199eaec3f19b9f32dd3c6bc48572981e2ad8494a64b2552c2e74805d4105d72c4537b01f18192d0026a90d7861eab05dabf430a838e9c0a16d312213a9c67dce02fd56f897e4ec2a8665da88720de8af135ab8487ff217aa54276b3ff112e5a68baa1274544e6a2264f5e) Kq
private theorem oqk:orX 3228332 3387245 5 5:=
 shortAgreeF (xs:=hWN 297987 3422 68 13 0 2 0x3bb5baa9a82abc7dd5614be99d7b6799369c997ca33571958573b2a243) Kq
private theorem oql:orX 1703923 2497289 6 6:=
 shortAgreeF (xs:=hWN 297987 3422 68 16 0 9 0x2e3682155e1416c2faa0a61b080000b5d889c82c1d9b00fa5c940a9c0012cb8a0adfa74c6f8aa8da3ea460004affc56800861a349eb7e8b47940012b4034dc6fe681641ad6a1b9840004aa23287013fbccae0cb082848e98769ea056690adcff5ab201fc0d5c2a6a4e40f408ebab50a0c5a7b01efc25a88a7d8129e44d408b691dc021) Kq
private theorem oqm:orX 2497289 3305900 6 6:=
 shortAgreeF (xs:=hWN 297987 3422 68 0 0 10 0xd9ee65ac769ecdcca5c8c9c6af591dea04f671ddcedb1b10ed1d2e68b85ff2bc9aa769ebf4d933e4d0230314500c899cae97f7cc4a36368ec0fd172784b5722b23d00d02ee18199a9d62c211dc5aea089affcf2048876ab96c309553ddf08b6d2ffa12a9aa43bf13859a50b25eb09972a1bb5aeedd77293b8d1555252273369) Kq
private theorem oqo:orX 3305900 3387245 6 6:=
 shortAgreeF (xs:=[⟨299708,4184,3387244,255178285999023101387,0⟩]) Kq
theorem or4:oiP 560 13 6:=⟨298000,123186,2090042,3422,74236648519080688562650,opW,(((oqb.join (oqc.join oqn)).stack ((oqp.join (oqq.join oqr)).stack (oqs.join (oqt.join oqu)))).stack (((oqv.join (oqd.join oqe)).stack (oqf.join (oqg.join oqh))).stack ((oqi.join (oqj.join oqk)).stack (oql.join (oqm.join oqo)))))⟩
end
section
private def orK:List Node:=hWO 1 0 9 18 64 1 5859819 0x18e36edb1518db27464af753860f82816da63c2af130ea57bcb776d754cedc92632b497d35fb4c136cd5b94191b8e57d7467b6ab23b6c00c58029dfbdb51cf7b6407415ebe14c1a6dc6dbbc5255e1dc28af22d86da3080db0db62576b60ebf010bed927f983181b2af7386b6cd8f6ed8a5b857941b6af26f9d5e4b00ab891bb57918fcaf219a15c40e32bc7c43578ec04ae1c40d5e35a02bc6568578bde8ae166115e29b8abc4ce25708e46af103795e1d1e2b834355785b90af09d455e02692b800005780000af000015c00002bcc03c57978d6ad (hWO 87 42082 10 20 42 15813 10605159 0x20cbc7c882efef1e0b453c782b0df1e0a38bc7828b7f2209083c78217ff1e07ac3c781baff1e06a4fc8814fdf1e04507c780d3bf1e0238fc780648f21ffc57c77f98af1dfce0bc77ecedf1df9f2fc87ddd2f1df548fc77cb92f1df03f3c77b746f21ea0c7c7799a0f1de2547c7776fff1dd911bc874aecf1cd2615b829e0e58400000001f293424a45dd60145372c02883859287565849f48d5f ([]))
private theorem opY:oiO 560 15 6 122000 52710 479957 1678 2460378932181270045397:=by
 have hp:opk 560 15 6 122000 52710 479957 1678 0 5859543 orK=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oqy:hQb 560 15 6 122000 52710 52710 52710 6 6 479957 1678 2460378932181270045397 1966065 3018875 0 6:=
 shortAgreeF (xs:=hWN 121985 1678 63 0 0 9 0x1980c97cd68b32104502e107ac745b6d5ebe176ea361623f761272049635611da198a9fd8af6180dba936f82d907516dad713c3fd498930f8c7e26ee4ab440088cb13d88264e92a79fd7f71e65f6feb0d12f88ec0d2adbc29d6139033c9714422534f1906375b63fff8dc209b9f) Kq
private theorem oqz:hQb 560 15 6 122000 52710 52710 52710 6 6 479957 1678 2460378932181270045397 3018875 3743797 0 6:=
 shortAgreeF (xs:=hWN 121985 1678 63 0 0 6 0x3a876054a9617e68000724069cd80d60d591b38f80037e85be11acc9ddd1626b0059aec576df1008c1469ca8f08ecf9a875a0a6f4c5e4275a03863e929a283855de7d17e8c35b00287) Kq
theorem or6:oiP 560 15 6:=⟨122000,52710,479957,1678,2460378932181270045397,opY,(oqy.join oqz)⟩
end
section
private def orL:List Node:=hWO 1 0 9 18 64 1 6263112 0x1989571b294ce3282d4b577e32218c0ff1a72f6b593af45bc12f38d7d12f1895712ccb2e36cb8baf8cd9d943d227d5b5914fc6ae9038d5577f1a9aa5e320bbcb561376233b70f19e959b50f3f25b93a438d1c46f186ef42d3648f6b8223f8c95f5440c2955aba609c66d86b8c53dd2d8a1d85a9399cb525eb16a4939ad48c615a001860021ef56a4120ad47cae5a8ee0eb51c5296a35bd2d465965a8bf3cb5166516a29bd2d44d4f5a88e24b5103256a1d38ad4340c5a85b38b509c856a04b72d400005a80000b5000016a00002d4c6b05a987e6b4 (hWO 90 43177 10 20 42 16384 11094700 0x21f547eb87933faa1dc63ea87700fae1c9f3ea86ff5faa1b50fea86c81fae19d33ea863fffaa18a4feb85ca7faa16243ea85427faa145fbeb84a3dfaa112a3ea840adfae0dffbea830cafaa0a3b3ea8225afae05b43ea80c5ffaa0035bea7f612fadf9767ea7d603fa9f191feb7b06bfa9e682fea780c1fa8d8da5c92b1355b800000002010f44ca8f356d14d322d829ec45d296ed5b4a38796c ([]))
private theorem opZ:oiO 560 16 6 122000 54614 523904 1504 2850330580462089587410:=by
 have hp:opk 560 16 6 122000 54614 523904 1504 0 6262836 orL=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oqA:hQb 560 16 6 122000 54614 54614 54614 6 6 523904 1504 2850330580462089587410 2097136 3597526 0 6:=
 shortAgreeF (xs:=hWN 121984 1504 63 0 0 9 0x1ed5195224e5e16707336e4d5eef666e909ea882c44da266273a1df2a319a8035284c6d2cf8245f6c44c114b09745edf49b33d16e055698e48b2ad2a95d2e5deb0b33afcee675572c366173ccf95d657f53aea281df15e87bdca79ea2fa144cb6d17d8e5a58b67357252a241659) Kq
private theorem oqB:hQb 560 16 6 122000 54614 54614 54614 6 6 523904 1504 2850330580462089587410 3597526 3922073 0 6:=
 shortAgreeF (xs:=hWN 121984 1504 64 0 0 2 0x82ab20b59e5358a311eef6261fc0df8fc3b8d62905cb96135) Kq
theorem or7:oiP 560 16 6:=⟨122000,54614,523904,1504,2850330580462089587410,opZ,(oqA.join oqB)⟩
end
section
private def orN:List Node:=hWO 1 0 9 18 64 1 5852272 0x1a38872d49db5abe74114cd4ef95452adb8a21c2de49a5cbc6453944dfe96a7270b7e061fca720ce24982e2e2e9ebe55b4f7c90065001676572ebd5fe5225f4b6665e2274d2d72a06f2b7102ee5c9c95f952e2972875122d39f8d6f8b42796a02f448d0db5bbea0fca75ca7945a0e2dcaeee5b95348b728d756c4f622dc98565b001a20024a996c46d1adc87b65b901fab61ee516e3aad2dc6f075b8d020b6188916e2dc72dc54715b09c58b711d6d6e20112d8398d5b86516b70a9956e00002d800005b80000b7000016c00002dcc9195b98a42b5 (hWO 1 473 11 20 43 16533 10939366 0x2501c22749e4744d93aba89b275d713a4dad226c9a3f44d9344589d25f3b1364b3b226c950444d9290f89d247331364801226c8f2144e917f789b226df13644286274849844d9035e89b1fa0d1363e09a2747737c4d8e60a89b1bdad13a34a1226c6391c4d8bc7d89d15893136271a226c454344d8784889d0bec513509c7d139b8271cb0aa270b257a865c0d8f64e51023e112159a61706b004728d3ed0e480000000 ([]))
private theorem op0:oiO 560 17 6 122000 55115 559519 1573 2959834409447580548224:=by
 have hp:opk 560 17 6 122000 55115 559519 1573 0 5851996 orN=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oqC:hQb 560 17 6 122000 55115 55115 55115 6 6 559519 1573 2959834409447580548224 2228207 3630079 0 6:=
 shortAgreeF (xs:=hWN 121983 1573 63 0 0 8 0xfd4bfc254975b5622a5bb1ff7ab53928d27e03061acd32fb7b603dd9d4fd62088fc6467b9ccd2f8acdc25e6d07a2feecddf876de45f65ecca4a56d4df6c53c90d64bda00e2c2ad92bf472aa35f8146af819b523f4195de36e83e61f8fcec26da91) Kq
private theorem oqD:hQb 560 17 6 122000 55115 55115 55115 6 6 559519 1573 2959834409447580548224 3630079 4100349 0 6:=
 shortAgreeF (xs:=hWN 121983 1573 64 0 0 3 0x2260e3804ba4596a813be90fc86f97b2de702a3710acf371960a57db1a368e44983eb9fc0f) Kq
theorem or8:oiP 560 17 6:=⟨122000,55115,559519,1573,2959834409447580548224,op0,(oqC.join oqD)⟩
end
section
private def orW:List Node:=hWO 44 0 8 17 64 1 3426128 0x6035ec6fd0b657a3ab24b3016b7d4d66e1d56522898524aa80d93bec6c1db644541008adcc3552bec991e6b285182da383594f8c2c66fa5652f8eb23ba316abe41663b4d64dcd5851b9100c226ac5fe3764325b0160bfc2ba03ac90a48b2568f2d676459301e6c4933c5a47542d228096907a4b080905a3ddb2d1db3968e120b06cd65a33de2d18a4968b8a8b058245a29672d13259609020b442985a1e892d0dbb16063f8b42c585a13582d082a16036b0b4038e5a00002d00001600000b4c1f45a5e192b (hWO 44 20404 9 19 40 8429 5824725 0x840cbe983a23e883bd9e9834e7e883647e982efbe882bbde882c7de98248de8824cde981c57e881bf9e9812dfe880d9be880c13e9801c3e87ff3fe97f3e5e87ec0fe87e7a1e97da39e87d419e97c4e3e87bca5e97ab21e879c3de878fade97796be8768e3e974e43e873889e971821e833086de28894b200000001e2e68627bb8b2139a45909bb82d ([]))
private theorem oqa:oiO 560 9 7 61000 22818 379541 789 114724701242853155900:=by
 have hp:opk 560 9 7 61000 22818 379541 789 0 3425852 orW=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev orY:=hQb 560 9 7 61000 22818 22818 22818 7 7 379541 789 114724701242853155900
private theorem orr:orY 1179639 1442003 0 7:=
 shortAgreeF (xs:=[⟨52869,960,1442002,259365505058504824,0⟩]) Kq
private theorem ors:orY 1442003 1574157 0 7:=
 shortAgreeF (xs:=[⟨53345,934,1574156,267714301977364724,0⟩]) Kq
private theorem orA:orY 1574157 1708304 0 7:=
 shortAgreeF (xs:=hWN 60991 789 58 0 0 2 0xf5528866f7d101c3c9a110ff4a6c990ac4fc9c3c19e25d) Kq
private theorem orB:orY 1708304 1793309 0 7:=
 shortAgreeF (xs:=[⟨53989,885,1793308,281613273947092360,0⟩]) Kq
private theorem orC:orY 1793309 1906206 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x2010fd24c33a1958623a2c3aff00d7e1bf8fee0311cae5a) Kq
private theorem orD:orY 1906206 1991875 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x20aae0632254b6f84a3cc985040fe9f2237d4dc251e0c8e) Kq
private theorem orE:orY 1991875 2090162 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x215dacd33cc534004d3fc963091a0d54968c440261f682d) Kq
private theorem orF:orY 2090162 2175167 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x21f6717430a0df883642617d0de86f2f267389c1aa0b438) Kq
private theorem orG:orY 2175167 2267477 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x229e83bf897d6080384532a912a352dad8092201ba1fb17) Kq
private theorem orH:orY 2267477 2347167 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x232d8b3e9fb706102147a13d175483cf861125810233f5a) Kq
private theorem ort:orY 2347167 2438147 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x23d3059d6d8e6460244a68051c3355bd7e3c42411a49095) Kq
private theorem oru:orY 2438147 2513853 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x245b413c0a9cdaa00e4cb77920e9307ea6442b806a5d4d8) Kq
private theorem orv:orY 2513853 2606212 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 3 0x4a05b7321de29200229f120e4e56a5304c576b0114f0a712510026ef215e1807a6f531) Kq
private theorem orw:orY 2606212 2674901 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x257efcb039ba06000051a1a92a002dc7cfb312c00284836) Kq
private theorem orx:orY 2674901 2754200 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 3 0x4c1d4c18f214c14000a81a5e600bb5ba3a801d00053d2992dcd2a37006061800294f59) Kq
private theorem ory:orY 2754200 2823391 0 7:=
 shortAgreeF (xs:=hWN 60991 789 59 0 0 2 0x268c98acd2da2470005629bd32a2e31883ddda0002a9d39) Kq
private theorem orz:orY 2823391 2852417 0 7:=
 shortAgreeF (xs:=[⟨57691,789,2852416,349106211068515069,0⟩]) Kq
theorem osh:oiP 560 9 7:=⟨61000,22818,379541,789,114724701242853155900,oqa,((((orr.join ors).join (orA.join orB)).join ((orC.join orD).join (orE.join orF))).join (((orG.join orH).join (ort.join oru)).join ((orv.join orw).join (orx.join (ory.join orz)))))⟩
end
end
section
section
private def orO:List Node:=hWO 1 0 9 18 64 1 6178409 0xe680323eddfe34c7be4ef5d64ec0d4330b34dfcd00f652679cb37c0aefeeda0df9273e5893b8ecd6a8b6f9ae5f8623794b2af3337f574befe9f7bdfd1ed5bf404a164be96c326c2ddfbc0ed641dc7cb3223e6fe2ecbdf8d8a2586ae06ccffc26fd25d18598012b372b2f7ed6b3ef8a4985993d9cb226771644a68ac88fb259114f6b2214b964403facc7a4d590e982b21bc816434b62c863a4590bb94b215f7d6429292cc4bcc5908b60b20fe11641ca6ac833075905970b209a3d6604deac800005900000b2000016400002c8c3585918148b1 (hWO 90 43149 10 20 41 16570 11133189 0x856a6f66152c7d98529df661419fd984e0ff6612e3bd9848e3f6611827d9840def620feefd983c3bf660e1e7d98346cf660c047d982b5bf660990fd981ea7f6206b03d98143af660346fd980553f65ff333d97f36df65fa46bd97dbacf61f444fd97c308f65ecd8bd97a1e2f65e38f7d977820f65d7c83d934ff26fca86f166000000007ce950c296595985164cb20a20b168a268166 ([]))
private theorem op1:oiO 560 10 7 122000 46067 757062 1567 1870161435098350623611:=by
 have hp:opk 560 10 7 122000 46067 757062 1567 0 6178133 orO=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev orZ:=hQb 560 10 7 122000 46067 46067 46067 7 7 757062 1567 1870161435098350623611
private theorem oqE:orZ 1310710 1684073 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 62 0 0 2 0xf871a21bcc44d61c8499b268f52a133b3bbe57149e18ce22) Kq
private theorem oqF:orZ 1684073 1891268 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 2 0x208ee966b70354f00dc39b786fdfc3897824fc3d86b1b27f4) Kq
private theorem oqG:orZ 1891268 2078539 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 3 0x43d497b748bbc83c1607edd2a1c78fb72d374dcd8af3edd510972e0508dee5380559e2cfd) Kq
private theorem oqH:orZ 2078539 2252527 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 3 0x4659fa86addff33310c897bba2c9b127d7c00a8f883431ed1131373055cd2cd303fa0b582) Kq
private theorem oqI:orZ 2252527 2426515 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 4 0x91be29fd8eecfcbc17928349489919916b7ccf390ba92f7c23e4d7ad7593835585947c8151c17acd3e03ba75c2b231484) Kq
private theorem oqJ:orZ 2426515 2600503 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 4 0x96c7dc7ca22925240dd3d71b4b1e55b2ccac645a06c9d9652527851325013b7d8324d175d262c267151fbc6a417a5bc28) Kq
private theorem oqK:orZ 2600503 2770225 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 4 0x9bb2c371765ba61a049522984d52cb0e8b231bb0020a6e1e2667ba502206fdcc80d525c4530560bfbde26cf7c052868fc) Kq
private theorem oqL:orZ 2770225 2913893 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 4 0x9fe498a2c564f70800163b324fc4b7e11a6f5006000b11b2e7945b4a8f94547c8005747f33a182033589675a40aaaf8f8) Kq
private theorem oqM:orZ 2913893 3006970 0 7:=
 shortAgreeF (xs:=hWN 121990 1567 63 0 0 3 0x515099243d3133f4000b787e687e0e01ca5412190005b15c541b9e7cf5a997268002cf7c0) Kq
private theorem oqN:orZ 3006970 3030693 0 7:=
 shortAgreeF (xs:=[⟨116760,1567,3030692,5884504742517600310,0⟩]) Kq
theorem or9:oiP 560 10 7:=⟨122000,46067,757062,1567,1870161435098350623611,op1,(((oqE.join oqF).join (oqG.join (oqH.join oqI))).join ((oqJ.join oqK).join (oqL.join (oqM.join oqN))))⟩
end
section
private def orQ:List Node:=hWO 91 0 9 18 64 1 7143825 0x190c85cb1915b962049724d2bcb8e82c2eafcc3b94b5eb1525d20057391dcad9d4b892104018fa222d60fa5c9a0165ca28165ea961ae54a585c685ddb94e961723d7b4bab6532ea4e38b8b9613161c184031320dca1004b90cb0200648622cf01f5c913555c966945e6af6ee4c78d5c4986b2f125c45d23870ba450097884572e8feb85d1ebe4bc3a9797470042e8d5905d19818bc300e1745ab32e8ab605e13ec8ba251117444e22f07dac5d0e494ba19b49742ddf2f04f9c5d087e4ba0e20978044a2e800005d00000bc0000174c8622e98ba25c (hWO 92 42608 10 20 40 17508 12113931 0x223a5ff688c14fda225b3f68869afda20e6bf688068fda1f407f687742fd61d5fff687158fda1b397f68681ffda18bf7f685d78fda155bbf585116fda1287bf684293fda0e97ff683171fda09ed3f681b07fd604597f680494fd9fd9d7f67e6dffd9f567bf67c276fd9eaceff57955dfd9deae7f675ccffd8d3b41cd29f705c400000001f277454a481971143ba2e0282785d ([]))
private theorem op4:oiO 560 12 7 122000 47394 737708 1420 2209900614074332613218:=by
 have hp:opk 560 12 7 122000 47394 737708 1420 0 7143549 orQ=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWx:=hQb 560 12 7 122000 47394 47394 47394 7 7 737708 1420 2209900614074332613218
private theorem oqT:hWx 1572852 1990186 0 7:=
 shortAgreeF (xs:=hWN 121988 1420 63 0 0 2 0x2335dd17202a7d7a9613cbc5315e57384836fdb44e31d5ac2) Kq
private theorem oqU:hWx 1990186 2346130 0 7:=
 shortAgreeF (xs:=hWN 121988 1420 63 0 0 4 0x97f879ad6998dc0e42d1e648caeb1b4b646864cf2788afb264df2c12124c39051374338832060772039dff2f4b39ffd35) Kq
private theorem oqV:hWx 2346130 2712698 0 7:=
 shortAgreeF (xs:=hWN 121988 1420 63 0 0 5 0x146dc1eaa1d9d34b05ea96479a12172cbec21e5083a9420f8cf63e1aec68a75131cc9c7da671d68f281d489f88e14bf9c3349bb7e25fc8bd348824ef19) Kq
private theorem oqW:hWx 2712698 3094659 0 7:=
 shortAgreeF (xs:=hWN 121988 1420 63 0 0 9 0x15ebdadd6a352f8d43c2f3882ae0fb6439df037f81d574a4f5676ee18dd5516c812eb80d6aaf03b1263caab3209f5ae42d5528277fd381d3f84eace0d2a93df5b9f9ed090826561d66d40a6673f024560312eaea6269bca0235826d6b30c556308b4b890f6c8912402c612a8701) Kq
private theorem oqX:hWx 3094659 3387245 0 7:=
 shortAgreeF (xs:=hWN 121988 1420 63 0 0 7 0x5c3cad6f57737d75000cebdb2dc05c28be298e0685b65df656b89eec283fe83a02c32573ab47f115b302480c81598dc695992e8ffcbfc8ecf0a4c43f6ac7b222da6ef909687e60e7c361586ba326190ac43dafd9d5) Kq
theorem osb:oiP 560 12 7:=⟨122000,47394,737708,1420,2209900614074332613218,op4,((oqT.join oqU).join (oqV.join (oqW.join oqX)))⟩
end
section
private def orP:List Node:=hWO 91 0 9 18 64 1 6836052 0x192d5dbb1f4fb7e2d736f4dee8b6eaf62e7040eb7cc01712267700576c5dbae3d6b79232e00918ea29658bdbda56a5ba30685dabd76df4f68dba9056b7cfee56f3ea3cb8b9832e25ab6b7ba6bb131cda80318465ba1ba2b78d0f40066f4e28f5e35bd19fa5b9701c5d6dc3edeccfe5b89cde2e92e745c2497cb846b917088712e106bc5c1f8dcb83cd217473ad2e0dca45c1a390b831b41705ddb2e0b07c5c14a4cb826a1174470d2e082725c0ed6cb81ab89702f7e2e053025c08ea4ba0c0717000002e000005c00000b80000170c76f2e189a45b (hWO 91 42646 10 20 40 17397 11885016 0x224bd3f08818afc21fc4ff087c75fc21e6b7f0876b8fc21ce3ff086e13fbe1b263f0868bdfc21926ff08602cfc216da3f085645fc213a93ef84abffc211113f083d3bfc20d65bf082d41fc2090abf08182efbe03d3ff080350fc1fd853f07e776fc1f5cfff07c53bfc1ebcd7ef79ab2fc1e0603f076524fc0d51cdcb2a3845bc00000001f6b6450a5af56f146472dc28bd85d ([]))
private theorem op3:oiO 560 11 7 122000 47094 738030 1328 2093439489465594444436:=by
 have hp:opk 560 11 7 122000 47094 738030 1328 0 6835777 orP=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev or0:=hQb 560 11 7 122000 47094 47094 47094 7 7 738030 1328 2093439489465594444436
private theorem oqO:or0 1441781 1900758 0 7:=
 shortAgreeF (xs:=hWN 121989 1328 63 0 0 3 0x442aa92a5c0107cf3d27403561cb5d7c43706e289e738df230639233115730e790d1a68c2) Kq
private theorem oqP:or0 1900758 2235452 0 7:=
 shortAgreeF (xs:=hWN 121989 1328 63 0 0 4 0x929d01a9d85e25ac63910e1dc828fef33f82081231483e6ce39deb63e6d3ab641bd401619165980700a5597e4db1e6c00) Kq
private theorem oqQ:or0 2235452 2562179 0 7:=
 shortAgreeF (xs:=hWN 121989 1328 63 0 0 5 0x1394c5c663aaa54f49da718829a878266f2fad7cc4dd3055d4c4a229447fc47f22cc9446ca59c4d4fbc4936fd1624807d52908d16b66545070c9230ae2) Kq
private theorem oqR:or0 2562179 2896875 0 7:=
 shortAgreeF (xs:=hWN 121989 1328 63 0 0 7 0x5377b9e9e212715b1e0b0cfaa972ff0a1db6eb5d0ed57454d49b174028f88bf748dab2622a2dbe0e4c73deafa45d5168d50db196037c76a1422aa66f5a8244777b9b63b379125215253d4174e8856f8fdca028118a) Kq
private theorem oqS:or0 2896875 3208969 0 7:=
 shortAgreeF (xs:=hWN 121989 1328 63 0 0 9 0x160bdc035c619ae4c0030f708afc6021350c087f235584979d75a272940c2f2491a6c0341eb6437a95c58c1f78d05efc5d58c83d754252f40c66aee91fab397d941f8bd90632d72a5cd5127cd67485c4031eeb71fb6a44c014167c8c478f55a83c34ffc4f786cd22d28792cb9b4) Kq
theorem osa:oiP 560 11 7:=⟨122000,47094,738030,1328,2093439489465594444436,op3,((oqO.join oqP).join (oqQ.join (oqR.join oqS)))⟩
end
section
private def orS:List Node:=hWO 1 0 9 18 64 1 8103052 0x1935778f1cadf1a724cbf75d8e45838d78e61d7c09333c61bbcd7c77067f8890dc2fc87dd83b1a23c6d095481165f6154f8be3a51f7c200ad00285d2f1ce715e33d3c180b5b548a4b0bf138e89821bfc4c11092f8e0a15f18c9745f6311b04ec7978d0eeb9095fc6c168e87c6c35578894c96091e9cc022cf98242d83008175608f7aac01ddbd8238e03006d30608cee6c018ae9822e78b005811608a47cc0134e58223af300423660878aac00dc358218953002bc26084bbec00816d820d3e30014dd6080a7ac000001820000300d2fb6099ebabf (hWO 96 43308 11 20 42 17416 12662209 0x47c5d42a8f3938531e0b70a63b3ca14c74a94298e5768531c2b50a6373ea14c6c264298d34b8531a00f0aa320ca14c61044298bb67853168850a62b23a14c521cc2989b34853122d90a621b2614c3e9bc2a86e8d8530c1750a61464a14c207642982e96853034b50a600fda14bf5904297cf82852f65190a9e3926149b2a39e52b021308000000007fe189215071184149be18214b8a18ca3978c1942ad183 ([]))
private theorem op6:oiO 560 14 7 122000 49762 788522 1512 2753890630195887528556:=by
 have hp:opk 560 14 7 122000 49762 788522 1512 0 8102777 orS=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev or1:=hQb 560 14 7 122000 49762 49762 49762 7 7 788522 1512 2753890630195887528556
private theorem oq2:or1 1834994 2633714 0 7:=
 shortAgreeF (xs:=hWN 121986 1512 63 0 0 6 0x2c8afaa6c401a9100c2505fe35e3cee437ebff1585e26e3e8ac83473259c963ac3b92e0b054ea332e5ee1fd511d2927b6292306eba6f9325b91844b3913e8b4b92f77a55d4a4a014b8) Kq
private theorem oq3:or1 2633714 3462474 0 7:=
 shortAgreeF (xs:=hWN 121986 1512 63 0 0 10 0x33e88c2f283b02c600369aa93994ff3ff23d3d79c16338940c996010bf8eb736809991e9be34e58204dd3a5b00a0c3c4bb0e27f8e9ce56c6e84a5f4a4b812589e53908e2a83b2e591cbd7e4236ef01009e1c168689dd43f1e26139be64138af042adf5404b3b97d4f5898553d056993764c530497a049295279) Kq
private theorem oq4:or1 3462474 3743797 0 7:=
 shortAgreeF (xs:=hWN 121986 1512 63 0 0 4 0xd9cfdc64941dfdd2001c901a6c6dddf08340bd2d000e2e90b5788468ee6716420006ef44da5a2770f2290f74805362e2f) Kq
theorem osd:oiP 560 14 7:=⟨122000,49762,788522,1512,2753890630195887528556,op6,(oq2.join (oq3.join oq4))⟩
end
section
private def orR:List Node:=hWO 1 0 9 18 64 1 7343339 0x19088f4f1633e92737cba751e231812df4a613aba930025dbb76ba7702374891242e4881976b1937a4d196c5d16885dd559bd3a66a7a54541f4e77afe91efb4ba5bb1631299af4dcbcfba0e3885d8a56ba708d874867ce2eb26c975789afa68a28c5cb3415d35b0fd36421ba44c88aec937e5d11d5aba2272574426b2e87f245c80158001eae9743ac9ae8705d5d0d62eba1970974302eae85aec5d0aad8ba13f7d7425232e844a25d07de2ba0e4dd7419b9ae82da65d04fa0ba087d1740e08ae807345d00000ba000017400002e8cb975d19208b9 (hWO 93 42893 11 20 42 16834 11932905 0x45810c068ab6680b1514701629f4e034514bc0589f4680b1377d0162685203449f8c0588fa280b11a3d01a2184202c405ec0587b0380b0edd301a1b8a602c3378c058612d80d0ad3d0161357602c21a440583a4680d0585701607b9e02c0826c058022880cfdcb1015f6a4202be33bc067abfb80af2109015dc6ca029ad131d52a7932ee000000007e5308d14bff9761477c1761469617ca22f8bb14041176 ([]))
private theorem op5:oiO 560 13 7 122000 48098 735328 1372 2374941089085759098159:=by
 have hp:opk 560 13 7 122000 48098 735328 1372 0 7343064 orR=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev or2:=hQb 560 13 7 122000 48098 48098 48098 7 7 735328 1372 2374941089085759098159
private theorem oqY:or2 1703923 2352936 0 7:=
 shortAgreeF (xs:=hWN 121987 1372 63 0 0 4 0x9cd8086b8136d8c25311f393ccb37dfd73570ed92f689206e5689822fa5a2f251ab40ff1f242101f562673460ed9ecbc3) Kq
private theorem oqZ:or2 2352936 2894820 0 7:=
 shortAgreeF (xs:=hWN 121987 1372 63 0 0 9 0x15ced27e4a063b1a86bac2be3acc7b96184b83ba44155ae2ed58331c7530e2f7e202aa335ea52178f5c4547e68fe537aa34f1d654fd3e629307d28edcba5d9bfcd9c4239da4a540f22d20d2c6a6cbfe07b24c9d3afe88cccd2a1cf75c89224cd4f34101d9452b8293a8a9a59af3) Kq
private theorem oq0:or2 2894820 3455021 0 7:=
 shortAgreeF (xs:=hWN 121987 1372 63 0 0 10 0x302b70af66a935b40736970597d8f94d4adc3451c3833d3b4bcf496b85f4b11ac26197b145d9de726443c416c128c8a69ae562c21a28cb4ef090628e8f6f4cc0fdafbf7d785db077c1b5b909e344d8b5922dd7c9bdd9e91569569b68bc166babcd6c8824b54b89441d0df5bbf5f60bf7eaf5f6ec5506dad1029) Kq
private theorem oq1:or2 3455021 3565521 0 7:=
 shortAgreeF (xs:=hWN 121987 1372 63 0 0 2 0x310c5e12d88f46828006ccfa18505fa5f30c5cda03bb59242) Kq
theorem osc:oiP 560 13 7:=⟨122000,48098,735328,1372,2374941089085759098159,op5,((oqY.join oqZ).join (oq0.join oq1))⟩
end
section
private def orT:List Node:=hWO 97 0 9 18 64 1 7974825 0x1a0d76233846c465cc38850e18c6f037b1318fcc44e38f2626e980380a0622f46cc412bfc01943b24d6c57621aeef62a358262ae79b1154a4e2297cbc450acf883f544c6ba60b125dc2c43ac83271c8c001190c6221aafc40d218016649a4cf44fe21190062969e2626c8ab10caa66209a1c3192a746323e3cc445a698c858d3110238631efa0c63b071887159318d6de6219a40c6308898c5b13310abee6313fb0c4255518c44ee3187db6620e584c619a49882db03184f8e63086bcc40df498c126f31000006300000c60000188d537319a31861 (hWO 98 44628 11 20 40 18582 13091105 0x1221c10d2437d21a4845ec3390793869208290d23f90219c7e344348f6138671e7590d23bb661a473cbc338e4258691bc610d2356da19c6871c348c760867182c70d22e2a61a456934338a4e4869133550d222d9219c3fff43486f4a8670c2310d213d061a41ccd433825b7869017210cdfc9e61a3ea28c347b0c08666e86a7a4aef68c3800000002063724a559b661c549846205209861 ([]))
private theorem op7:oiO 560 15 7 122000 50298 755178 1532 2887621960753414981561:=by
 have hp:opk 560 15 7 122000 50298 755178 1532 0 7974550 orT=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev or3:=hQb 560 15 7 122000 50298 50298 50298 7 7 755178 1532 2887621960753414981561
private theorem oq5:or3 1966065 2755425 0 7:=
 shortAgreeF (xs:=hWN 121985 1532 63 0 0 5 0x17540b0f0ac167a1045aa0b60b792099edc1eee922ed45fabda46bdc74c3828a31cc9dcd3ab9602cb19a41bce11449b6794b3f064c2b19987c85214a23) Kq
private theorem oq6:or3 2755425 3658560 0 7:=
 shortAgreeF (xs:=hWN 121985 1532 63 0 0 10 0x36f4c21a711ff6258006fa67fb1444e6b3851466800368736d51984a76f79cce0001a88d668cffbe6ae87ce95042ce708b38493b4537fdde7819644d31953900f2e668e3902230b10ec7120b2945a2ee1c0f179dc2620011a0a91e67510d2b7bdef03655309f6bb63e8635946e57b922e5af94b9d5048ab5769) Kq
private theorem oq7:or3 3658560 3922073 0 7:=
 shortAgreeF (xs:=hWN 121985 1532 63 0 0 4 0xe5d3cfce23815234001dec4c71fcb24fd501badd000ec6c8f86274b991aa60e4000744249bde61d8fadf0a75c0039167a) Kq
theorem ose:oiP 560 15 7:=⟨122000,50298,755178,1532,2887621960753414981561,op7,(oq5.join (oq6.join oq7))⟩
end
end
end aaa.adH
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace aaa.adH
open aap
section
private def orV:List Node:=hWO 1 0 8 18 64 1 5462319 0x115fd62696ee5ab3f4f9883b7188d8033a8babe6999bf920548c20e64c8a14bfe57dc9953fae5926e0bf997bdfe0026a0094fa3e64594f9391b18d542a968986be5a9a5c61ad10ca02adf97bd63e460a6315f05721c526f940d2a50ab0364658f7e57cf0f9249c5908ca663220fd8c83c4631fcd58c795f62004d00075de631c45d8c6c3c6319d418c6253631750d8c58256314bd58c4db66312471904301630f405880097000e0918c32a3630b4618c278463087998c07f563000018c000063000018c0000632af418ca8a462 (hWO 2 1469 10 20 44 8756 9492814 0x20883257821fa95e079ba56821d295e0791256821a595e07852568217195e07772568213595e0766e56820ef95e083225781d2495a081be5781cc295a080125781c4e95a07e0a5781bc195a07b965781b1395a02b5a57795fc959e3cb2577840595ddd1ba56769cc95dd5cb656748f095dcc9165671f3095ce13f92b2e93f3e4225482e25248320b70a0f81af7524c485e8632d0e03e0b1f74f700000000b10ccf8 ([]))
private theorem op9:Card 17 7 61000 25738 331573 656 308440036332474029735:=by
 have hp:aa1 17 7 61000 25738 331573 656 0 5461885 orV=true:=by decide+kernel
 refine rapidCard18 hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWy:=hQb 560 17 7 61000 25738 25738 25738 7 7 331573 656 308440036332474029735
private theorem ora:hWy 2228207 3320034 0 0:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 9 0x2b2db39b1392ada738042b2a8e1aba6aaa0a98cd59b88134c38aa6defa1768d307d6aee44baf1c71b6de65e6ff5dcb65d9158b622c703191891fe9c7392f061abf4f1c06e2548b7d93a8cb317ea984c72e7815a85ded45f4186ba8cd71d895e49fa9e6e816b01a89ce6c77f971273caff29222876a5a5f1) Kq
private theorem orb:hWy 3320034 4278625 0 0:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 8 0x8b6ff97e18ba1610d306d052582411f32f14ac512345023bf1469917fa7ceef1927d1ac084f538c63efe0fa46fed6534382a3b87f9968f602759d7ea66f20cce70706673cec9b7a5d1a07783137fb89a5d71735c8997557700ecd8d546917bce33e30a911cf444b46f19) Kq
private theorem orj:hWy 2228207 3320034 1 1:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 9 0x29f5b3a3d87d169e82042b2a8e1b126aaa6b964fb2b04134c38aa6a6fa1843068a602fbc4aaf1c71b2be66102c16b92dc4158b622c72419189ba126e79f7c61abf4f1ca762544bfcfb1a8eb17ea984c72df816334875a0163c6ba8cd71d9c5e4c582ac2c94e21a89ce6c7913712e8adeb3d231476a5a5f1) Kq
private theorem ork:hWy 3320034 4278625 1 1:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 9 0x2187fe1e357879bc134004149608457ed9743ce7dd48506b02d562087f25428c24c5afe0233ee8ef8a3fa08d9fc7c34541082f3c7b624ddf49fc9c1ff2f2c29bb32ce931f59e11ed7fa60e00cce5cebe4a9cd681766601199030b7b4909f6f1228e1c6725a730ead7d5c682fbbc0392c24899e844b43652) Kq
private theorem orl:hWy 2228207 3246448 2 2:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 8 0xa1e6b879d9f6872c02136c625beb05a528133709e8c944bafd14db35671da468e1742c415ab864aeec3948a9084ae604cc54ac91f0bd7e3346accbb12e4d180ac2ad730584e873114f834745ea9837add9df9989abdde18371dca09edf8336f09d9a631d2f0c75a538fe) Kq
private theorem orm:hWy 3246448 4278625 2 2:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 9 0x1d3dfe6f3a19ce59d681b4149607aefd5c1ef156e9cb2064fe3065e5bec817f197d414f021bdc96187af8acb8212e7e5440aaef68ee199d9cfbac12cc8b50283a22198f4f444bf1de16e9900c6e1a7de3fdc868ec9c2d73a1c3b36b1d59816fdf5bd513aa7930e4d3e6ce629b6c6b5f476c766043334191) Kq
private theorem orn:hWy 2228207 3222138 3 3:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 8 0x9a86b0d301b61ff954134c4a9e6947a3936be6427e9084b2f80a6b0266c95e79f1c96a8158b75b4eda592c9454dabaf554612c2d00bc462c37d79cd4c8af17eaac9f726d83a47815b2b30406ba937fad8d5ef9ff42ab4e1831a89ef5df8c174789a56edf998876a642f4) Kq
private theorem oro:hWy 3222138 4278625 3 3:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 9 0x1b73fe732c2047c219c1b4149606e7fcd66a35d039fe408cfc62fdd3de9a14f58dd4cb80213d39b27587808d946fad37450a6ed6a95f67d6ae3fa1e754b8c32b97b987f073826dcb6e7d77d0c2df471619dc5a3524b92aebf03ab627f28ef6f428715b98076b0e2d1f87e5ebb494e1dde8feb8042b2d44c) Kq
private theorem orp:hWy 2228207 3178323 4 4:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 7 0x2463a8c17624bd2f8cc4c307f529c4e8371dfcae27ad3140bbcb229eb98e7934d294f9c855ad663eb4464470670073a399184af66d2faf89095d7f321f2fc5f2a4d2acbc604e8685f7d75131aca30283b1d731c9117d33e7cc7625ffaa) Kq
private theorem orq:hWy 3178323 4278625 4 4:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 10 0x5e6ff8c13f529555b300105258179ff9f45e9d9823b841a406b2b63e7c02ef50e0ec5b008af9d9719a3e623ceac0d7b6142abc807e6cdf74491ea4e512f00a4eb098dbc5d44551378de3fd83239044876872d16ed371807300c0dd18b5e63c269cd54f62ab1c39b58812820ee67fc71b9dd9e810ecf27de323b097cd5ff74411c41b20bdc) Kq
private theorem orc:hWy 2228207 3167044 5 5:=
 shortAgreeF (xs:=hWN 60983 656 59 13 0 7 0x2083a7e4e22ae3e19d44c3053438b16807eb69ce8752a15cbb1ae65c19809b8d187f4e88552d3a2fa576410126e8b12ebd182aeb696e1b8831e672deb22205eaa211bc57e05153bfd2adcb01aca30283ca97325f44e4df758c7625ffaa) Kq
private theorem ore:hWy 3167044 4278625 5 5:=
 shortAgreeF (xs:=hWN 60983 656 59 12 0 10 0x243ffcf5946e0e1e8b0358292c11ebf8b77b0d8bc74bc19c02d1f983f794ebb6ce6609c111f2526d1ef9504465419f6980aaf151bea73b86bba026cf218051752ca975fd363b2f5c2204403238d839c2ce550d7e43b70a5e1ddb8d0f68ef062aee11bca3400e6d5700f8877181082619e3d7887673bd1db1afbb73e4bf130144131dfcd) Kq
private theorem orf:hWy 2228207 3178844 6 6:=
 shortAgreeF (xs:=hWN 60983 656 59 14 0 7 0x5cd6a35e8c6850e576130c2056cce6d03f66ace61bd8c2b976bc41ddf98c8e7ab4058294552d5d0542df22b966808eac8a8c157c50496ee26b1301c66f31117ca99ffd772c11cc1d64b07d3e359476be44e974b59029ca8451875a64c92) Kq
private theorem org:hWy 3178844 4278625 6 6:=
 shortAgreeF (xs:=hWN 60983 656 59 12 0 10 0x15f7fc697e036ee27c0008292c0b25f9ee8f64a92082c1a4069115fff7f6f92d45bcd96115f37d0b26f9a06968eb303980acf24251b57b9845e7d2ef31f05275630eedbd349ad10c8dac943238d27a7f2e55bbb928f85c34181b9453c49f090e030a83af040e6d5fb5258773c25d87ee270188767aa034a9b142b23111a3a6041b22b2e) Kq
private theorem orh:hWy 2228207 3268709 7 7:=
 shortAgreeF (xs:=hWN 60983 656 59 14 0 8 0x35f898951b5ee6d08363c0c800069e0b98211a4326130c0fd00000cfa9334d391750e2b574f0e000197cbe9da3c83dcc552d2b510003210f4924da48f98c157710c0006240b48531cf29f17ca916ec000c0df423186fa15c3594697864837adb6cf1bdae8d073a78958) Kq
private theorem ori:hWy 3268709 4278625 7 7:=
 shortAgreeF (xs:=hWN 60983 656 59 0 0 9 0x1fe7c4a4b41a90881ac14960fba91a529555dbc0cdff39f7b8b4b79ee2b473088f863c3c9dfcebbc04cf5056788751db67c2b37c6dba028ba6e60e90e7d9b3fa342418dc4c8c7237686535bd8690ecdb0f4380d13db90e5e918726a4559b82ec709f57b89043338188) Kq
theorem osg:n4J 560 17 7:=⟨61000,25738,331573,656,308440036332474029735,op9,((((ora.join orb).stack (orj.join ork)).stack ((orl.join orm).stack (orn.join oro))).stack (((orp.join orq).stack (orc.join ore)).stack ((orf.join org).stack (orh.join ori))))⟩
end
section
private def orU:List Node:=hWO 1 0 9 18 64 1 8131464 0x1a47b7d94b7463be5bd2eccc73ed4316e44a2b732e35a5f6c36cfec4ce498e6616c95e299f66f3ce5a9338b26d1b9fb57e97f50058801575e7da9bd8fb20ac0c860f825d39887d9e56fc88ef666491887ed1702fd86bf731b53b5937e96fec90f5cb0bce964b844df669153ec50143249a566412a82c82433992456e32085926410070c81eda1923aa6b206fc4640d456c81920d90003e8005ec7640b208c814cd59026dbb24476a64082eec80ef09921ab63202f5d640528ac808d41920e7d32010926400000c800001920000320daa9641b00cc7 (hWO 1 436 11 20 43 18114 12981963 0x284e2e5bd0210cb7a00ff96f3f71d2da7e8925bcfb30cb79f25e96f3d7fd2da7a6265bcf2534b79dd5596d3b3a12de74f265bce6a6cb79c43e96d37d8d2de6da725bcd5dc4b69a42d96f333772de6396a5bcbff44b69745196f2cac32de54bf25b4a16dcb792ed696f2314d2de3f8665b472474b78c5e096f147092dd10ae92d9c3081f70aef50c45985064cdd3f0fb1067e92c15e101926c82e7d8d6be8fb00000000 ([]))
private theorem op8:oiO 560 16 7 122000 51760 667388 1468 3220868018523440797282:=by
 have hp:opk 560 16 7 122000 51760 667388 1468 0 8131189 orU=true:=by decide+kernel
 refine opl hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oq8:hQb 560 16 7 122000 51760 51760 51760 7 7 667388 1468 3220868018523440797282 2097136 3280376 0 7:=
 shortAgreeF (xs:=hWN 121984 1468 63 0 0 7 0x6d7277111379b29f0e0c837df593db74525835f409b608ad7a2a455fc9663c7f462ae535ecca47e2b812bbe102f5645696406a9454c104fab1d4ab091b0df8ea8eece0d8291951f37575bbca2bdce6ce20bb259223) Kq
private theorem oq9:hQb 560 16 7 122000 51760 51760 51760 7 7 667388 1468 3220868018523440797282 3280376 4100349 0 7:=
 shortAgreeF (xs:=hWN 121984 1468 63 0 0 7 0x7db1d664d516665f000fa43f3e6bc4ed149fa9e18007bd663e8ec753dc1f5fc740a3bea2eef225ca9ad590caa0d9ceb15f4ff9aff6d2a3df505adf907b93fb880d670dbf78536be423c005fb613d63c3643db40004) Kq
theorem osf:oiP 560 16 7:=⟨122000,51760,667388,1468,3220868018523440797282,op8,(oq8.join oq9)⟩
end
end aaa.adH
section
end
end
end
end
