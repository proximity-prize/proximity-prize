import ProximityPrize.SubmissionBinaryLower.CompanionOrders51
import ProximityPrize.SubmissionBinaryLower.Local50F
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.Local49F
import ProximityPrize.SubmissionBinaryLower.Local49R
import ProximityPrize.SubmissionBinaryLower.Local49E
import ProximityPrize.SubmissionBinaryLower.Local49Q
import ProximityPrize.SubmissionBinaryLower.Local48F
import ProximityPrize.SubmissionBinaryLower.Local48R
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.Local47R
import ProximityPrize.SubmissionBinaryLower.Local47F
import ProximityPrize.SubmissionBinaryLower.Local47T
import ProximityPrize.SubmissionBinaryLower.Local47P
import ProximityPrize.SubmissionBinaryLower.Local47E1
import ProximityPrize.SubmissionBinaryLower.Local51E
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
def score (flag : Bool) (t : Route) (k l pole₀ a d o z i b zd v Ex rho H : ℤ) : ℤ :=
  match t with
  | .even => if flag then 9*k-l-2*pole₀+3*a+3*d-2*o-z+33*i-5*b+zd+8*v else 3*k-pole₀+a-z+10*i+3*v
  | .fourth => if flag then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 17*k-l-20*pole₀+5*a+10*d-3*o-3*z+56*i-8*b+zd+2*rho+4*H
  | .root41 => if flag then 10*k-2*l-10*pole₀+3*a+6*d-2*o-z+34*i-2*b+4*zd+2*v+H else 8*k-l-11*pole₀+5*a+11*d-2*o-3*z+27*i+15*zd+7*v+20*H
  | .tilt41 => if flag then 3*k-l-2*pole₀+a+4*d-2*o+9*i+zd else 3*k-l-2*pole₀+a+6*d-3*o+z+10*i-2*b+2*zd
  | .product => if flag then 12*k-l-6*pole₀+4*a-o-z+40*i-3*b+4*v else 6*k+3*a-z+20*i-2*b+4*v
  | .quotient => if flag then k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v else 7*k-4*l-2*pole₀+2*a+4*d-3*o+25*i-3*b+4*zd+2*v
  | .logarithm => k-l+d+5*i-b+zd+v
def bonus43 (flag : Bool) (t : Route) (k l pole₀ a d z i b zd v H rho T : ℤ) : ℤ :=
  match t with
  | .fourth => if flag then 9*k-12*pole₀+2*a+4*d-2*z+30*i+2*H else 25*k-32*pole₀+8*a+8*d-14*z+92*i-16*b+4*rho+12*H
  | .root41 => if flag then 3*k-l-3*pole₀+2*a+2*d-3*z+13*i-b+6*zd+3*v else 3*k-5*pole₀+2*a+4*d-2*z+13*i-2*b+7*zd+3*v
  | .product => if flag then 6*k+4*a+2*d-4*z+22*i-2*b+4*v else 3*k-2*pole₀+a-z+10*i+v
  | .tilt41 => if flag then 17*k-6*l+4*a-4*z+58*i+4*zd+8*v+4*T else 432*k-157*l+104*a+90*d+129*z+1564*i-478*b+348*v+69*rho
  | .even => if flag then 3*k-4*pole₀+2*a+2*d-4*z+12*i else 3*k+a+z+12*i-4*b+4*v
  | _ => 0
section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e
private theorem compactRoot51 (q t d i y a j : ℤ)
    (hj : j=0 ∨ j=2) (hi : 0≤ i ∧ i≤y ∧ y≤1)
    (hd : -i≤d) (ha : 0≤a) (fee : a≤4*d+3*y+i)
    (kt : q≤t) (ev : (t+2*a-2*i)%4=0)
    (ph : (q+i+2*d+y-a+2*j)%8=0)
    (cap : q+i+y≤a ∨ 3*q+2*y≤4*d+2)
    (neg : 8*t-13*q+5*a+9*d-y-3*(a%2)-2*i-7*j<0) : False := by
  rcases hj with hj|hj <;> subst j <;> by_cases h:i=0 <;> rcases cap with c|c <;>
    grind (liaSteps:=5000) -ring

set_option maxHeartbeats 5000000 in
private theorem root51 (p:Rows) (g0:0≤g) (gg:g=g₂) (yy:y=j)
    (node:e=1→y=if 0<g then 1 else 0)
    (H:ℤ) (hn:0≤H) (even:(k+2*a)%4=0)
    (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
    (pole:0<pole₀→l=2*pole₀-o)
    (loc51:(0<g→zd=0∧y=e)∧(0<zd→y=0))
    (flat:(R-T)%4=0)
    (rel:l≤2*pole₀-o) (odd:(o-l+2*zd-2*a)%4=0)
    (polar51:min (k+4*H) (2*a+4*R)≤θ-l ∧
      (k+4*H≠2*a+4*R→θ-l=min (k+4*H) (2*a+4*R)))
    (v:ℤ) (go:(g-zd)%2=0) (pay:g-zd-(g-zd)%4≤v) :
    0≤8*k-l-11*pole₀+5*a+11*d-2*o-3*(a%2)+27*i+15*zd+7*v+20*H := by
  have hθ:=p.wronskian
  have ha:=p.leading
  have hh:=p.middle
  have hf:=p.factor
  have hd:=p.second_factor
  have hm:=p.plane
  have hu:=p.plane_upper
  have kd:=p.determinant
  have hl:=p.companion
  have hq:=p.second_wronskian
  have hz:=p.denominator
  have hp:=p.quartic
  have ft:=p.fourth
  have pl:=p.polar_lower
  have po:=p.polar
  have pc:=p.second_companion
  have hy:0≤y∧y≤1:=by have h:=p.source;clear * - h;omega
  have hi:0≤ i∧i≤e∧e≤1:=by have h:=p.site;clear * - h;omega
  have kk:m≤k+2*i:=by clear * - kd;omega
  have dd: -i≤d:=by clear * - hd hf ha hh hi yy hy;omega
  have cy:0≤15*zd+7*v:=by
    clear * - hz g0 go pay
    by_cases small:g+zd≤1 <;> omega
  subst g₂ j
  by_contra! bad
  have pos:0<pole₀:=by
    have az : a%2≤a:=by clear * - ha;omega
    by_contra! z
    have special : y=1 ∧ a=0 ∧ i=0 ∧ k=0 ∧ d=0 ∧ l= -1:=by
      clear * - rel bad dd kk hm hn cy ha hd hi hy az z
      omega
    clear * - special odd loc51 hz hd
    omega
  have eq:=pole pos
  obtain ⟨p1,p2⟩:=pc pos
  have rl: -m-2*i-2*a≤4*R:=by clear * - pl hu hm;omega
  have h4:4*pole₀≤π₀+1-y:=by clear * - p2 ft hz hy;omega
  have gv:7*g-14≤15*zd+7*v:=by clear * - go pay hz;omega
  have cap:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
  have fee:a≤4*d+3*y+i:=by clear * - hf hh hd;omega
  have hard (heavy : θ-m < (m+1)/2) :
      y+m+i-a≤4*g ∨ m+e+(m+1)/2-2*d-1≤6*g := by
    have pol:=po heavy
    clear * - hq sharp pol hθ hd
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos;omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a-e+i)+1)/2 = 0 := by clear * - pos;omega
      rw [c] at sharp
      omega
  have jp : y=1 → (y-pole₀-a)%2=0 := by
    intro ys
    have zd0 : zd=0 := by clear * - hz loc51 ys;omega
    clear * - odd hd eq zd0
    omega
  have neg : 8*k-13*pole₀+5*a+9*d-y-3*(a%2)+27*i<0 := by
    clear * - cy bad hd eq hn;omega
  have az:a%2≤a:=by clear * - ha;omega
  have ke:k%2=0:=by clear * - even;omega
  rcases cap with cap|cap
  · have cut:6*(k+2*i)+7*a+36*d+5*i+9*y<13+12*(a%2):=by
      clear * - kk h4 neg cap;omega
    have t:k+2*i≤5:=by
      clear * - cut ha dd fee hi hy
      by_cases dn:d<0 <;> omega
    clear * - kk hm t dd hi hy ha fee even pos jp neg h4 cap ke cut az
    have small:k+2*i=0 ∨ k+2*i=2 ∨ k+2*i=4:=by omega
    rcases small with x|x|x <;> by_cases dn:d<0 <;> by_cases ai:a%2=0 <;> omega
  have zz:pole₀≤m+i:=by clear * - cap h4 hi hy;omega
  have tt: -m-i≤T:=by clear * - cap ft hi;omega
  rcases le_max_iff.mp p1 with rr|tt'
  · have r4:4*pole₀≤m+2*i+2*a:=by clear * - rr rl hz;omega
    clear * - hm g0 dd hi hy ha fee kd even pos node jp neg r4 zz
    by_cases it:i=0 <;> grind (liaSteps:=6000) -ring
  have hg:pole₀+g≤m+i:=by clear * - tt tt';omega
  have zero (z:g=0) (low:3*m+2*i≤4*d+2) : False:=by
    have yi:y+i≤1:=by clear * - node z hy hi;subst g;norm_num at node;omega
    have d2:d≤2:=by clear * - yi low neg hg z kk az ha hy hi;omega
    have m3:m≤3:=by clear * - d2 low hi;omega
    clear * - hm m3 dd hi hy ha fee kk even pos yi jp neg hg z low az ke
    subst g
    interval_cases m <;> omega
  by_cases pol:θ-m<(m+1)/2
  · have dis:=hard pol
    by_cases z:g=0
    · rcases dis with da|dd'
      · clear * - az ha hi hy hg z kk neg fee da hm dd
        have dz:0≤d:=by clear * - da z hm hy fee;omega
        by_cases ys:y=0 <;> by_cases it:i=0 <;> omega
      exact zero z (by clear * - dd' z hi;omega)
    obtain ⟨zd0,ye⟩:=loc51.1 (by omega)
    have hr:=po pol
    have hlt:2*a+4*R<k+4*H:=by clear * - pol hr hn kd;omega
    have hpl:=polar51.2 (ne_of_gt hlt)
    rw [min_eq_right hlt.le] at hpl
    have Ze:pole₀=m+i-g:=by clear * - hpl hr eq hθ;omega
    have Te:T= -m-i:=by clear * - Ze tt tt';omega
    apply compactRoot51 (m-4*g) (k-4*g+2*i) d i y a (g%4)
    · clear * - go zd0;omega
    · clear * - ye hi;omega
    · exact dd
    · exact ha
    · exact fee
    · clear * - kk;omega
    · clear * - even;omega
    · clear * - flat Te hd hθ hr go zd0;omega
    · clear * - dis ye;omega
    · clear * - Ze zd0 bad eq hd pay hn;omega
  have mm:3*m≤4*d+2*y+4*g:=by clear * - hθ hd pol;omega
  by_cases z:g=0
  · exact zero z (by clear * - mm hy z node hi;subst g;norm_num at node;omega)
  clear * - z g0 dd hi hy pos neg hg kk az ha mm
  by_cases dn:d<0 <;> omega

set_option maxHeartbeats 9000000 in
private theorem fourth51 (p:Rows) (g0:0≤g) (gg:g=g₂) (yy:y=j)
    (node:e=1→y=if 0<g then 1 else 0)
    (H:ℤ) (hn:0≤H) (even:(k+2*a)%4=0)
    (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
    (pole:0<pole₀→l=2*pole₀-o)
    (loc51:(0<g→zd=0∧y=e)∧(0<zd→y=0))
    (flat:(R-T)%4=0)
    (bs:0≤b∧b≤ i) (hc:H+i≤1) (go:(g-zd)%4=0)
    (ang:(k+4*H-2*a-4*R)%8=0) (ti:(o+2*g-l-2*a-4*R)%8=0)
    (tp:0≤T+k+3*i) (ro: -π₀-1+e≤4*R)
    (boost48:b=1→(a=0∨0<m)→m+1≤k+2*i)
    (one:b=1→a=1→k= -2→0≤R) :
    0≤25*k-32*pole₀+8*a+8*d-14*(a%2)+92*i-16*b+4*R+12*H := by
  have hθ:=p.wronskian
  have ha:=p.leading
  have hh:=p.middle
  have hf:=p.factor
  have hd:=p.second_factor
  have hm:=p.plane
  have hu:=p.plane_upper
  have kd:=p.determinant
  have hl:=p.companion
  have hq:=p.second_wronskian
  have hz:=p.denominator
  have hp:=p.quartic
  have ft:=p.fourth
  have pl:=p.polar_lower
  have po:=p.polar
  have pc:=p.second_companion
  have bo:=p.leading_odd
  have pe:=p.parity37
  have hy:0≤y∧y≤1:=by have h:=p.source;clear * - h;omega
  have hi:0 ≤ i∧i≤e∧e≤1:=by have h:=p.site;clear * - h;omega
  have kk:m≤k+2*i:=by clear * - kd;omega
  have dd: -i≤d:=by clear * - hd hf ha hh hi yy hy;omega
  have rl: -m-2*i-2*a≤4*R:=by clear * - pl hu hm;omega
  subst g₂ j
  have fee:a≤4*d+3*y+i:=by clear * - hf hh hd;omega
  by_contra! bad
  have pos:0<pole₀:=by
    have az:a%2≤a:=by clear * - ha;omega
    clear * - bad dd kk hm hn hi ha bs rl even az
    have cut:24*m+6*a+16*i≤32*pole₀+14*(a%2)-1:=by
      clear * - bad kk rl hn bs dd;omega
    by_cases sm:a=1 <;> omega
  have eq:=pole pos
  obtain ⟨p1,p2⟩:=pc pos
  have h4:4*pole₀≤π₀+1-y:=by clear * - p2 ft hz hy;omega
  have cap:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
  have hard (heavy : θ-m < (m+1)/2) :
      y+m+i-a≤4*g ∨ m+e+(m+1)/2-2*d-1≤6*g := by
    have pol:=po heavy
    clear * - hq sharp pol hθ hd
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos;omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a-e+i)+1)/2 = 0 := by clear * - pos;omega
      rw [c] at sharp
      omega
  have split : pole₀+zd≤ -R ∨ pole₀+g≤ -T := by clear * - p1;omega
  have az:a%2≤a:=by clear * - ha;omega
  have ke:k%2=0:=by clear * - even;omega
  have ti0:(4*d+2*y+2*g-2*pole₀-k-4*H)%8=0:=by
    clear * - ti hd eq ang;omega
  have budget:24*m+25*(k+2*i-m)+6*a+8*d-14*(a%2)+40*i-16*b+12*H<32*pole₀:=by
    clear * - bad rl;omega
  have low : b=1→k+2*i=m→m=0 ∧ a≠0:=by
    clear * - boost48 hm;intro h u;by_contra! x
    have := boost48 h (by omega)
    omega
  rcases cap with cap|cap
  · have sm:8*m+25*(k+2*i-m)+2*y+12*H<8+2*i+14*(a%2):=by
      clear * - budget h4 cap fee bs; omega
    have sz:k+2*i=m ∧ (m=0 ∨ m=2):=by clear * - sm hm hn ke kk hy hi;omega
    have d6:4*d+7*m+5*y+12*H<9+2*i+14*(a%2):=by
      clear * - bad cap h4 fee ro hi bs kk;omega
    clear * - dd hi hy ha fee hn even pos bs hc one rl ro ft tp ang ti0 flat hz go loc51 node h4 bad cap split sm sz d6 low g0
    rcases sz with ⟨kt,m0|m2⟩
    · have kt0:=kt.trans m0
      clear kt
      subst m
      have kt:=kt0
      rcases split with rr|tt
      · have ai:a%2=i:=by clear * - even kt hi;omega
        have al:0≤a+4*R+3*i:=by clear * - ai ro cap hi;omega
        have dl: -R-i≤d:=by clear * - al fee hy;omega
        have cut: -4*R+8*(a+4*R+3*i)+32*(-R-pole₀)<4*i+16*b:=by
          clear * - bad dl hn ai kt;omega
        have fix:b=1 ∧ i=1 ∧ pole₀= -R ∧ zd=0 ∧ a+4*R+3*i=0:=by
          clear * - cut al pos hz rr hi bs ai
          omega
        have gp:g%4=0:=by clear * - go fix;omega
        have zz:pole₀=1∨pole₀=3:=by clear * - fix kt ang cut hn hc pos;omega
        clear * - fix kt zz one gp ti0 hy bad hn hc dl ai
        rcases zz with z|z
        · have:=one fix.1 (by omega) (by omega)
          omega
        have dd:d=2:=by clear * - fix kt z bad hn dl ai;omega
        omega
      · have t:T= -1 ∧ i=1 ∧ pole₀=1 ∧ g=0:=by clear * - tt kt hi g0 tp pos;omega
        have y0:y=0:=by clear * - node t hi;obtain ⟨_,_,_,rfl⟩:=t;norm_num at node;omega
        clear * - t y0 kt bad dd fee rl flat one bs hn ha even
        by_cases aa:a=1 <;> omega
    · have b0:b=0:=by clear * - low kt m2 bs hi;omega
      clear * - m2 kt b0 sm d6 even bad ro cap h4 hn hi hy ha fee dd ang
      by_cases it:i=0 <;> by_cases ys:y=0 <;> omega
  have zz:pole₀≤m+i:=by clear * - cap h4 hi hy;omega
  have tt: -m-i≤T:=by clear * - cap ft hi;omega
  rcases split with rr|tt'
  · have z4:4*pole₀≤m+2*i+2*a:=by clear * - rr rl hz;omega
    have sm:4*m+25*(k+2*i-m)+12*H<6*y+2*i+14*(a%2):=by
      clear * - budget z4 zz fee bs;omega
    have sz:k+2*i=m ∧ (m=0 ∨ m=2 ∨ m=4):=by clear * - sm hm hn ke kk hy hi;omega
    have mp:0<m:=by clear * - pos rr hz ro cap hm hi;omega
    have b0:b=0:=by clear * - low sz mp bs hi;omega
    clear * - mp sz b0 sm even bad ro cap hn hi hy ha dd ang rr hz z4 zz fee rl
    have cut:4*m+14*i+12*H<6*y+14*(a%2):=by
      clear * - sz b0 bad rl z4 zz fee;omega
    have base:m=2 ∧ i=0 ∧ H=0 ∧ a%2=1:=by clear * - cut sz mp even hn hi hy;omega
    have fix:pole₀=2 ∧ R= -2 ∧ a=3:=by clear * - base sz rr hz z4 bad dd zz ro cap b0 hi;omega
    clear * - base fix ang sz
    omega
  have hg:pole₀+g≤m+i:=by clear * - tt tt';omega
  by_cases pol:θ-m<(m+1)/2
  · have hr:=po pol
    have dis:=hard pol
    have cut:25*(k+2*i-m)+32*(m+i-g-pole₀)+3*(4*d+12*g-3*m)+6*a+2*y+8*i+12*H<14*(a%2)+16*b:=by
      clear * - hr hθ hd bad;omega
    have tight:k+2*i=m ∧ pole₀+g=m+i:=by
      clear * - dis fee cut kk hg hi bs hy hn az ha
      rcases dis with c|c <;> omega
    have gg4:g%4=0:=by
      clear * - go g0 loc51
      by_cases pos:0<g
      · have:=(loc51.1 pos).1;omega
      omega
    have angle:(3*m-4*d-2*y+4*H)%8=0:=by clear * - ang tight hr hθ hd gg4;omega
    have parity:(a+i-y)%2=0:=by clear * - even angle tight;omega
    have b0:b=0:=by
      by_contra! bn
      have b1:b=1:=by clear * - bn bs hi;omega
      have mz:=(low b1 tight.1).1
      have gg:g=0:=by clear * - mz tight g0 hi pos;omega
      have y0:y=0:=by clear * - node gg b1 hi bs;subst g;norm_num at node;omega
      clear * - gg y0 b1 mz cut tight hn hr hθ hd ha one bs hi fee ang hc
      by_cases aa:a=1 <;> omega
    have uc:(4*d+12*g-3*m+2*y-4*H)%8=0:=by clear * - angle gg4;omega
    have neg:3*(4*d+12*g-3*m)+6*a+2*y+8*i+12*H<14*(a%2):=by
      clear * - cut tight b0;omega
    rcases dis with c|c
    · have bound:0≤4*d+12*g-3*m+2*a-2*i:=by clear * - c fee;omega
      have div:(4*d+12*g-3*m+2*a-2*i)%4=0:=by clear * - parity uc;omega
      have endpt:4*d+12*g-3*m+2*a-2*i=0 ∧ i=0 ∧ y=1 ∧ H=0:=by
        clear * - neg bound div parity hi hy hn
        by_cases ys:y=1 <;> by_cases it:i=0 <;> omega
      have eq:a=4*d+3:=by clear * - c endpt fee;omega
      clear * - endpt eq uc
      omega
    have bound:2*y≤4*d+12*g-3*m:=by
      have lo:2*e-2≤4*d+12*g-3*m:=by clear * - c;omega
      have cond:y=1→e=1:=by
        intro ys
        by_cases gp:0<g
        · exact (loc51.1 gp).2.symm.trans ys
        clear * - g0 gp pol hθ hd lo ys hi
        omega
      clear * - lo cond uc hy hi
      by_cases ys:y=1 <;> omega
    clear * - neg bound az ha hi hy hn parity
    by_cases ys:y=1 <;> by_cases it:i=0 <;> omega
  have lp:(m+1)/2-i≤a+2*R:=by clear * - pl pol;omega
  have u:0≤4*d+2*y+4*g-3*m:=by clear * - pol hθ hd;omega
  have v:0≤4*R-m+2*i+2*a:=by clear * - lp;omega
  have tight:k+2*i=m ∧ pole₀=m+i ∧ g=0:=by
    clear * - u v bad az ha hi hy bs g0 hn kk hg
    by_cases ao:a%2=0 <;> omega
  have m0:m≠0:=by
    intro mz
    have y0:y=0:=by
      clear * - node mz tight pos hi
      obtain ⟨_,_,rfl⟩:=tight
      norm_num at node
      omega
    have te:T= -1:=by clear * - tight tt tt' mz hi pos;omega
    clear * - mz tight pos hi bs y0 te ha fee bad flat even one v hn
    by_cases aa:a=1 <;> omega
  have b0:b=0:=by clear * - low tight m0 bs hi;omega
  have uf:4*d+2*y=3*m:=by
    clear * - tight u v ti0 bad hn ha b0 az hi hy ang
    by_cases ao:a%2=0 <;> omega
  have ye:y=1→e=0:=by
    clear * - tight node hi;obtain ⟨_,_,rfl⟩:=tight;norm_num at node;omega
  clear * - tight m0 hm uf v pe ye even bad hi hy az ha b0 hn
  by_cases ys:y=1 <;> by_cases it:i=0 <;> omega

set_option maxHeartbeats 12000000 in
private theorem tilt51 (p:Rows) (g0:0≤g) (gg:g=g₂) (yy:y=j)
    (node:e=1→y=if 0<g then 1 else 0)
    (H:ℤ) (hn:0≤H) (even:(k+2*a)%4=0)
    (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
    (loc51:(0<g→zd=0∧y=e)∧(0<zd→y=0))
    (flat:(R-T)%4=0)
    (bs:0≤b∧b≤ i) (hc:H+i≤1) (go:(g-zd)%4=0)
    (tp:0≤T+k+3*i) (ro: -π₀-1+e≤4*R)
    (boost48:b=1→(a=0∨0<m)→m+1≤k+2*i)
    (one:b=1→a=1→k= -2→0≤R)
    (polar51:min (k+4*H) (2*a+4*R) ≤ θ-l ∧
      (k+4*H ≠ 2*a+4*R → θ-l=min (k+4*H) (2*a+4*R)))
    (low51:l+o+2*min (zd+R) (g+T) ≤ 0)
    (v ξ ψ:ℤ) (xx:4*ξ=k+4*H-2*a-4*R) (yy':4*ψ=o+2*g-l-2*a-4*R)
    (lc:T-ψ%2≤v) (lv:T+ξ-ξ%2-ψ≤v) :
    0≤432*k-157*l+104*a+90*d+129*(a%2)+1564*i-478*b+348*v+69*R:=by
  have hθ:=p.wronskian
  have ha:=p.leading
  have hh:=p.middle
  have hf:=p.factor
  have hd:=p.second_factor
  have hm:=p.plane
  have hu:=p.plane_upper
  have kd:=p.determinant
  have hl:=p.companion
  have hq:=p.second_wronskian
  have hz:=p.denominator
  have hp:=p.quartic
  have ft:=p.fourth
  have pl:=p.polar_lower
  have po:=p.polar
  have bo:=p.leading_odd
  have pc:=p.second_companion
  have pe:=p.parity37
  have hy:0≤y∧y≤1:=by have h:=p.source;clear * - h;omega
  have hi:0≤ i∧i≤e∧e≤1:=by have h:=p.site;clear * - h;omega
  have kk:m≤k+2*i:=by clear * - kd;omega
  have vl:T-1≤v:=by clear * - lc;omega
  have vm:4*T+k+4*H-θ+l-4≤4*v:=by clear * - lv xx yy' hθ;omega
  have rl: -m-2*i-2*a≤4*R:=by clear * - pl hu hm;omega
  have dd: -i≤d:=by clear * - hd hf ha hh hi yy hy;omega
  have cap:π₀≤2*m+a+3*i∨π₀=4*m+4*i-e:=by clear * - hm hh hp;omega
  subst g₂ j
  have fee:a≤4*d+3*y+i:=by clear * - hf hh hd;omega
  have gp:g%4=0:=by
    clear * - go g0 loc51
    by_cases pos:0<g
    · have:=(loc51.1 pos).1;omega
    omega
  have ke:k%2=0:=by clear * - even;omega
  have kt:m+b≤k+2*i ∨ (b=1 ∧ i=1 ∧ m=0 ∧ k= -2 ∧ 0<a):=by
    clear * - boost48 kk hm hi bs ha
    by_cases h:b=1
    · by_cases z:a=0∨0<m
      · have:=boost48 h z;omega
      omega
    omega
  have tc: -m-i≤T ∨ -2*m-a-3*i-1≤4*T:=by clear * - ft cap hi;omega
  have hard (heavy : θ-m < (m+1)/2) :
      y+m+i-a≤4*g ∨ m+e+(m+1)/2-2*d-1≤6*g := by
    have pol:=po heavy
    clear * - hq sharp pol hθ hd
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos;omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a-e+i)+1)/2 = 0 := by clear * - pos;omega
      rw [c] at sharp
      omega
  have neg:v<T→v=T-1 ∧ (o-l-2*a-4*T)%8=4 ∧ k+4*H≤2*a+4*R:=by
    intro vt
    have z:ψ%2=1:=by clear * - vt lc;omega
    refine ⟨by clear * - vt vl;omega,by clear * - z gp yy' flat;omega,?_⟩
    by_contra! f
    have eq:=polar51.2 (by clear * - f;omega)
    clear * - eq f yy' hθ z
    omega
  have low51':l+o+2*R≤0 ∨ l+θ+2*T≤0:=by clear * - low51 hz hθ;omega
  by_contra! bad
  by_cases sm:l≤2*i
  · have low: -8≤k ∧ k≤9:=by
      clear * - fee sm tc kk kt bad dd hm hi hy bs ha vl rl
      rcases tc with c|c <;> rcases kt with h|h <;> omega
    have pay:0≤a+4*R+2*m+3*i+1-e ∨ (0≤4*R+4*m+4*i-2*e+1 ∧ -m-i≤T):=by
      clear * - ro cap ft hi;omega
    have node0:g=0→e=1→y=0:=by intro z e1;simpa [z] using node e1
    have pos:0<g→y=e:=fun h=>(loc51.1 h).2
    clear * - hm kk kt bad dd g0 gp hi hy bs ha fee sm tc vl rl low flat even tp hd one hn neg node0 pos low51' hθ pay
    by_cases vt:v<T
    · obtain ⟨ve,me,le⟩:=neg vt
      have cut:405*(k+2*i)+14*i+278*a+360*d+516*(a%2)+628*(2*i-l)+1392*(T+k+3*i)<1392+1912*b:=by
        linarith only [le,ve,bad,hn]
      have tiny:k+2*i=0 ∨ k+2*i=2:=by
        have upper:k+2*i≤5:=by
          clear * - cut kk kt dd hi bs ha sm tp hm tc fee hy
          rcases kt with u|u <;> rcases tc with c|c <;> omega
        have lim:k+2*i≠4:=by
          intro eq
          have odd:a%2=0 ∧ i=0 ∨ a%2=1 ∧ i=1:=by clear * - eq even hi;omega
          clear * - eq odd cut kk kt dd hi bs ha sm tp hm tc fee hy
          rcases odd with z|z <;> rcases tc with c|c <;> omega
        clear * - upper lim kk hm even;omega
      have loc:l+o+2*R≤0 ∨ (l+o+2*T≤0 ∧ (i=0 ∨ y=0)) ∨ l+o+8+2*T≤0:=by
        clear * - low51' g0 gp hθ node0 hi
        by_cases z:g=0
        · by_cases j:i=0
          · omega
          have:=node0 z (by omega);omega
        omega
      have wz:T+k+3*i=0 ∨ T+k+3*i=1 ∨ T+k+3*i=2:=by
        clear * - cut dd hi bs ha sm kk hm tp;omega
      have small:a≤9:=by clear * - cut fee dd hi bs ha sm kk hm tp hy;omega
      have r:4*R≥k-2*a:=by clear * - le hn;omega
      have py:l%2=y:=by clear * - me hd hy;omega
      clear * - py tiny wz cut small loc fee dd hi bs ha sm flat even one hd me r hy bad ve rl kt hm kk tc
      rcases tiny with tk|tk
      · have mz:m=0:=by clear * - tk hm kk;omega
        have ai:a%2=i:=by clear * - tk even hi;omega
        clear kt kk hm tc
        clear even
        rcases wz with t|t|t <;> by_cases it:i=0 <;>
          first | omega | interval_cases a <;> first | omega | by_cases yt:y=0 <;> by_cases dt:d=0 <;> omega
      · have fi:i=1:=by clear * - tk cut dd hi bs ha sm wz even;omega
        have ai:a%2=0:=by clear * - tk even fi;omega
        have mm:m≤2-b:=by clear * - kt tk;omega
        clear kt kk hm even
        rcases wz with t|t|t <;>
          first | omega | interval_cases a <;> first | omega | by_cases yt:y=0 <;> by_cases dt:d=1 <;> omega
    clear neg vl
    rcases kt with c|⟨b1,i1,m0,k2,ap⟩
    · have tiny:k+2*i≤2:=by
        clear * - bad c dd hi bs ha sm tc vt rl hy fee
        rcases tc with t|t <;> omega
      clear * - tiny c bad dd hi bs ha sm tc vt rl hy fee hm flat even tp
      have w:k+2*i=0∨k+2*i=2:=by clear * - c bs hm tiny even;omega
      rcases w with h|h <;> by_cases bt:b=0 <;> by_cases it:i=0 <;>
        first
        | omega
        | by_cases az:a=0 <;> by_cases tn:T≤ -2 <;> first
          | omega
          | have z:i=1 ∧ b=1 ∧ k=0 ∧ a=0 ∧ T= -2:=by omega
            have r:0≤R:=by clear * - z c rl;omega
            have r2:2≤R:=by clear * - z r flat;omega
            clear * - r2 z sm bad dd vt
            omega
    clear pay hn tc
    have aa:a≤5:=by clear * - bad b1 i1 m0 k2 dd sm tp vt rl even;omega
    have zz:g=0 ∧ y=0 ∨ 4≤g ∧ y=1:=by
      clear * - pos node0 g0 gp hi i1
      by_cases z:g=0
      · have:=node0 z (by omega);omega
      have:=pos (by omega);omega
    interval_cases a <;> rcases zz with c|c <;> by_cases te:T= -1 <;> omega
  have act:l≤2*m-θ+2*i:=by clear * - sm hl;omega
  have mp:0<m:=by clear * - sm act hu;omega
  have kb:m+b≤k+2*i:=kt.resolve_right (by clear * - mp;omega)
  by_cases pol:θ-m<(m+1)/2
  · have hr:=po pol
    have vm':4*T+k+4*H-θ+l-4*(ξ%2)≤4*v:=by clear * - lv xx yy' hθ;omega
    have cost:1038*(k+2*i-m-b)+82*b+140*(2*m-θ+2*i-l)+696*(T+m+i)+696*H+
        139*a+180*d+258*(a%2)+7*i+35*θ-7*m<696*(ξ%2):=by
      linarith only [bad,vm',hr]
    have cut:1038*(k+2*i-m-b)+82*b+696*(T+m+i)+696*H+
        139*a+180*d+258*(a%2)+7*i+35*θ-7*m<696*(ξ%2):=by
      linarith only [cost,act]
    have tt: -m-i≤T:=by
      rcases tc with c|c
      · exact c
      by_contra! fail
      have high:2*m+i+3≤a:=by clear * - c fail;omega
      have st:m+1≤θ:=by clear * - high fee hy hθ hd g0;omega
      have sn:0≤a%2 ∧ ξ%2≤1:=by clear * - high;omega
      have d0:0≤d:=by clear * - high fee mp hy;omega
      have small:m≤2:=by
        linarith only [cut,d0,hn,sn.1,sn.2,bs.2,hi.1,hi.2.1,hi.2.2,st,c,fail,tp]
      clear * - st pol small
      omega
    have keq:k+2*i=m+b:=by clear * - cut kb tt hn ha dd hi hu bs mp;omega
    have dis:=hard pol
    have node0:g=0→i=1→y=0:=by
      intro z i1
      simpa [z] using node (by clear * - hi i1;omega)
    have gy:0<g→y=e:=fun h=>(loc51.1 h).2
    have ax:4*ξ=3*m+b-2*θ+4*H:=by clear * - xx keq hr;omega
    have ff:(θ-m-i-a-2*T)%8=0:=by clear * - flat hr;omega
    have slim:82*b+696*(T+m+i)+696*H+139*a+180*d+258*(a%2)+7*i+35*θ-7*m<696*(ξ%2):=by
      clear * - cut keq;omega
    clear * - slim tt ax ff hu hn ha hi hy hθ hd fee g0 gp node0 gy bs mp pol dis dd hc
    by_cases dn:d<0
    · have fix:d= -1 ∧ y=1 ∧ i=1 ∧ a=0:=by clear * - dn dd fee hy hi ha;omega
      have gs:g=4∨g=8∨g=12∨g=16∨g=20:=by
        clear * - fix hθ hd gp slim tt hn bs hu g0 mp
        omega
      have tm:T+m+i=0∨T+m+i=1:=by clear * - fix slim tt hn bs hu mp;omega
      have hh:H=0:=by clear * - fix hc hn;omega
      clear node0 gy dis
      rcases gs with z|z|z|z|z <;> rcases tm with t|t <;> by_cases bt:b=0 <;> omega
    have tight:T= -m-i ∧ H=0 ∧ ξ%2=1 ∧ d≤3 ∧ a≤4:=by
      clear * - slim tt hu mp hn ha hi dn bs hd hθ hy g0
      omega
    have mm:(θ+m+i-a)%8=0:=by clear * - ff tight;omega
    have mod8:(3*a-3*i-10*d-5*y+b)%8=4:=by
      clear * - mm ax tight hθ hd gp
      omega
    have pay:82*b+139*a+180*d+258*(a%2)+7*i+35*θ-7*m<696:=by
      clear * - slim tight;omega
    have ys:y=1→i=1→4≤g:=by
      clear * - node0 g0 gp;intro h u;by_cases z:g=0 <;> omega
    have ez:i=1→y=0→g=0:=by
      clear * - gy g0 hi;intro h u;by_cases z:0<g <;> omega
    clear * - pay mm mod8 hu mp pol hn ha hi hy hθ hd fee g0 gp ys ez bs dn tight dis
    have ub:d≤3:=tight.2.2.2.1
    have au:a≤4:=tight.2.2.2.2
    clear tight
    have dn':0≤d:=by clear * - dn;omega
    have gg:g=0 ∨ g=4 ∨ 8≤g:=by clear * - gp g0;omega
    interval_cases d <;> by_cases it:i=0 <;> by_cases yt:y=0 <;>
      first | omega | interval_cases a <;> rcases gg with z|z|z <;> omega
  have lp:m-2*i-2*a≤4*R:=by clear * - pl pol;omega
  have up:3*m≤2*θ:=by clear * - pol;omega
  have ml:2≤m:=by clear * - up act sm;omega
  have tt: -m-i≤T:=by
    rcases tc with c|c
    · exact c
    by_contra! f
    have hi':2*m+i+3≤a:=by clear * - c f;omega
    have d0:0≤d:=by clear * - hi' fee ml hy;omega
    have y1:y≤1:=hy.2
    have az:0≤a%2:=by omega
    have wt:3≤k+2*i:=by clear * - ml tp f;omega
    have wt':4≤k+2*i:=by clear * - wt even;omega
    by_cases sm:m≤2
    · linarith only [bad,up,lp,c,act,vl,sm,wt',bs.2,hi.1,hi.2.1,hi.2.2,d0,fee,y1,az]
    have mt:3≤m:=by clear * - sm;omega
    linarith only [bad,up,lp,c,act,vl,mt,kb,bs.2,hi.1,hi.2.1,hi.2.2,d0,fee,y1,az]
  have cut:91*m+314*(2*θ-3*m)+628*(2*m-θ+2*i-l)+1728*(k+2*i-m-b)+
      1392*(v+m+i+1)+14*i+278*a+360*d+516*(a%2)<1392+184*b:=by
    linarith only [bad,lp]
  have fix:k+2*i=m+b ∧ v=T-1 ∧ T= -m-i:=by
    clear * - cut up tt vl kb act ha hi bs dd fee hy gp g0 hd hθ ml even flat bad lp sm
    by_cases dn:d<0
    · have z:d= -1 ∧ i=1 ∧ a=0 ∧ y=1:=by clear * - dn dd fee hy hi ha;omega
      have gm:4≤g:=by clear * - z hθ hd g0 gp up ml;omega
      have ms:m=4∨m=5∨6≤m:=by clear * - gm z hθ hd act sm;omega
      rcases ms with r|r|r <;> by_cases bt:b=0 <;> omega
    by_cases bt:b=0 <;> omega
  obtain ⟨ve,me,le⟩:=neg (by clear * - fix;omega)
  have slim:91*m+314*(2*θ-3*m)+628*(2*m-θ+2*i-l)+14*i+278*a+360*d+
      516*(a%2)<1392+184*b:=by clear * - cut fix;omega
  have d4:d≤3:=by clear * - slim up ml act hi bs ha;omega
  have d1: -1≤d:=by clear * - dd hi;omega
  have gap:2*m-θ+2*i-l=0∨2*m-θ+2*i-l=2:=by
    clear * - slim up ml act hi bs ha d1 me hθ
    omega
  have node0:g=0→i=1→y=0:=by
    intro z i1
    simpa [z] using node (by clear * - hi i1;omega)
  have gy:0<g→y=e:=fun h=>(loc51.1 h).2
  have gs:g=0∨g=4∨g=8∨g=12∨g=16:=by
    clear * - slim up ml act hi bs ha d1 hd hθ hy gp g0
    omega
  clear * - gs slim up ml act hi bs ha d1 d4 fix me even hθ hd g0 gp node0 gy fee hy dd gap flat lp le hn bad sm
  interval_cases d <;> by_cases it:i=0 <;> by_cases yt:y=0 <;>
    first | omega | rcases gap with gap|gap <;> by_cases bt:b=0 <;> omega

set_option maxHeartbeats 16000000 in
private theorem combine (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=g₂) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < g₂ then 1 else 0))
    (rel : l ≤ 2*pole₀-o) (par : l%2=y) (z0 : 0 ≤ pole₀)
    (boost48 : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2 ≤ k) (H : ℤ) (hn : 0 ≤ H)
    (Ex : ℤ) (ex : 0 ≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (ro : -π₀-1+e ≤ 4*R)
    (hc : H+i≤1) (hex : H≤ Ex)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (sharp41:0<g→m+i-e≤a+2*Q)
    (pole : 0< pole₀ → l=2*pole₀-o)
    (polar51 : min (k+4*H) (2*a+4*R) ≤ θ-l ∧
      (k+4*H ≠ 2*a+4*R → θ-l=min (k+4*H) (2*a+4*R)))
    (loc51 : (0<g → zd=0 ∧ y=e) ∧ (0<zd → y=0))
    (low51 : l+o+2*min (zd+R) (g+T) ≤ 0)
    (eq51 : zd+R≠g+T → l+o+2*min (zd+R) (g+T)=0)
    (zp51 : zd+R≠g+T → pole₀=max 0 (-(min (zd+R) (g+T)))) :
    0  ≤  15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧ a%2 ≤ o-d+i ∧
    ∀ (flag : Bool) (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
      t.point (g-zd) J W R T v → 0  ≤  score flag t k l pole₀ a d o (a%2) i b zd v Ex R H ∧
      0 ≤ bonus43 flag t k l pole₀ a d (a%2) i b zd v H R T := by
  have boost : b=1 → a=0 → m+1≤ k+2*i := fun h u => boost48 h (.inl u)
  have cheap : a%2 ≤ o-d+i := by
    have hh := p.middle
    have ha := p.leading
    have hf := p.factor
    have ho := p.second_factor
    have hs := p.source
    have hi := p.site
    clear * - hh ha hf ho hs hi yy
    by_cases hz : 0 < a <;> omega
  refine ⟨rowBase p bs g0 gg yy at_node rel par z0 boost tiny, cheap, ?_⟩
  intro flag t v J W je we pt
  constructor
  · cases t with
    | even =>
      obtain ⟨we0,rt,go,ju,U,eq,u⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      have prior := rowEven p bs g0 gg yy at_node rel par z0 boost tiny even
      have debt := noDebt40 p g0 gg yy (fun e => (at_node e).1) prior even sharp
      cases flag
      · exact row51EC (U:=U) p g0 gg yy loc51 zp51 pole (by clear * - je ju; omega) go
          (fun e => (at_node e).1) ro sharp even eq u
      · exact row50E (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even eq u (by clear * - je ju; omega) go
    | fourth =>
      obtain ⟨we0,_,flat,_,go,angle,til⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
      · exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
    | root41 =>
      obtain ⟨we0,flat,go,ju,pay⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact root51 p g0 gg yy (fun he=>(at_node he).1) H hn even sharp pole loc51 flat
          rel (by clear * - je ju;omega) polar51 v go pay
      · exact row47R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
    | tilt41 =>
      obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact row50T p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even go
          (row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv)
      · exact row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv
    | product =>
      have ke : k%2=0 := by clear * - we; omega
      have prior := cutProduct37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt
      cases flag
      · exact row50P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp ke pt
      · exact row47P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
    | quotient =>
      have even : k%2=0 := by clear * - we; omega
      have b1 := rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
      have b2 := cutQuotient37 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
      cases flag
      · exact row49Q p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even pt.1 pt.2
      · exact shortBound41 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
    | logarithm =>
      have dw : W-W%2-J-g+zd ≤ v := by
        have h : W-W%2-J-(g-zd) ≤ v := pt.2.1
        clear * - h
        omega
      exact rowLog p bs g0 gg yy at_node rel par z0 boost tiny v J W H hn je
        (by clear * - we; omega) pt.1 dw pt.2.2
  cases t with
  | fourth =>
    obtain ⟨we0,_,flat,_,go,angle,til⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact fourth51 p g0 gg yy (fun he=>(at_node he).1) H hn even sharp pole loc51 flat
        bs hc go (by clear * - angle we;omega) (by clear * - til je;omega) tp ro boost48 one
    · have c := row46FC p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
      change 0 ≤ 9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H
      linarith only [c]
  | root41 =>
    obtain ⟨we0,flat,go,ju,pay⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact row49R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
    · exact row46RB p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
  | product =>
    have ke : k%2=0 := by clear * - we; omega
    cases flag
    · have u := row50P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp ke pt
      have w := row47P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
      have ha := p.leading
      have hm := p.plane
      have hk := p.determinant
      change 0 ≤ 3*k-2*pole₀+a-a%2+10*i+v
      clear * - u w ha hm hk pole bs
      by_cases hp : 0 < pole₀
      · have hp' := pole hp
        omega
      · omega
    · exact product45 p yy bs ke (product41 p yy bs ke tp boost (fun e => (at_node e).1) ro pt)
  | even =>
    obtain ⟨we0,rt,go,ju,U,eq,u⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact row51EB (U:=U) p g0 gg yy bs boost48 ro sharp even eq u
    · exact row47E1 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq u
  | tilt41 =>
    obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    have hθ := p.wronskian
    cases flag
    · exact tilt51 p g0 gg yy (fun he=>(at_node he).1) H hn even sharp loc51 flat bs hc go tp ro boost48 one polar51 low51 v ξ ψ
        (by clear * - xe we; omega) (by clear * - ye je hθ; omega) lc lv
    · exact tiltplus45 p yy gg.symm g0 rel par even tp sharp (fun e => (at_node e).1) flat go H ξ ψ hn hc
        (by clear * - xe we; omega) (by clear * - ye je hθ; omega) lc lv
  | _ => exact le_rfl
end
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
noncomputable def exSites37 (D : KerD45Data) : Finset L :=
  (nativeExceptionalTwoSites D).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def exCredit37 (D : KerD45Data) (x : L) : ℤ :=
  if x∈exSites37 D then 1 else 0
theorem exSum37 (D : KerD45Data) (s : Finset L) :
    (∑ x∈s,exCredit37 D x) ≤ (B6407H16Total.nativeExceptional D:ℤ) := by
  unfold exCredit37
  rw [←Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  have sub : s.filter (·∈exSites37 D) ⊆ exSites37 D := fun _ h => (Finset.mem_filter.mp h).2
  have n := Finset.card_le_card sub
  have sz : (exSites37 D).card = B6407H16Total.nativeExceptional D := by
    unfold exSites37 B6407H16Total.nativeExceptional
    rw [Finset.card_map,nativeExceptionalTwoSites_fibre]
  exact Int.ofNat_le.mpr (le_trans n (le_of_eq sz))
private theorem highRoot37 {D : KerD45Data} (cap : ∀ i,D.k i ≤ 3) (x : L)
    (me : ord x (ext (planeMap Ndom))=1) (ix : squarePolarAllowance D x=0)
    (lead : 0 < ord x (ext (planeMap (D.gj 2)))) :
    1 ≤ exCredit37 D x + alphaThreeCredit D x := by
  have node : ∃ j : I, x=jK (BinaryIRSProfile.domain j) := by
    by_contra h
    have m := square_polar_order_locator_exterior x h
    exact one_ne_zero (me.symm.trans m)
  obtain ⟨j,hj⟩ := node
  have hi : 2 ≤ D.k j := by
    by_contra! h
    have e : x∈squarePolarLowNodes D :=
      Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hj.symm⟩
    rw [squarePolarAllowance,if_pos e] at ix
    exact one_ne_zero ix
  have nz : 0 ≤ exCredit37 D x := by unfold exCredit37; split <;> decide
  rw [alphaThreeCredit_at D j x hj]
  by_cases three : D.k j=3
  · rw [if_pos three]; omega
  have two : D.k j=2 := by have := cap j; omega
  rw [hj,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at lead
  have root : (D.gj 2).eval (BinaryIRSProfile.domain j)=0 :=
    (rootMultiplicity_pos D.g2_ne_zero).mp (by exact_mod_cast lead)
  have ex : x∈exSites37 D := Finset.mem_map.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,hj.symm⟩
  rw [exCredit37,if_pos ex,if_neg three]
  decide
theorem site {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<475595)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    let k := ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let l := -ord x (ext (nativeShiftedQuotient s q r))
    let pole₀ := max 0 (-ord x (ext (A.secondPhi B)))
    let i := squarePolarAllowance D x
    let a := ord x (ext (planeMap (D.gj 2)))
    let d := ord x (ext B.next)
    let o := ord x (ext A.layer.next)
    let b := orderOneCredit D x
    let zd := ord x (ext (planeMap B.den))
    let g := ord x (ext (planeMap A.G))
    (A.P≠0 → 0 ≤ 6*k-4*l-2*pole₀+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) ∧
    (A.P=0 →
      0 ≤ 15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧ a%2 ≤ o-d+i ∧
      ∀ (flag : Bool) (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a →
        2*W=ord x (ext (nativeDeterminantValue p q r))-2*a →
        t.point (g-zd) J W (ord x (ext R)) (ord x (ext T)) v →
        0 ≤ score flag t k l pole₀ a d o (a%2) i b zd v (exCredit37 D x+alphaThreeCredit D x) (ord x (ext R)) (alphaThreeCredit D x) ∧
        0 ≤ bonus43 flag t k l pole₀ a d (a%2) i b zd v (alphaThreeCredit D x) (ord x (ext R)) (ord x (ext T))) := by
  obtain ⟨e,m,piBound,data,sharp,right41,sharp41,me,pay,node,boost⟩ := native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
    Rn Tn Φn norm width cap primitive x
  have phin := (_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
  have ueq := congrArg ext (A.shifted_eq r p2 q2 r2 norm)
  rw [map_mul,map_pow] at ueq
  have uord := congrArg (ord x) ueq
  rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
  have bs := one_allowance6430 D x
  have fact := data.second_factor
  have src := data.second_source
  have g0 : 0 ≤ ord x (ext (planeMap A.G)) := by rw [extended_polynomial_order]; positivity
  have par : (-ord x (ext (nativeShiftedQuotient s q r)))%2 =
      ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
    clear * - fact src uord
    omega
  refine ⟨?_,?_⟩
  · intro Pn
    have cross := A.cross_eq B
    have Wn : ext (planeMap (A.cross B))≠0 := by
      intro z
      have aux := congrArg ext cross
      simp only [map_mul,map_pow,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at aux
      exact (_root_.map_ne_zero ext).mpr Pn aux
    have order : ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))) := by
      have h := congrArg ext cross
      simp only [map_mul,map_pow] at h
      rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
      rfl
    have pos : 0 ≤ ord x (ext (planeMap (A.cross B))) := by rw [extended_polynomial_order]; positivity
    have g1 : 0 ≤ ord x (ext (planeMap (A.secondG B))) := by
      rw [extended_polynomial_order]; positivity
    exact rowNonzero data bs g0 g1 node par (le_max_left _ _) (fun b z=>boost b (.inl z)) _ _ pos order (pay Pn)
  · intro Pzero
    obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩ := A.cross_zero_proportional B Pzero
    have uN := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
    have u0 : ord x (ext (planeMap (C u)))=0 := extended_constant_order x u
    have Gn : ext (planeMap A.G)≠0 := (_root_.map_ne_zero ext).mpr (nz _
      (fun z => qn ((IsFractionRing.injective K[X] E) (by
        have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
        rw [h,z,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]))))
    have Yn : ext (planeMap A.Y)≠0 := (_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
    have gEq : ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))) := by
      rw [Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
    have yEq : ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
      rw [Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
    have phiEq : ord x (ext (A.secondPhi B))=ord x (ext A.phi) := by
      rw [phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
    have rel : -ord x (ext (nativeShiftedQuotient s q r)) ≤
        2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next) := by omega
    have h0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
    have te : ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
        3*squarePolarAllowance D x ≥ 0 := by
      have low := native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
      change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
        ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
      clear * - low
      omega
    have nx (u:K[X]) (h:u≠0) : ext (planeMap u)≠0 := (_root_.map_ne_zero ext).mpr (nz u h)
    have gn:=nx _ (A.second_G_degree B bn width).1
    have zn:=nx _ B.den_ne
    have rn:=(_root_.map_ne_zero ext).mpr Rn
    have tn:=(_root_.map_ne_zero ext).mpr Tn
    have cn:=nx _ (C_ne_zero.mpr A.gamma_ne)
    have MN:=nx Ndom (fun h => (by decide : (0:ℕ) ≠ 2097152)
      (by simpa only [h,natDegree_zero] using B6407ExteriorNative.locator_degree))
    have loc:=locator51 x MN cn zn (nx _ (alphaY_separable B.coprime).ne_zero) gn
      (by
        have t:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
        simpa only [map_mul,map_add,map_pow] using congrArg (fun w=>ext (planeMap w)) t)
      (extended_constant_order x _) (by rw [extended_polynomial_order];positivity)
      data.denominator (gEq ▸ g0) data.second_source
    have pair:=ord51 x (mul_ne_zero zn rn) (mul_ne_zero gn tn) ((_root_.map_ne_zero ext).mpr Φn)
      (by rw [NativeAlphaData.secondPhi,map_add,map_mul,map_mul])
    rw [ord_mul x zn rn,ord_mul x gn tn,←gEq] at pair
    rw [←gEq,←yEq,me] at loc
    have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
    have un51:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
    have zn51:=nx _ (C_ne_zero.mpr B6407ExteriorNative.locator_structure.2.1)
    have an:=nx _ D.g2_ne_zero
    have qn':=nx _ qn
    have eq:=congrArg ext (native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm)
    simp only [map_add,map_mul,map_pow] at eq
    have tr:=ord51 x kn
      (mul_ne_zero (mul_ne_zero zn51 (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
      (mul_ne_zero qn' un51) eq
    rw [ord_mul x qn' un51,ord_mul x (mul_ne_zero zn51 (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
      ord_mul x zn51 (pow_ne_zero 2 an),ord_pow x an,ord_pow x rn,extended_constant_order] at tr
    have comb := combine data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) boost
      (by
        intro i0 m0 a3 h1 z1
        have f := data.factor
        have so := data.source
        have wr := data.wronskian
        have pol := data.polar_lower
        apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;> omega)
      _ h0 (exCredit37 D x+alphaThreeCredit D x)
      (add_nonneg (by unfold exCredit37; split <;> decide) h0)
      (fun he hi ha => highRoot37 cap x (me.trans he) hi ha)
      (by clear * - te; omega) right41
      (by
        unfold squarePolarAllowance
        split
        · rename_i low
          obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp low
          have l := (Finset.mem_filter.mp hj).2
          rw [alphaThreeCredit_at D j x hx.symm,if_neg (by omega)]
          decide
        · unfold alphaThreeCredit; split <;> decide)
      (by have z : 0 ≤ exCredit37 D x := by unfold exCredit37; split <;> decide
          exact le_add_of_nonneg_left z)
      (one_regular39 A qn r p2 q2 r2 Rn x) sharp sharp41 (by intro hp; clear * - phiEq uord hp; omega)
      (by clear * - tr; omega) loc
      (by have h:=pair.1;clear * - phiEq uord h;omega)
      (by intro ne;have h:=pair.2 ne;clear * - phiEq uord h;omega)
      (by intro ne;rw [pair.2 ne])
    refine ⟨comb.1, comb.2.1, ?_⟩
    intro flag t v J W je we pt
    exact comb.2.2 flag t v J W je (by rw [sub_add_cancel]; exact we) pt
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
