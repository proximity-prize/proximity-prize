import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row50T (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (go : (g-zd)%4=0)
    (prior : 0 ≤ 3*k-l-2*Z+a+4*d-2*o+9*i+zd) :
    0 ≤ 3*k-l-2*Z+a+6*d-3*o+(a%2)+10*i-2*b+2*zd := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; clear * - this;omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; clear * - this;omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega

  by_contra! bad
  have special : i=1 ∧ e=1 ∧ b=1 ∧ y=1 ∧ zd=0 ∧ a%2=0 ∧ 3*k+a+7=l+2*Z := by
    clear * - even bad prior ho hi hy hz par bs
    omega
  obtain ⟨i1,e1,b1,y1,zd0,ae,goal⟩:=special
  have high : 4≤ g := by
    have := at_node e1
    clear * - go y1 zd0 this
    split at this <;> omega
  have kstrong : m-1≤ k := by
    by_cases mm : 0< m
    · have := boost b1 (.inr mm)
      clear * - this i1;omega
    clear * - mm kk i1 hm even ae;omega
  have opos : -1≤ o := by clear * - ho dd i1 y1;omega
  have gap : 3*k+a+7+o ≤ 4*Z := by clear * - goal rel;omega
  have kn : 0≤ k := by clear * - even kstrong hm;omega
  have heavy : π₀=4*m+3 := by
    clear * - gap kstrong tight hp e1 i1 y1 hh hm opos kn
    omega
  have tlo : -m-1≤ T := by clear * - heavy ft;omega
  have pos : 0< Z := by clear * - gap kstrong hm ha opos;omega
  have alt := (pc pos).1
  have gm : a+o+4*g≤ m := by
    clear * - alt zd0 rl i1 tlo gap kstrong hm ha opos high tight heavy y1
    omega
  have low : θ-m<(m+1)/2 := by clear * - hθ gm ha hm high;omega
  have eq := po low
  clear * - low eq sharp hθ hq ho gm hm ha e1 i1 y1 opos high
  by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row50E (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v)
    (je : (o-l+2*zd-2*a)%4=0) (go : (g-zd)%2=0) :
    0 ≤ 9*k-l-2*Z+3*a+3*d-2*o-(a%2)+33*i-5*b+zd+8*v := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; clear * - this;omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; clear * - this;omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega

  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp;omega
  have vv : -π₀-1≤4*v := by
    clear * - ft ro eq hi pay
    by_cases su : U<0 <;> omega
  by_contra! neg
  have bad : 9*k-4*Z+3*a+d-y-(a%2)+33*i-5*b+zd+8*v < 0 := by
    clear * - neg rel ho;omega
  have k2 : k%2=0 := by clear * - even;omega
  have od : a%2≤1 := by omega
  have eb : e=0 ∨ e=1 := by clear * - hi;omega
  have ib : i=0 ∨ i=1 := by clear * - hi;omega
  have yb : y=0 ∨ y=1 := by clear * - hy;omega
  by_cases light : π₀≤2*m+a+3*i
  · have key : m=0 ∧ k= -2*i := by
      clear * - tight bad light vv kk k2 od bs dd hi hz hm;omega
    have low : 4*v≥ -a-3*i ∧ 4*Z≤ a+3*i ∧ a%2=i := by
      clear * - light key even vv tight hy hi;omega
    have dn : 0≤ d := by clear * - low fee hy hi ha; omega
    have same : d=0 ∧ zd=0 ∧ y=1 ∧ a+3*i=4*Z ∧ l=2*Z-o := by
      clear * - neg low ho key hz bs hy dn rel
      omega
    clear * - neg low fee rel ho key dn hi hz bs ib same ha je
    rcases ib with rfl|rfl <;> omega
  have heavy := sq.resolve_left light
  have pm : 0< m := by clear * - heavy light ha hi;omega
  have tt : -m-i ≤ T := by clear * - heavy ft hi;omega
  have zz : Z≤ m+i := by clear * - heavy tight hi hy;omega
  have price : 4*R+4*T-8 ≤ 8*v := by clear * - eq pay;omega
  have top : k+2*i=m := by
    clear * - bad kk price zz tt rl az dd hi hy bs hz tight heavy
    by_cases dn : d<0 <;> omega
  have eb0 : b=0 := by
    clear * - boost bs top hm hi hp heavy ha;omega
  have rem : 4*(m+i-Z)+(4*R+m+2*i+2*a)+4*(T+m+i)+a-a%2+d-y+5*i+zd < 8 := by
    clear * - top price bad eb0;omega
  have rr4 : (4*R+m+2*i+2*a)%4=0 := by clear * - top even;omega
  have two : m≥2 := by clear * - top pm even;omega
  have edge : a=1 → i=0 → y=1 → 0< g := by
    intro h h0 y1
    have e1 : e=1 := by
      by_contra mn
      have := pe pm (by clear * - two h h0 mn hi;omega)
      clear * - this even top h h0 mn hi;omega
    have := at_node e1
    clear * - this y1;split at this <;> omega
  have vb : -m-i ≤ v := by clear * - heavy vv hi;omega
  have alt : Z=0 ∨ Z≤ -R ∨ Z≤ -g-T := by
    by_cases pos : 0< Z
    · have := (pc pos).1
      clear * - this hz; omega
    · clear * - pos z0;omega
  have nd : 0≤ d-y+5*i+zd+a-a%2 := by
    by_contra! low
    have c0 : i=0 ∧ y=1 ∧ a≤1 ∧ d=0 ∧ zd=0 := by
      clear * - low az dd hi hy hz od;omega
    have gr0 : g≥2 := by
      by_contra! gn
      have gZ : g=0 := by clear * - c0 go g0 gn;omega
      have one1 : a=1 := by clear * - c0 two hu hθ ho gZ top even ha;omega
      exact gn.not_ge (by have := edge one1 c0.1 c0.2.1; clear * - this gZ;omega)
    rcases alt with z|zr|zt
    · have lm : m=2 ∧ T= -m ∧ 4*R+m+2*a=0 := by
        clear * - z c0 rem rl tt az two;omega
      clear * - lm eq ha c0;omega
    · have uu : m=2 ∧ a=1 := by
        clear * - c0 zr rl rem az two ha tt top even;omega
      have ne : R≥0 := by clear * - uu c0 pl gr0 hθ ho;omega
      clear * - c0 rem rl zr ne uu tt;omega
    · have eq0 : g=2 ∧ 4*R+m+2*a=0 ∧ T= -m := by
        clear * - c0 zt rl rem gr0 az tt;omega
      have lo : θ=5 := by clear * - hθ ho c0 eq0;omega
      by_cases over : θ-m<(m+1)/2
      · have := po over
        clear * - this c0 eq0 lo eq ha;omega
      clear * - over two c0 eq0 lo top even ha eq;omega
  have mid : m+2*i+2*a<4*Z := by clear * - nd top bad eb0 vb;omega
  have gr : Z+g+T≤0 := by
    have := (pc (by clear * - ha hm hi mid;omega)).1
    clear * - this mid rl hz; omega
  let w := 4*R+m+2*i+2*a
  have wn : 0≤ w := by unfold w;clear * - rl;omega
  have fb : w+4*(m+i-Z)+4*(T+m+i)+5*i+a-a%2+d-y+zd<8*(U%2) := by
    unfold w
    clear * - bad top eq pay eb0
    omega
  have clean : T= -m-i ∧ U%2=1 ∧ w≤7 ∧ Z≥ m+i-1 ∧ g≤1 := by
    clear * - fb wn nd gr tt zz g0
    clear_value w
    omega
  obtain ⟨td,eq1,w7,zt,g1⟩ := clean
  have ww : w=0 ∨ w=4 := by clear * - wn w7 rr4;unfold w at *;omega
  have sh : (w+3*m+2*i-2*a)%16=8 := by unfold w; clear * - eq1 eq td;omega
  have pr : (2*m≤ w ∧ 3*m≤4*d+2*y+4*g) ∨ 4*d+2*y+4*g=m+w := by
    unfold w
    by_cases q : θ-m<(m+1)/2
    · have eq := po q
      right; clear * - eq hθ ho;omega
    · left;clear * - q pl ho hθ;omega
  have sx : 4*d+4*y-4*g-2*a-w+m+2*i≤0 ∨ 2*y-8*g-w+2*m+2*e-2≤0 := by
    unfold w
    clear * - sharp hq hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos; omega
      omega
    · left;omega
  have endcost : w+4*(m+i-Z)+5*i+a-a%2+d-y+zd+(2*Z-o-l)<8 := by
    unfold w;clear * - neg eq pay td top eb0 ho;omega
  have mg : g+Z≤ m+i := by clear * - gr td;omega
  have front : i=1 → y=1 → g>0 := by
    intro u v
    have := at_node (by clear * - u hi;omega)
    clear * - this v;split at this <;> omega
  clear * - front endcost edge mg zz ww sh pr sx two je go rel ha hz dd od az hi hy fee g0 ho g1
  clear_value w
  rcases ww with rfl|rfl
  · have eqm : 4*d+2*y+4*g=m := by clear * - pr two;omega
    have gg : g=0 ∨ g=1 := by clear * - g0 g1;omega
    rcases gg with rfl|rfl
    · have eqf : a=4*d+3*y+i := by clear * - eqm sx hy two hi fee;omega
      have hd : d≥2 := by clear * - eqf eqm sh hy hi dd;omega
      clear * - hd eqf endcost zz hi hy hz rel od;omega
    · have sm : i=0 ∧ d≤4 ∧ a≤3 := by
        clear * - endcost go rel mg od az dd hz hi hy;omega
      have alt : a=4*d+3*y ∨ (y=0 ∧ d=0) := by
        clear * - eqm sm sx fee hi dd hy;omega
      clear * - eqm sm alt sh hy hi dd fee ha;omega
  · have sm : i=0 ∧ a≤5 ∧ g=0 := by
      clear * - endcost go rel mg zz od az dd hz hi hy g0 front;by_cases gg:g=0 <;> omega
    have em : m=2 := by
      clear * - endcost rel zz sm pr sx two hz dd hi hy od
      omega
    have ea : a=1 := by clear * - sh sm em ha;omega
    have ey : y=0 := by clear * - edge sm hy ea;omega
    have d2 : 2≤ d := by clear * - em sm pr ey;omega
    clear * - em sm ey ea d2 je go hz ho rel zz endcost;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row50P (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : k%2=0) (pay : R+T-(R+T)%2≤ v) :
    0 ≤ 6*k+3*a-(a%2)+20*i-2*b+4*v := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; clear * - this;omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; clear * - this;omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega

  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp;omega
  rcases sq with light|heavy
  · have vv : -2*π₀-2 ≤ 4*v := by clear * - ft ro hi pay;omega
    clear * - light vv hm kk ha az hi bs ft ro pay boost
    by_cases mm : 1≤ m
    · omega
    by_cases aa : 2≤ a
    · omega
    interval_cases a <;> rcases (show i=0 ∨ i=1 by omega) with x|x <;> omega
  have tt : -m-i ≤ T := by clear * - heavy ft hi;omega
  have vv : -5*m-6*i-2*a-4 ≤ 4*v := by clear * - tt rl pay;omega
  by_contra! neg
  have cut : m≤3 := by clear * - vv neg kk bs ha az;omega
  have par2 : m=0 ∨ m=2 := by clear * - vv neg kd bs ha az cut hm; omega
  rcases par2 with mm|mm
  · have aa : a=0 := by clear * - hp heavy mm hi ha; omega
    clear * - tt pay aa mm rl hi kk bs neg boost
    rcases (show i=0 ∨ i=1 by omega) with x|x <;> omega
  have key : a=1 ∧ i=0 ∧ R= -1 := by
    clear * - tt pay mm rl hi kk bs neg ha boost
    rcases (show i=0 ∨ i=1 by omega) with x|x <;> omega
  have st : θ=1 := by clear * - pl hu key mm;omega
  clear * - bo key st hθ hq g0 ho hy mm fee
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
