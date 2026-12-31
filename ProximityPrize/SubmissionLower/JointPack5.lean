import ProximityPrize.SubmissionLower.JointSegment
import ProximityPrize.SubmissionLower.GateMass7112
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
namespace Iris71.JointStep
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
structure Band where
 A:ℕ
 B:ℕ
 C:ℕ
 w:ℕ
 ρ:ℕ
 left0:Point
 right0:Point
 left1:Point
 right1:Point

namespace Band

def check4(f:ℕ→ℕ×ℕ):Bool:=
 let v₀:=(f 0).1-(f 0).2
 let v₁:=(f 1).1-(f 1).2
 let v₂:=(f 2).1-(f 2).2
 let v₃:=(f 3).1-(f 3).2
 let v₄:=(f 4).1-(f 4).2
 decide ((f 0).2≤(f 0).1∧(f 1).2≤(f 1).1∧(f 2).2≤(f 2).1∧(f 3).2≤(f 3).1∧(f 4).2≤(f 4).1 ∧
  13*v₀+36*v₂+3*v₄≤48*v₁+16*v₃ ∧
  64*v₁+64*v₃≤13*v₀+120*v₂+13*v₄ ∧
  3*v₀+36*v₂+13*v₄≤16*v₁+48*v₃)

def check4Z(f:ℕ→ℤ):Bool:=
 let v₀:=f 0
 let v₁:=f 1
 let v₂:=f 2
 let v₃:=f 3
 let v₄:=f 4
 decide (0≤v₀∧0≤v₄ ∧
  0≤ -13*v₀+48*v₁-36*v₂+16*v₃-3*v₄ ∧
  0≤13*v₀-64*v₁+120*v₂-64*v₃+13*v₄ ∧
  0≤ -3*v₀+16*v₁-36*v₂+48*v₃-13*v₄)

def Quartic(F:ℚ→ℚ):Prop:=
 ∃a b c d e:ℚ, ∀p,F p=a+b*p+c*p^2+d*p^3+e*p^4

private theorem check4Z_ok{F:ℚ→ℚ}{f:ℕ→ℤ}{p:ℚ}
  (hc:check4Z f=true)(hq:Quartic F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=(f i:ℚ))
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 have eq:(3:ℚ)*F p =
   3*(1-p)^4*(f 0:ℚ)+(1-p)^3*p*(-13*(f 0:ℚ)+48*(f 1:ℚ)-36*(f 2:ℚ)+16*(f 3:ℚ)-3*(f 4:ℚ):ℚ)
   + (1-p)^2*p^2*(13*(f 0:ℚ)-64*(f 1:ℚ)+120*(f 2:ℚ)-64*(f 3:ℚ)+13*(f 4:ℚ):ℚ)
   + (1-p)*p^3*(-3*(f 0:ℚ)+16*(f 1:ℚ)-36*(f 2:ℚ)+48*(f 3:ℚ)-13*(f 4:ℚ):ℚ)+3*p^4*(f 4:ℚ):=by
  obtain⟨a,b,c,d,e,hq⟩:=hq
  rw[←h 0 Dp,←h 1 Dp,←h 2 Dp,←h 3 Dp,←h 4 Dp]
  simp only[hq]
  norm_num
  ring
 simp only[check4Z,decide_eq_true_eq] at hc
 obtain⟨a,b,c,d,e⟩:=hc
 have ha:=(Int.cast_le (R:=ℚ)).mpr a
 have hb:=(Int.cast_le (R:=ℚ)).mpr b
 have h1:=(Int.cast_le (R:=ℚ)).mpr c
 have h2:=(Int.cast_le (R:=ℚ)).mpr d
 have h3:=(Int.cast_le (R:=ℚ)).mpr e
 push_cast at ha hb h1 h2 h3
 have hp₀:=sub_nonneg.mpr hp'
 have he:0≤3*F p:=by
  rw[eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
   (mul_nonneg (by positivity) ha) (mul_nonneg (by positivity) h1))
    (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h3))
     (mul_nonneg (by positivity) hb)
 linarith only[he]

theorem check4_ok{F:ℚ→ℚ}{f:ℕ→ℕ×ℕ}{p:ℚ}
  (hc:check4 f=true)(hq:Quartic F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=((f i).1:ℚ)-(f i).2)
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 refine check4Z_ok (f:=fun i=>((f i).1:ℤ)-(f i).2) ?_ hq ?_ hp hp'
 · simp only[check4,decide_eq_true_eq] at hc
   simp only[check4Z,decide_eq_true_eq]
   omega
 intro i hi
 push_cast
 exact h i hi

theorem Quartic.add{f g:ℚ→ℚ}(hf:Quartic f)(hg:Quartic g):
  Quartic (fun p=>f p+g p):=by
 obtain⟨a,b,c,d,e,hf⟩:=hf
 obtain⟨α,β,γ,δ,ε,hg⟩:=hg
 refine⟨a+α,b+β,c+γ,d+δ,e+ε,fun p=> ?_⟩
 dsimp only
 rw[hf,hg]
 ring

theorem quad4(x y z t v w g h:ℚ):
  Quartic (fun p=>mix p x y*mix p z t*mix p v w*mix p g h):=by
 let a:=x*z
 let b:=(y-x)*z+(t-z)*x
 let c:=(y-x)*(t-z)
 let d:=v*g
 let e:=(w-v)*g+(h-g)*v
 let f:=(w-v)*(h-g)
 refine⟨a*d,a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f,fun p=> ?_⟩
 dsimp[mix,a,b,c,d,e,f]
 ring

theorem quartic_eq{F G:ℚ→ℚ}(hq:Quartic F)(h:∀p,F p=G p):Quartic G:=
 (funext h) ▸ hq

def scale4(i x y:ℕ):=(4-i)*x+i*y

theorem scale4_eq{i:ℕ}(hi:i≤4)(x y:ℕ):
  (scale4 i x y:ℚ)=mix ((i:ℚ)/4) (4*x) (4*y):=by
 unfold scale4 mix
 push_cast [Nat.cast_sub hi]
 ring

def lowVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((x+y+D)*ω*den+S*ω*mass),
  (j*(S*ω+ω*x+ω*y+b*D)*den))

def highVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let α:=4*s+b
 let β:=4*δ+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((ω^3*x+α*ω^2*y+α*β*ω*D)*den+S*ω^3*mass),
  (j*(S*ω^3+α*ω^2*x+α*β*ω*y+α*β*b*D)*den))

def atTime(t₀ t₁ s δ lo j:ℕ)(P₀ P₁:Point)(i:ℕ):ℕ×ℕ:=
 let U:=scale4 i t₀ t₁
 let x:=scale4 i P₀.x P₁.x
 let y:=scale4 i P₀.y P₁.y
 let D:=scale4 i P₀.D P₁.D
 if t₁≤ s then lowVal s δ lo j U x y D else highVal s δ lo j U x y D


end Band
end Iris71.JointStep
namespace Iris71.JointStep.Band
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
def lowR(S b den lo j U X₀ Y₀ D E:ℚ):ℚ:=
 let ω:=U+b
 672*((X₀+Y₀+D)*ω*den+S*ω*(lo*U*U*E)) -
  j*(S*ω+ω*X₀+ω*Y₀+b*D)*den

def highR(S b α β den M j U X₀ Y₀ D:ℚ):ℚ:=
 let ω:=U+b
 672*((ω^3*X₀+α*ω^2*Y₀+α*β*ω*D)*den+S*ω^3*(M*U)) -
  j*(S*ω^3+α*ω^2*X₀+α*β*ω*Y₀+α*β*b*D)*den

private theorem q₂(x y z t:ℚ):
  Quartic (fun p=>mix p x y*mix p z t):=by
 simpa[mix] using quad4 x y z t 1 1 1 1

private theorem q₁(x y:ℚ):Quartic (fun p=>mix p x y):=by
 apply quartic_eq (q₂ x y 1 1)
 intro p
 unfold mix
 ring

theorem low4(S b den lo j U V x y g h D R E J:ℚ):
  Quartic (fun p=>lowR S b den lo j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R) (mix p E J)):=by
 let cost (x g D:ℚ):=(672*(x+g+D)-j*(S+x+g))*den
 let M:=672*S*lo
 apply quartic_eq (((q₂ (U+b) (V+b) (cost x g D) (cost y h R)).add
  (quad4 (U+b) (V+b) U V U V (M*E) (M*J))).add
  (q₁ (-j*b*D*den) (-j*b*R*den)))
 intro p
 dsimp only[mix,lowR,cost,M]
 ring

theorem high4(S b α β den M j U V x y g h D R:ℚ):
  Quartic (fun p=>highR S b α β den M j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R)):=by
 let c (U x:ℚ):=672*(x*den+S*M*U)-j*S*den
 let d (x g:ℚ):=(672*g-j*x)*α*den
 let e (g D:ℚ):=(672*D-j*g)*α*β*den
 let l:=U+b
 let r:=V+b
 apply quartic_eq ((((quad4 l r l r l r (c U x) (c V y)).add
  (quad4 l r l r (d x g) (d y h) 1 1)).add (q₂ l r (e g D) (e h R))).add
  (q₁ (-j*α*β*b*D*den) (-j*α*β*b*R*den)))
 intro p
 dsimp only[mix,highR,c,d,e,l,r]
 ring

theorem scale4_bound{i l m:ℕ}(hi:i≤4)(h:l≤ m):
  4*l≤ scale4 i l m∧scale4 i l m≤4*m:=by
 unfold scale4
 constructor
 · rw[show 4*l=(4-i)*l+i*l by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr
 · rw[show 4*m=(4-i)*m+i*m by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr

theorem min4{i l m t:ℕ}(hi:i≤4)(h:l≤ m)(ht:m≤t∨t≤l):
  min (scale4 i l m) (4*t)=scale4 i (min l t) (min m t):=by
 rcases ht with ht|ht
 · rw[min_eq_left ((scale4_bound hi h).2.trans (Nat.mul_le_mul_left 4 ht)),
    min_eq_left (h.trans ht),min_eq_left ht]
 rw[min_eq_right ((Nat.mul_le_mul_left 4 ht).trans (scale4_bound hi h).1),
  min_eq_right ht,min_eq_right (ht.trans h)]
 exact le_antisymm (scale4_bound hi (le_refl t)).1 (scale4_bound hi (le_refl t)).2

variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}

def live(p:ℚ)(x y:ℕ):ℚ:=mix p (4*x) (4*y)
theorem live_eq{i:ℕ}(hi:i≤4)(x y:ℕ):
  live ((i:ℚ)/4) x y=(scale4 i x y:ℚ):=(scale4_eq hi x y).symm

theorem low_cert{p:ℚ}(h:t₀≤t₁)(hs:t₁≤ s)(hd:t₁≤δ∨δ≤t₀)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤lowR 400000000 680000 (200*400000000^2*(4*δ)) lo j
   (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y)
   (live p P₀.D P₁.D) (live p (min t₀ δ) (min t₁ δ)):=by
 refine check4_ok (F:=fun p=>lowR 400000000 680000 (200*400000000^2*(4*δ)) lo j
  (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y)
  (live p P₀.D P₁.D) (live p (min t₀ δ) (min t₁ δ)))
  hc (low4 ..) ?_ hp hp'
 intro i hi
 simp only[atTime,if_pos hs,lowVal,lowR,live_eq hi,
  min_eq_left ((scale4_bound hi h).2.trans (Nat.mul_le_mul_left 4 hs)),min4 hi h hd]
 push_cast
<;>ring

theorem high_cert{p:ℚ}(h:t₀<t₁)(hs:s≤t₀)(hd:δ≤ s)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤highR 400000000 680000 (4*s+680000) (4*δ+680000)
   (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
   (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y) (live p P₀.D P₁.D):=by
 refine check4_ok (F:=fun p=>highR 400000000 680000 (4*s+680000) (4*δ+680000)
  (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
  (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y) (live p P₀.D P₁.D))
  hc (high4 ..) ?_ hp hp'
 intro i hi
 have h₀:=(scale4_bound hi h.le).1
 simp only[atTime,if_neg (not_le_of_gt (hs.trans_lt h)),highVal,highR,live_eq hi,
  min_eq_right ((Nat.mul_le_mul_left 4 hs).trans h₀),
  min_eq_right ((Nat.mul_le_mul_left 4 (hd.trans hs)).trans h₀)]
 push_cast
<;>ring

end
section
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}{p u:ℚ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem live_scale(p:ℚ)(x y:ℕ):
  live p x y=400000000*mix p (unitR x) (unitR y):=by
 unfold live mix unitR
 ring

theorem rate_le{j k:ℕ}(h:j≤k):unitR j≤unitR k:=by
 unfold unitR
 gcongr

theorem low_gate
  (hs:t₁≤ s)(hd':t₁≤δ∨δ≤t₀)(hd:0<δ)
  (hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (unitR P₀.D) (unitR P₁.D)) (mix p (unitR P₀.x) (unitR P₁.x))
   (mix p (unitR P₀.y) (unitR P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (rate_le h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hus:=hu₁.trans (rate_le hs)
 have h₄:mix p (unitR (min t₀ δ)) (unitR (min t₁ δ))=min u (unitR δ):=by
  rcases hd' with hd'|hd'
  · rw[min_eq_left (h01.le.trans hd'),min_eq_left hd',
     min_eq_left (hu₁.trans (rate_le hd')),he]
  rw[min_eq_right hd',min_eq_right (hd'.trans h01.le),
   min_eq_right ((rate_le hd').trans hu₀.le)]
  unfold mix
  ring
 have hq:=low_cert h01.le hs hd' hc hp hp'
 simp only[lowR,live_scale,h₄,he] at hq
 have hα:1≤(unitR s+170000/100000000)/(u+170000/100000000):=
  (le_div_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_left hα,if_pos hus,min_eq_left hus]
 unfold unitR at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 linarith only[hq]

theorem high_gate
  (hs:s≤t₀)(hds:δ≤ s)(hd:0<δ)
  (hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (unitR P₀.D) (unitR P₁.D)) (mix p (unitR P₀.x) (unitR P₁.x))
   (mix p (unitR P₀.y) (unitR P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (rate_le h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hus:=(rate_le hs).trans_lt hu₀
 have hud:=(rate_le hds).trans hus.le
 have hq:=high_cert h01 hs hds hc hp hp'
 simp only[highR,live_scale,he] at hq
 have hα:(unitR s+170000/100000000)/(u+170000/100000000)≤1:=
  (div_le_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_right hα,if_neg (not_le_of_gt hus),min_eq_right hus.le,min_eq_right hud]
 unfold unitR at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 by_contra! hgt
 linarith only[hq,mul_lt_mul_of_pos_right hgt hdq]

end
end Iris71.JointStep.Band
namespace Iris71.JointStep
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 1200000
private theorem drift{r α β γ α₀ β₀ γ₀ X₀ Y₀ Z₀:ℚ}
  (hr:0≤r)(hx:0≤X₀)(hy:0≤Y₀)(hz:0≤Z₀)(hx':X₀≤r)
  (hy':Y₀≤X₀^2)(hz':X₀*Z₀≤Y₀^2)(hz'':Z₀≤Y₀)
  (ha:0≤α)(hb:0≤β)(hg:0≤γ)
  (ha':α≤α₀)(hb':β≤β₀)(hg':γ≤γ₀):
  r-(1-α*r)*X₀-α*(1-β*r)*Y₀-α*β*(1-γ*r)*Z₀ ≤
   r-(1-α₀*r)*X₀-α₀*(1-β₀*r)*Y₀-α₀*β₀*(1-γ₀*r)*Z₀:=by
 have hp:Y₀≤r*X₀:=by
  linarith only[hy',mul_le_mul_of_nonneg_right hx' hx]
 have hq:Z₀≤r*Y₀:=by
  by_cases h:X₀=0
  · linarith only[h ▸ hy',hz'',mul_nonneg hr hy]
  have hx0:0<X₀:=lt_of_le_of_ne hx (Ne.symm h)
  by_contra! hgt
  linarith only[hz',mul_le_mul_of_nonneg_right hp hy,mul_lt_mul_of_pos_left hgt hx0]
 have h2:=mul_le_mul ha' hb' hb (ha.trans ha')
 have h3:=mul_le_mul h2 hg' hg ((mul_nonneg ha hb).trans h2)
 linarith only[mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hp),
  mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq),
  mul_le_mul_of_nonneg_right h3 (mul_nonneg hr hz)]

variable{u u₀ s δ b Q Q₀ r v z v₀ z₀ a T Δ:ℚ}

private theorem weaken_step{X₀ Y₀ Z₀:ℚ}
  (hc:ClockStep u s δ b Q r X₀ Y₀ Z₀)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hx':X₀≤r):
  ClockStep u₀ s δ b Q₀ r X₀ Y₀ Z₀:=by
 obtain⟨hx,hy,hz,hz'',hy',hz',h⟩:=hc
 refine⟨hx,hy,hz,hz'',hy',hz',?_⟩
 have hu':=hu₀.trans_le hu
 have den:u₀+b≤u+b:=by linarith
 have ha:min 1 ((s+b)/(u+b))≤ min 1 ((s+b)/(u₀+b)):=by
  gcongr
 have hg:b/(u+b)≤b/(u₀+b):=by gcongr
 have hβ:(if u≤ s then (1:ℚ) else (δ+b)/(u+b)) ≤
   (if u₀≤ s then 1 else (δ+b)/(u₀+b)):=by
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · linarith
  · apply(div_le_iff₀ (by positivity:0<u+b)).mpr
    linarith
  · gcongr
 have hc':=drift hr hx hy hz hx' hy' hz' hz'' (by positivity)
  (by split<;>positivity) (by positivity) ha hβ hg
 have hq':=hq₀.trans hq
 refine LE.le.trans ?_ (h.trans hc')
 gcongr

theorem weaken(hc:JointStep u s δ b Q r v z a T Δ)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hz:v₀-z₀≤v-z):
  JointStep u₀ s δ b Q₀ r v₀ z₀ a T Δ:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,hv⟩
 · exact Or.inl h
 have hX:X₀≤r:=by linarith only[hUr,he']
 refine Or.inr ⟨X₀,Y₀,Z₀,U,V,D,weaken_step hp hu₀ hu hs hd hds hb hq₀ hq hr hX,
  hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,?_⟩
 refine LE.le.trans ?_ hv
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only[hz])) _

theorem vanish(hc:JointStep u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (h:r≤Q*u*min u s*min u δ/δ∨a*r≤v-z∧T≤a):
  Δ≤0:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,_,hV,_,_,_,he,_,hZ,_,hv⟩
 · exact h
 rcases h with h|⟨h₁,h₂⟩
 · by_contra! hΔ
   have hg:gate u s δ b Q r 0 0 0:=by simpa[gate] using h
   have hX:=gate_le hp hu hs hd hds hb hr hR hg le_rfl
    (by norm_num) (by linarith only[hZ,hΔ])
   linarith only[hX,hU,he]
 have hL:T*U≤ max 0 (v-z-a*(r-U)):=
  le_max_of_le_right (by linarith only[h₁,mul_le_mul_of_nonneg_right h₂ hU.le])
 linarith only[pow_le_pow_left₀ (mul_pos hT hU).le hL 2,hv,mul_pos (pow_pos hT 2) hV]

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure LensData where
 s:ℕ
 δ:ℕ
 lo:ℕ
 z:ℕ
 a:ℕ
 T:ℕ

namespace LensData

variable{p:LensData}{u l m c:ℕ}{L:ℕ→ℚ}

def Good(p:LensData):Prop:=0<p.δ∧p.δ≤p.s∧0<p.T

def Steps(p:LensData)(u:ℕ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),JointStep (unitR u) (unitR p.s) (unitR p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (unitR (u+215000)) (unitR p.z) (unitR p.a) (unitR p.T)
  (L i-L (i+1))

def Zero(p:LensData)(u m:ℕ):Prop:=
 m*(200*100000000^2*p.δ)≤672*(p.lo*u*min u p.s*min u p.δ) ∨
 (p.a*m+672*p.z≤672*(u+215000)∧p.T≤p.a)

instance:Decidable (p.Zero u m):=by unfold Zero;infer_instance

theorem drop(h:p.Good)(hu:0<u)(hm:m≤672)(hl:p.Steps u L)
  (hz:p.Zero u m):L (672-m)≤L 672:=by
 rcases h with ⟨hd,hs,ht⟩
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 induction m with
 | zero=>simp
 | succ k ih=>
  have hzero:p.Zero u k:=by
   rcases hz with h|⟨h,g⟩
   · exact Or.inl ((Nat.mul_le_mul_right _ (Nat.le_succ k)).trans h)
   · exact Or.inr ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left p.a (Nat.le_succ k)) _).trans h,g⟩
  apply le_trans _ (ih (by omega) hzero)
  have hq:=hl (672-(k+1)) (by omega)
  rw[show 672-(k+1)+1=672-k by omega,
   show 1-((672-(k+1):ℕ):ℚ)/672=((k:ℚ)+1)/672 by
    rw[Nat.cast_sub hm];push_cast;ring] at hq
  have he:(k:ℚ)+1≤672:=by exact_mod_cast hm
  apply sub_nonpos.mp (hq.vanish (by unfold unitR;positivity) (hδ.trans_le hds)
   hδ hds (by norm_num) (by positivity) (by linarith) (by unfold unitR;positivity) _)
  rcases hz with h|⟨h,g⟩
  · left
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    unfold unitR
    rw[min_div_div_right (by norm_num:(0:ℚ)≤100000000),
     min_div_div_right (by norm_num:(0:ℚ)≤100000000)]
    push_cast at hq'
    have hd':(0:ℚ)<p.δ:=by positivity
    field_simp
    linarith only[hq']
  · right
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    push_cast at hq'
    unfold unitR
    push_cast
    exact⟨by linarith only[hq'],by gcongr⟩

def ringCost(f:Segment)(l m:ℕ):ℕ:=
 (m-l)*(f.left.D+f.right.D)

def charge(c:ℕ):ℚ:=4*(103/69200)*(c:ℚ)/(2*100000000)

def test(p:LensData)(u:ℕ):List (ℕ×Segment)→ℕ→ℕ→Bool
 | [],m,_=>decide (p.Zero u m)
 | (l,f) :: fs,m,c=>
  decide (l< m∧ringCost f l m≤c) &&
   f.good u p.s p.δ p.lo p.z p.a p.T l m &&
   test p u fs l (c-ringCost f l m)

theorem upper(h:p.Good)(hu:0<u)(hm:m≤672)(hl:p.Steps u L)
  {fs:List (ℕ×Segment)}(hc:p.test u fs m c=true):
  L (672-m)≤L 672+charge c:=by
 induction fs generalizing m c with
 | nil=>
  rw[test,decide_eq_true_eq] at hc
  exact(drop h hu hm hl hc).trans (le_add_of_nonneg_right (by unfold charge;positivity))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
  have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
  have hp:=Segment.sound hu (hd.trans_le hs) hd ht hlm hg
  have hh:=hp.sum hl (by unfold unitR;positivity) (hδ.trans_le hds) hδ hds
   (by norm_num) (by unfold unitR;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc] at hb
  unfold ringCost at hb
  rw[Nat.cast_mul,Nat.cast_sub hlm.le,Nat.cast_add] at hb
  unfold unitR at hh
  linarith only[hb,hh]
end LensData
end
section
open Finset
variable{m:ℚ}{tab:Layers m}{x y a b c d:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
def SumLimit(tab:Layers m)(x c:ℚ):Prop:=
 ∀w:ℚ,0≤w →
  ∑i∈range tab.n,min w (tab.R i)≤(w*x+c)*tab.scale

namespace SumLimit

private theorem min_shift(w r R:ℚ):
  min w R≤ min (min w r) R+(w-min w r)*(if r<R then 1 else 0):=by
 by_cases h:r<R
 · rw[if_pos h,min_eq_left ((min_le_right w r).trans h.le),mul_one]
   linarith only[min_le_left w R]
 rw[if_neg h,mul_zero,add_zero,min_assoc,min_eq_right (le_of_not_gt h)]

theorem step(h:SumLimit tab y c)(hxy:x≤y)(ha:0≤a)
  (hw:tab.Width a x):SumLimit tab x (c+(y-x)*a):=by
 intro w hw'
 have hs:=strip_upper tab.pos hw.1 hw.2
 have hd:=sub_nonneg.mpr (min_le_left w a)
 have hp:=h (min w a) (le_min hw' ha)
 calc
  _≤ ∑i∈range tab.n,(min (min w a) (tab.R i) +
    (w-min w a)*(if a<tab.R i then 1 else 0)):=
   sum_le_sum fun i _=>min_shift w a (tab.R i)
  _≤(min w a*y+c)*tab.scale+(w-min w a)*(x*tab.scale):=by
   rw[sum_add_distrib,←mul_sum]
   exact add_le_add hp (mul_le_mul_of_nonneg_left hs hd)
  _≤_:=by
   have hy:=mul_le_mul_of_nonneg_right (min_le_right w a)
    (mul_nonneg (sub_nonneg.mpr hxy) tab.pos.le)
   linarith only[hy]

theorem terminal(hw:tab.Width 0 x):SumLimit tab x 0:=by
 intro w h
 have hs:=strip_upper tab.pos hw.1 hw.2
 calc
  _≤ ∑i∈range tab.n,w*(if 0<tab.R i then 1 else 0):=by
   refine sum_le_sum ?_
   intro i hi
   split
   · rw[mul_one];exact min_le_left _ _
   rw[mul_zero]
   exact(min_le_right _ _).trans (le_of_not_gt (by assumption))
  _=w*∑i∈range tab.n,(if 0<tab.R i then 1 else 0):=(mul_sum ..).symm
  _≤w*(x*tab.scale):=mul_le_mul_of_nonneg_left hs h
  _=_:=by simp[mul_assoc]

theorem total(h:SumLimit tab x c):m≤x+c:=by
 have hg:m*tab.scale≤(1*x+c)*tab.scale:=by
  refine le_trans tab.total (le_trans ?_ (h 1 (by norm_num)))
  exact sum_le_sum fun i hi=>le_min (tab.upper i (mem_range.mp hi)) le_rfl
 simpa using le_of_mul_le_mul_right hg tab.pos

theorem mono(h:SumLimit tab x c)(hcd:c≤d):SumLimit tab x d:=by
 intro w hw
 exact(h w hw).trans (mul_le_mul_of_nonneg_right (by gcongr) tab.pos.le)

theorem line(h:SumLimit tab y c)(hxy:x≤y)
  (ha:0≤a)(hb:0≤b)
  (hw:∀t:ℚ,0≤t→t<1→tab.Width (mix t a b) (mix t x y)):
  SumLimit tab x (c+(y-x)*(1000001*a+999999*b)/2000000):=by
 let dx:=(y-x)/1000000
 let da:=(b-a)/1000000
 have hx:0≤dx:=by unfold dx;linarith only[hxy]
 have aux (k:ℕ) (hk:k≤1000000):
   SumLimit tab (y-k*dx) (c+dx*(k*b-k*(k+1)*da/2)):=by
  induction k with
  | zero=>simpa using h
  | succ k ih=>
   specialize ih (by omega)
   have hle:(k:ℚ)+1≤1000000:=by exact_mod_cast hk
   let t:ℚ:=1-((k:ℚ)+1)/1000000
   have h₀:0≤t:=by unfold t;linarith only[hle]
   have h₁:t<1:=by unfold t;linarith only[Nat.cast_nonneg (α:=ℚ) k]
   have hw':=hw t h₀ h₁
   rw[show mix t x y=y-((k:ℚ)+1)*dx by unfold mix t dx;ring] at hw'
   have hr:0≤ mix t a b:=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) ha) (mul_nonneg h₀ hb)
   have ht:=ih.step (by linarith only[hx]) hr hw'
   push_cast
   convert ht using 1
   unfold mix t da
   ring
 have hh:=aux 1000000 le_rfl
 push_cast at hh
 unfold da dx at hh
 convert hh using 1<;>ring

end SumLimit
end
end Iris71.JointStep
namespace Iris71.JointStep.Band
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def shape(f:Band):Segment:=
 ⟨f.A,f.B,f.C,f.w,f.ρ,f.left0,f.right0⟩

def free(f:Band)(l m:ℕ):Prop:=
 100000000*(l+1)≤672*f.left0.x∧100000000*m≤672*f.right0.x ∧
  100000000*(l+1)≤672*f.left1.x∧100000000*m≤672*f.right1.x

def ordered(f:Band):Prop:=
 (f.left0.x≤f.right0.x∧f.left0.y≤f.right0.y∧f.left0.D≤f.right0.D) ∧
 (f.left1.x≤f.right1.x∧f.left1.y≤f.right1.y∧f.left1.D≤f.right1.D)

variable{f:Band}{u p:ℚ}{t₀ t₁ s δ lo z a T l m j k:ℕ}

instance:Decidable (free f l m):=by unfold free;infer_instance
instance:Decidable (ordered f):=by unfold ordered;infer_instance

def good(f:Band)(t₀ t₁ s δ lo z a T l m:ℕ):Bool:=
 decide (δ≤ s∧0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000) &&
  f.shape.scaleAt f.left0 t₀ z a T (l+1) && f.shape.scaleAt f.left1 t₁ z a T (l+1) &&
  f.shape.scaleAt f.right0 t₀ z a T m && f.shape.scaleAt f.right1 t₁ z a T m &&
  (decide (f.free l m) ||
   (decide (((t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)∧f.ordered) &&
    check4 (atTime t₀ t₁ s δ lo (l+1) f.left0 f.left1) &&
    check4 (atTime t₀ t₁ s δ lo m f.right0 f.right1)))

def θ(u:ℚ)(t₀ t₁:ℕ):=(u-unitR t₀)/(unitR t₁-unitR t₀)
def blend(p:ℚ)(x y:ℕ):=mix p (unitR x) (unitR y)

private theorem temporal_plane{R S d e A B C ρ w r a z K t:ℚ}
  (hp:0≤p)(hp':p≤1)(he:mix p R S=u)
  {x y:ℚ}
  (h₀:plane r (a/t) ((R+215000/100000000-z)/t) x A B C ρ w K≤d)
  (h₁:plane r (a/t) ((S+215000/100000000-z)/t) y A B C ρ w K≤e):
  plane r (a/t) ((u+215000/100000000-z)/t) (mix p x y) A B C ρ w K≤ mix p d e:=by
 subst u
 have ht:=mix_le hp hp' h₀ h₁
 unfold mix plane at ht ⊢
 simp only[div_eq_mul_inv] at ht ⊢
 linarith only[ht]

private theorem unit_add(v:ℕ):unitR (v+215000)=unitR v+215000/100000000:=by
 unfold unitR
 push_cast
 ring

private theorem point_ok{P₀ P₁:Point}
  (h:0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000)
  (ht:0<T)(hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hl:f.shape.scaleAt P₀ t₀ z a T j=true)(hr:f.shape.scaleAt P₁ t₁ z a T j=true)
  (hc:(j:ℚ)/672≤blend p P₀.x P₁.x∨gate u (unitR s) (unitR δ)
   (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672) (blend p P₀.D P₁.D)
   (blend p P₀.x P₁.x) (blend p P₀.y P₁.y)):
  SupportAt u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (u+215000/100000000) (unitR z) (unitR a) (unitR T)
   (blend p P₀.D P₁.D) (blend p P₀.x P₁.x) (blend p P₀.y P₁.y)
   f.A f.B f.C (unitR f.ρ) (unitR f.w) (mix p P₀.d P₁.d):=by
 simp only[Segment.scaleAt,Bool.and_eq_true,decide_eq_true_eq] at hl hr
 obtain⟨⟨⟨hy₀,hD₀⟩,h00⟩,h01⟩:=hl
 obtain⟨⟨⟨hy₁,hD₁⟩,h10⟩,h11⟩:=hr
 obtain⟨ha,hb,hc',hρ⟩:=h
 have nn (i:ℕ):0≤unitR i:=by unfold unitR;positivity
 have hρ':f.shape.ρ≤100000000:=hρ
 refine⟨mix_nonneg hp hp' (nn _) (nn _),mix_nonneg hp hp' (nn _) (nn _),
  mix_sq hp hp' (nn _) (nn _) (nn _) (nn _) ?_ ?_,hc,
  by positivity,by positivity,by positivity,nn _,?_,nn _,?_,?_,
  mix_price hp hp' (by positivity) (by positivity) ?_ ?_⟩
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₀
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₁
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hρ
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hl:=Segment.plane_ok ht hρ' h00
   have hr:=Segment.plane_ok ht hρ' h10
   rw[unit_add,Nat.cast_zero,zero_div] at hl hr
   exact temporal_plane hp hp' he hl hr
 · have hl:=Segment.plane_ok ht hρ' h01
   have hr:=Segment.plane_ok ht hρ' h11
   rw[unit_add] at hl hr
   exact temporal_plane hp hp' he hl hr
 · change P₀.d^3*100000000≤108*f.A*f.B*f.C*P₀.D at hD₀
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₀
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · change P₁.d^3*100000000≤108*f.A*f.B*f.C*P₁.D at hD₁
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₁
   push_cast at hq
   unfold unitR
   linarith only[hq]

theorem theta_data(hu₀:unitR t₀<u)(hu₁:u≤unitR t₁):
  0≤θ u t₀ t₁∧θ u t₀ t₁≤1∧mix (θ u t₀ t₁) (unitR t₀) (unitR t₁)=u:=by
 have h:=sub_pos.mpr (hu₀.trans_le hu₁)
 refine⟨div_nonneg (sub_nonneg.mpr hu₀.le) h.le,(div_le_iff₀ h).2 (by linarith),?_⟩
 unfold mix θ
 field_simp
 ring

theorem sound(hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hs:0<s)(hd:0<δ)(ht:0<T)(hl:l< m)
  (hf:f.good t₀ t₁ s δ lo z a T l m=true):
  let p:=θ u t₀ t₁
  Span u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   (u+215000/100000000) (unitR z) (unitR a) (unitR T)
   (((l:ℚ)+1)/672) ((m:ℚ)/672)
   (blend p f.left0.D f.left1.D) (blend p f.right0.D f.right1.D)
   (blend p f.left0.x f.left1.x) (blend p f.right0.x f.right1.x)
   (blend p f.left0.y f.left1.y) (blend p f.right0.y f.right1.y)
   (mix p f.left0.d f.left1.d) (mix p f.right0.d f.right1.d)
   f.A f.B f.C (unitR f.ρ) (unitR f.w):=by
 simp only[good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
 obtain⟨⟨⟨⟨⟨⟨hds,h⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,br⟩:=hf
 obtain⟨hp,hp',he⟩:=theta_data hu₀ hu₁
 let p:=θ u t₀ t₁
 have hg {P₀ P₁:Point} {j:ℕ} (hreg:(t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)
   (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
   gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
    (blend p P₀.D P₁.D) (blend p P₀.x P₁.x) (blend p P₀.y P₁.y):=by
  rcases hreg with ⟨ha,hb⟩|ha
  · exact low_gate ha hb hd hu₀ hu₁ hp hp' he hc
  exact high_gate ha hds hd hu₀ hu₁ hp hp' he hc
 have hf' {P₀ P₁:Point} {j:ℕ} (ha:100000000*j≤672*P₀.x)
   (hb:100000000*j≤672*P₁.x):(j:ℚ)/672≤blend p P₀.x P₁.x:=by
  have hw:=mix_le hp hp' (Segment.free_ok ha) (Segment.free_ok hb)
  unfold mix at hw
  unfold blend mix
  unfold p
  linarith only[hw]
 dsimp only
 rw[←Nat.cast_one (R:=ℚ),←Nat.cast_add]
 refine⟨point_ok h ht hp hp' he h₀ h₁ ?_,point_ok h ht hp hp' he h₂ h₃ ?_,
  ?_,mix_nonneg hp hp' (by positivity) (by positivity),
  mix_nonneg hp hp' (by positivity) (by positivity),?_⟩
 · rcases br with ⟨hL,_,hR,_⟩|⟨⟨⟨hreg,_⟩,hc⟩,_⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · rcases br with ⟨_,hL,_,hR⟩|⟨⟨⟨hreg,_⟩,_⟩,hc⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · gcongr
   omega
 rcases br with ⟨hL,hM,hR,hN⟩|⟨⟨⟨hreg,hw⟩,hc⟩,hc'⟩
 · exact Or.inl ⟨hf' hL hR,hf' hM hN⟩
 refine Or.inr ⟨hg hreg hc,hg hreg hc',?_⟩
 obtain⟨⟨hxl,hyl,hDl⟩,⟨hxr,hyr,hDr⟩⟩:=hw
 dsimp only
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hh:0≤(if u≤unitR s then (1:ℚ)
   else (unitR δ+170000/100000000)/(u+170000/100000000)):=by
  split
  · norm_num
  unfold unitR
  positivity
 exact add_le_add (add_le_add (mix_le hp hp' (rate_le hxl) (rate_le hxr))
  (mul_le_mul_of_nonneg_left (mix_le hp hp' (rate_le hyl) (rate_le hyr)) hh))
  (mul_le_mul_of_nonneg_left (mix_le hp hp' (rate_le hDl) (rate_le hDr))
   (mul_nonneg hh (by positivity)))
end Iris71.JointStep.Band
namespace Iris71.JointStep.LensData
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
variable{p:LensData}{t₀ t₁ m c d:ℕ}{u:ℚ}{L:ℕ→ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
def Work(p:LensData)(u:ℚ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),JointStep u (unitR p.s) (unitR p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (u+215000/100000000) (unitR p.z) (unitR p.a) (unitR p.T)
  (L i-L (i+1))

def fee(f:Band)(l m:ℕ):=
 (m-l)*(f.left0.D+f.right0.D)

def fee'(f:Band)(l m:ℕ):=
 (m-l)*(f.left1.D+f.right1.D)

def fits(p:LensData)(t₀ t₁:ℕ):List (ℕ×Band)→ℕ→ℕ→ℕ→Bool
 | [],m,_,_=>decide (m=0∨0<t₀∧p.Zero t₀ m)
 | (l,f) :: fs,m,c,d=>
  decide (l< m∧fee f l m≤c∧fee' f l m≤d) &&
   f.good t₀ t₁ p.s p.δ p.lo p.z p.a p.T l m &&
   fits p t₀ t₁ fs l (c-fee f l m) (d-fee' f l m)

def timeMix(u:ℚ)(t₀ t₁:ℕ):=
 (u-unitR t₀)/(unitR t₁-unitR t₀)

theorem time_pos(hu:unitR t₀<u)(hu':u≤unitR t₁):
  0≤timeMix u t₀ t₁∧timeMix u t₀ t₁≤1:=by
 have h:=sub_pos.mpr (hu.trans_le hu')
 unfold timeMix
 exact⟨div_nonneg (sub_nonneg.mpr hu.le) h.le,(div_le_one h).mpr (by linarith only[hu'])⟩

theorem Work.narrow(hl:p.Work u L)(h:p.Good)(ht:0<t₀)(hu:unitR t₀<u):
  p.Steps t₀ L:=by
 rcases h with ⟨hd,hs,ht'⟩
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 intro i hi
 have hi':(i:ℚ)<672:=by exact_mod_cast hi
 apply(hl i hi).weaken (by unfold unitR;positivity) hu.le (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) le_rfl (by linarith only[hi'])
 unfold unitR at hu ⊢
 push_cast
 linarith only[hu]

theorem fits_sum(h:p.Good)(hu:unitR t₀<u)(hu':u≤unitR t₁)
  (hm:m≤672)(hl:p.Work u L)
  {fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs m c d=true):
  L (672-m)≤L 672+mix (timeMix u t₀ t₁) (charge c) (charge d):=by
 induction fs generalizing m c d with
 | nil=>
  rw[fits,decide_eq_true_eq] at hc
  have hlo:L (672-m)≤L 672:=by
   rcases hc with rfl | ⟨ht,hz⟩
   · simp
   exact drop h ht hm (hl.narrow h ht hu) hz
  rcases time_pos hu hu' with ⟨ha,hb⟩
  exact hlo.trans (le_add_of_nonneg_right (add_nonneg
   (mul_nonneg (sub_nonneg.mpr hb) (by unfold charge;positivity))
   (mul_nonneg ha (by unfold charge;positivity))))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc,hc'⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
  have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
  have hp:=Band.sound hu hu' (hd.trans_le hs) hd ht hlm hg
  have hpos:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu
  have hh:=hp.sum hl hpos (hδ.trans_le hds) hδ hds (by norm_num)
   (by unfold unitR;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc,Nat.cast_sub hc'] at hb
  unfold fee fee' at hb
  push_cast [Nat.cast_sub hlm.le] at hb
  unfold timeMix mix unitR at hb ⊢
  unfold Band.blend Band.θ mix unitR at hh
  linarith only[hb,hh]

end
section
variable{p:LensData}{m:ℚ}{tab:Layers m}{u:ℚ}
 {t t₀ t₁ c d:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
def timeAt(t:ℕ):ℚ:=unitR t+215000/100000000

def Supply(p:LensData)(tab:Layers m):Prop:=
 ∀i<tab.n,0<tab.R i→ ∀u:ℚ,0<u →
  u+215000/100000000≤tab.level i →
   ∃L:ℕ→ℚ,L 0=tab.R i∧L 672=0∧p.Work u L

theorem supply{Q w:ℚ}(h:p.Good)
  (hQ:(p.lo:ℚ)/200≤Q)(hw:w≤unitR p.z)
  (hJ:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   JointSlices (tab.R i) (tab.level i-215000/100000000) (unitR p.s) (unitR p.δ)
    (170000/100000000) Q (tab.level i) w (unitR p.a) (unitR p.T)):
  p.Supply tab:=by
 intro i hi hR u hu hv
 obtain⟨L,h₀,h₁,hl⟩:=hJ i hi hR (by linarith only[hu,hv])
 refine⟨L,h₀,h₁,?_⟩
 intro j hj
 obtain⟨hd,hs,ht⟩:=h
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 have hj':(j:ℚ)<672:=by exact_mod_cast hj
 exact(hl j hj).weaken hu (by linarith only[hv]) (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) hQ (by linarith only[hj']) (by linarith only[hv,hw])

theorem Supply.empty(hs:p.Supply tab)(h:p.Good)(ht:0<t)
  (hz:p.Zero t 672):tab.Width 0 (timeAt t):=by
 refine⟨by unfold timeAt unitR;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 obtain⟨L,h₀,h₁,hl⟩:=hs i hi hR (unitR t) (by unfold unitR;positivity) hh.le
 have hst:p.Steps t L:=by
  unfold Steps
  rw[show unitR (t+215000)=unitR t+215000/100000000 by unfold unitR;push_cast;ring]
  exact hl
 have hb:=drop h ht le_rfl hst hz
 rw[Nat.sub_self,h₀,h₁] at hb
 exact(not_le_of_gt hR) hb

private theorem unit_mono(ht:t₀≤t₁):unitR t₀≤unitR t₁:=by
 unfold unitR
 gcongr

theorem Supply.width(hs:p.Supply tab)(h:p.Good)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  (r:ℚ)(hr:0≤r)(hr':r<1):
  tab.Width (mix r (charge c) (charge d)) (mix r (timeAt t₀) (timeAt t₁)):=by
 have h₀:=sub_nonneg.mpr hr'.le
 refine⟨by unfold mix timeAt unitR;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 have hpos:0<tab.R i:=lt_of_le_of_lt (by unfold mix charge;positivity) hR
 let u:=min (tab.level i-215000/100000000) (unitR t₁)
 have ht':unitR t₀<unitR t₁:=by unfold unitR;gcongr
 have hdif:=sub_pos.mpr ht'
 have hm:unitR t₀+r*(unitR t₁-unitR t₀)<u:=by
  apply lt_min
  · unfold mix timeAt at hh
    linarith only[hh]
  · linarith only[mul_lt_of_lt_one_left hdif hr']
 have hl:unitR t₀<u:=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hr hdif.le)) hm
 have hl':0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hl
 have hu:u+215000/100000000≤tab.level i:=
  le_sub_iff_add_le.mp (min_le_left _ _)
 obtain⟨L,hL,hL',hwork⟩:=hs i hi hpos u hl' hu
 have hh':=fits_sum h hl (min_le_right _ _) le_rfl hwork hc
 rw[Nat.sub_self,hL,hL',zero_add] at hh'
 have hθ:r≤timeMix u t₀ t₁:=(le_div_iff₀ hdif).mpr (by linarith only[hm])
 have hcd:charge d≤charge c:=by unfold charge;gcongr
 unfold mix at hR hh'
 linarith only[hh',hR,mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hcd)]

def den:ℕ:=2*69200*2000000*100000000

def area(t₀ t₁ c d:ℕ):ℕ:=
 412*(t₁-t₀)*(1000001*c+999999*d)

def integral(n:ℕ):ℚ:=(n:ℚ)/(100000000*den)

theorem Supply.advance(hs:p.Supply tab)(h:p.Good)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  {n:ℕ}(hp:SumLimit tab (timeAt t₁) (integral n)):
  SumLimit tab (timeAt t₀) (integral (area t₀ t₁ c d+n)):=by
 have hτ:timeAt t₀≤timeAt t₁:=by unfold timeAt;exact add_le_add_left (unit_mono ht.le) _
 have hl:=hp.line hτ (by unfold charge;positivity) (by unfold charge;positivity)
  (hs.width h ht hd hc)
 convert hl using 1
 unfold integral area den timeAt unitR charge
 push_cast [Nat.cast_sub ht.le]
 ring

end
end Iris71.JointStep.LensData
namespace Iris71.JointStep
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Iris71.Certificate
set_option maxHeartbeats 1400000
def preGood(s δ lo t w r w4:ℕ):Bool:=
 let S:=100000000
 decide (0<lo∧r≤w∧w^3≤S*r^2∧w≤S∧r<S ∧
  w4≤S∧w4^4≤S^3*r∧clockPre S S δ 170000 lo 200 t w r ∧
  clockPost S s δ 170000 lo 200 s w4)

theorem preRank{s δ lo t w r w4:ℕ}{u Q R:ℚ}
  (ht:0<t)(hδ:0<δ)(hu:unitR t<u)(ht':t≤ s)(hδs:δ≤ s)
  (hq:(lo:ℚ)/200≤Q)(hr:0<R)
  (hb:∃P:Residual4 R,P.atClock u (unitR s) (unitR δ) (170000/100000000) Q)
  (hc:preGood s δ lo t w r w4=true):R≤unitR r:=by
 simp only[preGood,decide_eq_true_eq] at hc
 obtain⟨hlo,hrw,hw3,hw,hi,hw4,hw4',hpre,hpost⟩:=hc
 have hs:=hδ.trans_le hδs
 have hh:unitR δ≤unitR s:=by unfold unitR;gcongr
 have h₀:unitR t≤unitR s:=by unfold unitR;gcongr
 have htq:0<unitR t:=by unfold unitR;positivity
 by_contra! hbad
 apply(not_le_of_gt hu)
 have hd:0<unitR δ:=by unfold unitR;positivity
 apply clock_le (w:=unitR w4) (z:=unitR w) hb (htq.trans hu) (hd.trans_le hh) hd hh
  (by norm_num) (by positivity) hq (by unfold unitR;positivity) hbad
 refine⟨htq.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4'
   push_cast at h
   unfold unitR
   linarith only[h]
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw3
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;positivity
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;gcongr
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw
   push_cast at h
   unfold unitR
   linarith only[h]
 · intro _
   have h:=clockPre.sound Dp Dp Dp hδ Dp hi hw hpre
   rw[Segment.rate_min]
   simpa only[rat,strip,unitR,Nat.cast_ofNat] using h
 · rw[max_eq_right h₀]
   have h:=clockPost.sound Dp Dp Dp hw4 hpost
   simpa only[rat,unitR,Nat.cast_ofNat] using h

end Iris71.JointStep
namespace Iris71.JointStep.LensData
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
def digit(w j:ℕ):=(w >>> (32*j))%4294967296

def decodePoint(w j:ℕ):Point:=
 ⟨digit w j,digit w (j+1),digit w (j+2),digit w (j+3)⟩

def decodeBand(w:ℕ):ℕ×Band:=
 (digit w 0,⟨digit w 1,digit w 2,digit w 3,digit w 4,digit w 5,
  decodePoint w 6,decodePoint w 10,decodePoint w 14,decodePoint w 18⟩)

def decodeMany:ℕ→ℕ→ List (ℕ×Band)
 | 0,_=>[]
 | k+1,w=>decodeBand (w%2^704) :: decodeMany k (w >>> 704)

inductive Piece where
 | pre (w r w4:ℕ)
 | band (c d:ℕ) (data:List (ℕ×Band))

def piece(w:ℕ):Piece:=
 if digit w 1=0 then .pre (digit w 2) (digit w 3) (digit w 4)
 else .band ((w >>> 64)%2^64) ((w >>> 128)%2^64)
  (decodeMany (digit w 1-1) (w >>> 192))

def shortGap(p:LensData):=p.s*95/100

def Piece.test(p:LensData)(x y:ℕ):Piece→Bool
 | .pre w r w4=>decide (0<x∧x≤p.shortGap) && preGood p.shortGap p.δ p.lo x w r w4
 | .band c d data=>decide (d≤c) && p.fits x y data 672 c d

def Piece.cost(x y:ℕ):Piece→ℕ
 | .pre _ r _=>(y-x)*r*(2*69200*2000000)
 | .band c d _=>area x y c d

def run(p:LensData):List ℕ→ℕ→ℕ→ℕ→Bool
 | [],x,y,_=>decide (x=y)
 | w :: ws,x,y,n=>
  let z:=digit w 0
  let a:=(piece w).cost x z
  decide (x<z∧a≤n) && (piece w).test p x z && run p ws z y (n-a)

variable{p:LensData}{m:ℚ}{tab:Layers m}{x y c n:ℕ}

def PreSupply(p:LensData)(tab:Layers m):Prop:=
 ∀x w r w4:ℕ,0<x→x≤p.shortGap→preGood p.shortGap p.δ p.lo x w r w4=true →
  tab.Width (unitR r) (timeAt x)

open Iris71.Certificate

private theorem pre_floor{s g δ lo t w r w4:ℕ}{u Q R:ℚ}
  (ht:0<t)(hδ:0<δ)(hu:unitR t<u)(ht':t≤g)(hgs:g≤ s)(hδs:δ≤ s)
  (hq:(lo:ℚ)/200≤Q)(hr:0<R)
  (hb:∃P:Residual4 R,P.atClock u (unitR s) (unitR δ) (170000/100000000) Q)
  (hc:preGood g δ lo t w r w4=true):R≤unitR r:=by
 simp only[preGood,decide_eq_true_eq] at hc
 obtain⟨hlo,hrw,hw3,hw,hi,hw4,hw4',hpre,hpost⟩:=hc
 have hs:=hδ.trans_le hδs
 have hh:unitR δ≤unitR s:=by unfold unitR;gcongr
 have htg:=ht'.trans hgs
 have h₀:unitR t≤unitR s:=by unfold unitR;gcongr
 have htq:0<unitR t:=by unfold unitR;positivity
 by_contra! hbad
 apply(not_le_of_gt hu)
 have hd:0<unitR δ:=by unfold unitR;positivity
 apply clock_le (w:=unitR w4) (z:=unitR w) hb (htq.trans hu) (hd.trans_le hh) hd hh
  (by norm_num) (by positivity) hq (by unfold unitR;positivity) hbad
 refine⟨htq.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4'
   push_cast at h
   unfold unitR
   linarith only[h]
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw3
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;positivity
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;gcongr
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw
   push_cast at h
   unfold unitR
   linarith only[h]
 · intro _
   have h:=clockPre.sound Dp Dp Dp hδ Dp hi hw hpre
   rw[Segment.rate_min]
   simpa only[rat,strip,unitR,Nat.cast_ofNat] using h
 · rw[max_eq_right h₀]
   have h:=clockPost.sound Dp Dp Dp hw4 hpost
   have hg:unitR g≤unitR s:=by unfold unitR;gcongr
   have hg₀:(0:ℚ)≤unitR g:=by unfold unitR;positivity
   have hs₀:=hg₀.trans hg
   have hw₀:(0:ℚ)≤unitR w4:=by unfold unitR;positivity
   have hw₁:unitR w4≤1:=by
    have hh:=(Nat.cast_le (α:=ℚ)).mpr hw4
    push_cast at hh
    unfold unitR
    linarith only[hh]
   have hx:Residual4.postUpper
     ((unitR g+170000/100000000)/(unitR g+170000/100000000))
     ((unitR δ+170000/100000000)/(unitR g+170000/100000000))
     (170000/100000000/(unitR g+170000/100000000)) (unitR w4) ≤
     (lo:ℚ)/200*unitR g*unitR g:=by
    simpa only[rat,unitR,Nat.cast_ofNat] using h
   rw[div_self (by positivity:unitR g+170000/100000000≠0)] at hx
   rw[div_self (by positivity:unitR s+170000/100000000≠0)]
   refine le_trans ?_ (hx.trans (show(lo:ℚ)/200*unitR g*unitR g ≤
    (lo:ℚ)/200*unitR s*unitR s by gcongr))
   exact postUpper_mono hw₀ hw₁ (by norm_num) (by positivity)
    (by gcongr) (by positivity) le_rfl (by gcongr)

theorem pre_supply_floor{Q:ℚ}{s:ℕ}(h:p.Good)(hs:p.shortGap≤ s)(hδs:p.δ≤ s)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:Residual4 (tab.R i),P.atClock (tab.level i-215000/100000000) (unitR s)
    (unitR p.δ) (170000/100000000) Q):p.PreSupply tab:=by
 intro x w r w4 hx hxs hp
 refine⟨by unfold timeAt unitR;positivity,?_⟩
 intro i hi hr
 by_contra! he
 have hR:0<tab.R i:=lt_of_le_of_lt (by unfold unitR;positivity) hr
 have hu:unitR x<tab.level i-215000/100000000:=lt_sub_iff_add_lt.mpr he
 have h':215000/100000000<tab.level i:=by
  unfold unitR at hu
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) x]
 exact(not_le_of_gt hr) (pre_floor hx h.1 hu hxs hs hδs hQ hR (hbase i hi hR h') hp)

theorem pre_supply{Q:ℚ}(h:p.Good)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:Residual4 (tab.R i),P.atClock (tab.level i-215000/100000000) (unitR p.s)
    (unitR p.δ) (170000/100000000) Q):p.PreSupply tab:=by
 exact pre_supply_floor h (by unfold shortGap;omega) h.2.1 hQ hbase

theorem Piece.sound{f:Piece}(h:p.Good)(hs:p.Supply tab)(hb:p.PreSupply tab)
  (hxy:x<y)(hf:f.test p x y=true)
  (hy:SumLimit tab (timeAt y) (integral c)):
  SumLimit tab (timeAt x) (integral (f.cost x y+c)):=by
 cases f with
 | band u v fs=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  exact hs.advance h hxy hf.1 hf.2 hy
 | pre w r w4=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hτ:timeAt x≤timeAt y:=by unfold timeAt unitR;gcongr
  have hw:=hb x w r w4 hf.1.1 hf.1.2 hf.2
  have ht:=hy.step hτ (by unfold unitR;positivity) hw
  convert ht using 1
  rw[cost]
  unfold timeAt unitR integral den
  push_cast [Nat.cast_sub hxy.le]
  ring

def Block(p:LensData)(x y n:ℕ):Prop:=
 ∀{m:ℚ} {tab:Layers m} {c:ℕ},p.Good→p.Supply tab→p.PreSupply tab →
  SumLimit tab (timeAt y) (integral c)→ SumLimit tab (timeAt x) (integral (n+c))

theorem Block.chain{i a b:ℕ}(h:p.Block x i a)(h':p.Block i y b):
  p.Block x y (a+b):=by
 intro m tab c hp hs hb hpay
 rw[add_assoc]
 exact h hp hs hb (h' hp hs hb hpay)

theorem checked{ws:List ℕ}(h:p.run ws x y n=true):p.Block x y n:=by
 induction ws generalizing x n with
 | nil=>
  rw[run,decide_eq_true_eq] at h
  subst y
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  rw[run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  have hq:=Piece.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq

theorem Block.reject{M:ℕ}(tab:Layers (unitR M))(h:p.Block x y n)
  (hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)(hy:0<y)
  (hz:p.Zero y 672)(hn:(215000+x)*den+n<M*den):False:=by
 have h0:SumLimit tab (timeAt y) (integral 0):=by
  simpa[integral] using SumLimit.terminal (hs.empty hp hy hz)
 have ht:=(h hp hs hb h0).total
 have he:=(Nat.cast_lt (α:=ℚ)).mpr hn
 unfold integral den timeAt unitR at ht
 unfold den at he
 push_cast at he ht
 linarith only[he,ht]

end
section
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
namespace Rebuild
def qmin(x y:ℕ):ℕ:=bif Nat.ble x y then x else y
def qmax(x y:ℕ):ℕ:=bif Nat.ble x y then y else x
def qlet {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
def scale:ℕ:=100000000

structure Vector where
 f:ℕ
 c:ℕ
 w:ℕ
 ρ:ℕ

def divUp(a b:ℕ):=(a+b-1)/b

structure Trial where
 w:ℕ
 f:ℕ
 u:ℕ

def guess(p:LensData)(j H k:ℕ):Trial:=
 qlet ((scale-k)*p.T/p.a) fun w=>
 qlet (qmax 1 (scale-(w*w)/scale)) fun f=>
 qlet (qmin scale (qmax 1 ((p.a*j-H)*10000000000000000/qmax 1 (j*(p.a*scale-w*p.T))))) fun u=>
 ⟨w,f,u⟩

def Trial.next(q:Trial):=q.f*q.f/(4*q.f+6*10000000000000000/q.u)

def vector(p:LensData)(t₀ t₁ l m code:ℕ):Vector:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 let approx:=guess p j H
 if code=0 then
  let q:=approx (approx (approx (approx 0).next).next).next
  let w:=qmin q.w (H*scale/(p.T*j))
  let f:=qmax 1 (scale-w*w/scale)
  ⟨f,qmax 1 (f*scale/(f+3*10000000000000000/q.u)),w,0⟩

 else
  let k:=(code*scale)/63
  let q:=approx k
  let e:=qmin (10000000000000000/q.u) (q.f*(9*scale+q.f-4*k)/(6*k))
  let c:=qmax 1 (q.f*scale/(q.f+3*e))
  let ρ:=qmin scale ((q.f*10000000000000000+(scale+c)*(10000000000000000+q.w*q.w) -
   (scale+c)*(2*scale*q.w*p.a/p.T))/(9*c*scale))
  ⟨q.f,c,q.w,ρ⟩

structure Root where
 c:ℕ
 b:ℕ
 u:ℕ
 den:ℕ
 prod:ℕ
 x:ℕ
 y:ℕ
 q:ℕ
 z:ℕ

def form(p:LensData)(v:Vector)(t j:ℕ)(post:Bool:=false):Root:=
 let A:=v.f
 let C:=v.c
 let m:=scale+C
 let ax:=12*C*672*v.ρ*p.T
 let den:=672*10000000000000000*p.T
 let k:=A*10000000000000000*p.T+m*((10000000000000000+v.w*v.w)*p.T)-
  (m*(2*v.w*scale*p.a)+9*C*v.ρ*scale*p.T)
 let b:=m*(2*v.w*scale*(p.a*j+672*p.z))+3*C*(scale-v.ρ)*j*scale*p.T+k*j+den-1
 let u:=m*2*v.w*scale*672*(t+215000)
 let ω:=t+170000
 let α:=qmin t p.s+170000
 let β:=(if post then p.δ else t)+170000

 let d:=200*10000000000000000*p.δ
 let cash:=p.lo*t*qmin t p.s*qmin t p.δ
 ⟨ax,b,u,den,108*A*scale*C,ω*ω*(672*ω-j*α)*d,α*ω*(672*ω-j*β)*d,
  α*β*(672*ω-j*170000)*d,scale*ω^3*(j*d-672*cash)⟩

def Root.value(r:Root)(x:ℕ):=(r.c*x+r.b-r.u)/r.den

def Root.ok(r:Root)(x:ℕ):Bool:=
 let a:=r.value x
 let h:=divUp (a*a*a*scale) r.prod
 let z:=r.z-r.x*x-r.q*h
 Nat.ble (z*z) (h*x*r.y*r.y)

def Root.find(r:Root):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | Nat.succ n,lo,hi=>
  let j:=(lo+hi)/2
  if r.ok j then r.find n lo j else r.find n (j+1) hi

def Root.radical(n:ℕ):=
 qlet n fun n=>
 qlet (1 <<< (n.log2/2)) fun h=>
 qlet ((h+qmin (2*h) (n/h))/2) fun q=>
 qlet ((q+n/q)/2) fun x=>
 qlet ((x+n/x)/2) fun y=>
 qlet ((y+n/y)/2) fun z=>
 qmin z (n/z)

def Root.vertex(r:Root)(x d:ℕ):Point:=
 let a:=r.value x
 let D:=qmax d (divUp (a*a*a*scale) r.prod)
 ⟨x,radical (x*D),D,a⟩

def make(p:LensData)(t₀ t₁ l m code step:ℕ):Band:=
 let v:=vector p t₀ t₁ l m code
 let free:=v.ρ == 0 || step == 127
 let add:=if step=0 then 0 else (4+(step-1)%4) <<< ((step-1)/4)
 let point:=fun (t j x₀ d:ℕ)=>
  let r:=form p v t j
  let z:=divUp (j*scale) 672
  if free then
   let h:=r.value z
   (⟨z,0,divUp (h*h*h*scale) r.prod,h⟩:Point)
  else r.vertex (qmax x₀ (r.find 17 0 z+add)) d
 let a:=point t₀ (l+1) 0 0
 let b:=point t₀ m a.x a.D
 let c:=point t₁ (l+1) 0 0
 let d:=point t₁ m c.x c.D
 ⟨v.f,scale,v.c,v.w,v.ρ,a,b,c,d⟩

end

end Rebuild

end
end Iris71.JointStep.LensData
namespace Iris71.JointStep.LensData.Rebuild
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def judge(p:LensData)(t j H k:ℕ):Bool:=
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 let inv:=scale*scale/u
 if k*(4*f+6*inv)<f*f then true else
 let e:=if u=scale then inv else min inv (f*(9*scale+f-4*k)/(6*k))
 let x:=(3*scale+e)*u*j/(8*672*scale)
 let D:=(u*j)^3*f*(f+3*e)/(32*672^3*scale^4)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if t≤p.s then t else p.δ)+170000

 let den:=200*scale*scale*p.δ
 let cash:=p.lo*t*min t p.s*min t p.δ
 let a:=j*(scale*ω^3+α*ω^2*x+α*β*170000*D)*den
 let b:=1344*((ω^3*x+α*β*ω*D)*den+scale*ω^3*cash)
 let y:=α*ω*(1344*ω-j*β)*den
 Nat.ble ((a-b)*(a-b)) (x*D*y*y)

def findCode(test:ℕ→Bool):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let m:=(lo+hi)/2
  if test m then findCode test n (m+1) hi else findCode test n lo m

def autoCode(p:LensData)(t₀ t₁ l m:ℕ):ℕ:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 if p.a*j≤H then 63 else
 let key:=fun i=>(2*i+1)*scale/126
 let a:=findCode (fun i=>judge p ((t₀+t₁)/2) j H (key i)) 6 0 63
 let k:=key (a-1)
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 if k*(4*f+6*(scale*scale/u))<f*f then 0 else a

abbrev Diff:=ℕ×ℕ

def increment(a b:Diff):ℕ:=
 if a.2≤a.1 then 0 else
  divUp ((a.2-a.1)*1024) (max 1 (b.1+a.2-(b.2+a.1)))

def blendCross(a b c d e:Diff):Diff:=
 (13*a.1+120*c.1+13*e.1+64*(b.2+d.2),13*a.2+120*c.2+13*e.2+64*(b.1+d.1))

def blendEdge(a b c d e:Diff):Diff:=
 (48*b.1+16*d.1+13*a.2+36*c.2+3*e.2,48*b.2+16*d.2+13*a.1+36*c.1+3*e.1)

def correction(u v:ℕ→Diff):=
 let a:=u 0;let b:=u 1;let c:=u 2;let d:=u 3;let e:=u 4
 let p:=v 0;let q:=v 1;let r:=v 2;let s:=v 3;let t:=v 4
 max (max (increment a p) (increment e t))
  (max (increment (blendCross a b c d e) (blendCross p q r s t))
   (max (increment (blendEdge a b c d e) (blendEdge p q r s t))
    (increment (blendEdge e d c b a) (blendEdge t s r q p))))

def adapt(test:ℕ→ℕ→Diff):ℕ→ℕ→Option ℕ
 | 0,_=>none
 | n+1,j=>
  if Band.check4 (test (j+8)) then some (j+8) else adapt test n (j+j/8+16)

def pair(p:LensData)(v:Vector)(t₀ t₁ j:ℕ)
  (ref:Point×Point):Option (Point×Point):=
 let a:=form p v t₀ j (p.s<t₁)
 let b:=form p v t₁ j (p.s<t₁)
 let z:=divUp (j*scale) 672
 let x:=a.find 17 0 z
 let y:=b.find 17 0 z
 let at0:=fun k=>a.vertex (max (x+k) ref.1.x) ref.1.D
 let at1:=fun k=>b.vertex (max (y+k) ref.2.x) ref.2.D
 let test:=fun k=>Band.atTime t₀ t₁ p.s p.δ p.lo j (at0 k) (at1 k)
 if Band.check4 (test 0) then some (at0 0,at1 0)
 else
  match adapt test 3 (correction (test 0) (test 1024)) with
  | some n=>some (at0 n,at1 n)
  | none=>none

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
def loose(p:LensData)(v:Vector)(t₀ t₁ l m:ℕ):Band:=
 let pt:=fun (t j:ℕ)=>
  let r:=form p v t j
  let x:=divUp (j*scale) 672
  let d:=r.value x
  (⟨x,0,divUp (d*d*d*scale) r.prod,d⟩:Point)
 ⟨v.f,scale,v.c,v.w,v.ρ,pt t₀ (l+1),pt t₀ m,pt t₁ (l+1),pt t₁ m⟩

end

def combined(f:Band):=
 f.left0.D+f.right0.D+f.left1.D+f.right1.D

def recover(p:LensData)(t₀ t₁ l m:ℕ):Band:=
 let v:=vector p t₀ t₁ l m (autoCode p t₀ t₁ l m)
 let old:=loose p v t₀ t₁ l m
 if v.ρ=0 then old else
 match pair p v t₀ t₁ (l+1) (⟨0,0,0,0⟩,⟨0,0,0,0⟩) with
 | none=>old
 | some aa=>
  match pair p v t₀ t₁ m aa with
  | none=>old
  | some bb=>
   let newBand:Band:=⟨v.f,scale,v.c,v.w,v.ρ,aa.1,bb.1,aa.2,bb.2⟩
   if aa.1.y>bb.1.y∨aa.2.y>bb.2.y then old else
   if (bb.1.x*672>scale*m∨bb.2.x*672>scale*m)∧combined old<combined newBand
   then old else newBand

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
def floorAt(p:LensData)(t:ℕ):ℕ:=
 qmin 672 (qmax (p.lo*t*qmin t p.s*qmin t p.δ*672/(200*10000000000000000*p.δ))
  (672*(t+215000-p.z)/p.a))

end

def layers(p:LensData)(t₀ t₁ n f:ℕ):ℕ→ List (ℕ×Band)
 | 0=>[]
 | i+1=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if l=m then layers p t₀ t₁ n f i
  else (l,recover p t₀ t₁ l m) :: layers p t₀ t₁ n f i


section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
def amounts:List (ℕ×Band)→ℕ→ℕ×ℕ
 | [],_=>(0,0)
 | (l,f)::fs,m=>
  let c:=amounts fs l
  (fee f l m+c.1,fee' f l m+c.2)

end

def restore(p:LensData)(t₀ t₁ n:ℕ):Piece:=
 let xs:=layers p t₀ t₁ n (floorAt p t₀) n
 let s:=amounts xs 672
 .band (max s.1 s.2) s.2 xs

def lower(p:LensData)(t:ℕ)(x:ℕ):=
 let w:=x*x/scale
 let r:=divUp (x^3) (scale*scale)
 Nat.ble (200*p.δ*scale*(t*(scale-w)+170000*(scale-r)))
  (p.lo*t*t*min t p.δ*(t+170000))

def initial(p:LensData)(t:ℕ):Piece:=
 let x:=findCode (fun j=> !(lower p t j)) 17 0 (scale-1)
 let r:=divUp (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))

structure Recipe where
 nr:ℕ
 nt:ℕ
 start:ℕ
 early:ℕ
 init:ℕ

def limit(p:LensData):ℕ:=
 min (p.z+p.a-215000) (divUp (200*scale*scale) (p.lo*p.s))

def edge(p:LensData)(r:Recipe)(k:ℕ):ℕ:=
 let a:=min p.δ (limit p)
 let b:=min p.s (limit p)
 if k≤r.nt then a*k/r.nt
 else if k≤r.nt+r.nt/2 then a+(b-a)*(k-r.nt)/(r.nt/2)
 else b+(limit p-b)*(k-r.nt-r.nt/2)/(3*r.nt)

def time (p:LensData) (r:Recipe) (i:ℕ) :=
 if i<r.early then r.init+(edge p r r.start-r.init)*i/r.early
 else edge p r (r.start+(i-r.early))

def count(p:LensData)(r:Recipe):=
 let n:=if limit p≤p.δ then r.nt else if limit p≤p.s then r.nt+r.nt/2
  else 4*r.nt+r.nt/2
 r.early+(n-r.start)

def pieceAt(p:LensData)(r:Recipe)(i:ℕ):=
 if i<r.early then initial p (time p r i)
 else restore p (time p r i) (time p r (i+1)) r.nr

def run(p:LensData)(r:Recipe):ℕ→ℕ→ℕ→Bool
 | _,0,_=>true
 | j,k+1,b=>
  let x:=time p r j
  let y:=time p r (j+1)
  let f:=pieceAt p r j
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && run p r (j+1) k (b-a)

theorem checked{p:LensData}{r:Recipe}{j k b:ℕ}
  (h:run p r j k b=true):p.Block (time p r j) (time p r (j+k)) b:=by
 induction k generalizing j b with
 | zero=>
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | succ k ih=>
  simp only[run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  rw[show j+(k+1)=j+1+k by omega] at hpay
  have hq:=Piece.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq

def test(p:LensData)(r:Recipe)(M:ℕ):Bool:=
 let x:=time p r 0
 let y:=time p r (count p r)
 let n:=M*den-((215000+x)*den+1)
 decide (0<y∧p.Zero y 672∧(215000+x)*den+n<M*den) &&
  run p r 0 (count p r) n

theorem reject{p:LensData}{r:Recipe}{M:ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p r M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hy,hz,hn⟩,hr⟩:=h
 refine Block.reject tab ?_ hs hb hp hy hz hn
 rw[←Nat.zero_add (count p r)]
 exact checked hr

end Iris71.JointStep.LensData.Rebuild
namespace Iris71.JointStep.LensData.Rebuild.Quick
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
local infix:50 " ≤ᵇ " => Nat.ble
local infix:50 " <ᵇ " => Nat.blt
private def planeAt(f:Segment)(p:Point)(u z a T j k:ℕ):Bool:=
 let S:=100000000
 (f.A*k*S^2*T+(f.B+f.C)*((S^2+f.w^2)*T*k+2*f.w*S*(a*j+672*z))+
   3*f.C*(4*672*f.ρ*p.x*T+(S-f.ρ)*j*S*T) ≤ᵇ
  p.d*672*S^2*T+(f.B+f.C)*2*f.w*S*(a*k+672*(u+215000))+9*f.C*f.ρ*k*S*T)

private def scaleAt(f:Segment)(p:Point)(u z a T j:ℕ):Bool:=
 (p.y^2 ≤ᵇ p.x*p.D) && (p.d^3*100000000 ≤ᵇ 108*f.A*f.B*f.C*p.D) &&
  planeAt f p u z a T j 0 && planeAt f p u z a T j j
private def check4(f:ℕ→ℕ×ℕ):Bool:=
 let v₀:=(f 0).1-(f 0).2
 let v₁:=(f 1).1-(f 1).2
 let v₂:=(f 2).1-(f 2).2
 let v₃:=(f 3).1-(f 3).2
 let v₄:=(f 4).1-(f 4).2
 (((f 0).2 ≤ᵇ (f 0).1) && ((f 1).2 ≤ᵇ (f 1).1) && ((f 2).2 ≤ᵇ (f 2).1) && ((f 3).2 ≤ᵇ (f 3).1) && ((f 4).2 ≤ᵇ (f 4).1 ) && (
  13*v₀+36*v₂+3*v₄ ≤ᵇ 48*v₁+16*v₃ ) && (
  64*v₁+64*v₃ ≤ᵇ 13*v₀+120*v₂+13*v₄ ) && (
  3*v₀+36*v₂+13*v₄ ≤ᵇ 16*v₁+48*v₃))

private def scale4(i x y:ℕ):=(4-i)*x+i*y
private def lowVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((x+y+D)*ω*den+S*ω*mass),
  (j*(S*ω+ω*x+ω*y+b*D)*den))

private def highVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let α:=4*s+b
 let β:=4*δ+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((ω^3*x+α*ω^2*y+α*β*ω*D)*den+S*ω^3*mass),
  (j*(S*ω^3+α*ω^2*x+α*β*ω*y+α*β*b*D)*den))

private def atTime(t₀ t₁ s δ lo j:ℕ)(P₀ P₁:Point)(i:ℕ):ℕ×ℕ:=
 let U:=scale4 i t₀ t₁
 let x:=scale4 i P₀.x P₁.x
 let y:=scale4 i P₀.y P₁.y
 let D:=scale4 i P₀.D P₁.D
 if t₁≤ s then lowVal s δ lo j U x y D else highVal s δ lo j U x y D

private def strong(f:Band)(t₀ t₁ s δ lo z a T l m:ℕ):Bool:=
 (δ ≤ᵇ s) && (0 <ᵇ f.A) && (0 <ᵇ f.B) && (0 <ᵇ f.C) && (f.ρ ≤ᵇ 100000000) &&
  scaleAt f.shape f.left0 t₀ z a T (l+1) && scaleAt f.shape f.left1 t₁ z a T (l+1) &&
  scaleAt f.shape f.right0 t₀ z a T m && scaleAt f.shape f.right1 t₁ z a T m &&
  (decide (f.free l m) ||
   (decide (((t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)∧f.ordered) &&
    check4 (atTime t₀ t₁ s δ lo (l+1) f.left0 f.left1) &&
    check4 (atTime t₀ t₁ s δ lo m f.right0 f.right1)))

private def matchList(p:LensData)(t₀ t₁:ℕ):List (ℕ×Band)→ℕ→ℕ→ℕ→Bool
 | [],m,_,_=>decide (m=0∨0<t₀∧p.Zero t₀ m)
 | (l,f) :: fs,m,c,d=>
  decide (l< m∧fee f l m≤c∧fee' f l m≤d) &&
   strong f t₀ t₁ p.s p.δ p.lo p.z p.a p.T l m &&
   matchList p t₀ t₁ fs l (c-fee f l m) (d-fee' f l m)

private def early(s δ lo t w r w4:ℕ):Bool:=
 let S:=100000000
 let D:=s+170000
 let f:=w4*(s+170000)
 let g:=w4*(δ+170000)
 (0 <ᵇ lo) && (r ≤ᵇ w) && (w^3 ≤ᵇ S*r^2) && (w ≤ᵇ S) && (r <ᵇ S) &&
 (w4 ≤ᵇ S) && (w4^4 ≤ᵇ S^3*r) &&
 (200*δ*S*(t*S*(S-w)+170000*S*(S-r)) ≤ᵇ lo*t^2*min t δ*(t+170000)*S) &&
 (200*(S-w4)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w4*170000)) ≤ᵇ lo*s*s*S^2*D^3)

private def assess(p:LensData)(x y:ℕ):Piece→Bool
 | .pre w r w4=>decide (0<x∧x≤p.shortGap) && early p.shortGap p.δ p.lo x w r w4
 | .band c d data=>decide (d≤c) && matchList p x y data 672 c d


end

private theorem early_eq(s δ lo t w r w4:ℕ):
 early s δ lo t w r w4=preGood s δ lo t w r w4:=by
 apply Bool.eq_iff_iff.mpr
 simp only [early,preGood,Bool.and_eq_true,
  Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq,and_assoc] <;> rfl

private theorem planeAt_eq(f:Segment)(p:Point)(u z a T j k:ℕ):
 planeAt f p u z a T j k=f.planeAt p u z a T j k:=by
 apply Bool.eq_iff_iff.mpr
 simp only [planeAt,Segment.planeAt,Nat.ble_eq,decide_eq_true_eq] <;> rfl

private theorem scaleAt_eq(f:Segment)(p:Point)(u z a T j:ℕ):
 scaleAt f p u z a T j=f.scaleAt p u z a T j:=by
 apply Bool.eq_iff_iff.mpr
 simp only [scaleAt,Segment.scaleAt,planeAt_eq,Bool.and_eq_true,Nat.ble_eq,
  decide_eq_true_eq,and_assoc] <;> rfl

private theorem check4_eq(f:ℕ→ℕ×ℕ):check4 f=Band.check4 f:=by
 apply Bool.eq_iff_iff.mpr
 simp only [check4,Band.check4,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl

private theorem strong_eq(f:Band)(t₀ t₁ s δ lo z a T l m:ℕ):
 strong f t₀ t₁ s δ lo z a T l m=f.good t₀ t₁ s δ lo z a T l m:=by
 apply Bool.eq_iff_iff.mpr
 simp only [strong,Band.good,scaleAt_eq,check4_eq,Bool.and_eq_true,Nat.ble_eq,
  Nat.blt_eq,decide_eq_true_eq,and_assoc] <;> rfl

private theorem matchList_eq(p:LensData)(a t:ℕ)(xs:List (ℕ×Band))(m c d:ℕ):
 matchList p a t xs m c d=p.fits a t xs m c d:=by
 induction xs generalizing m c d with
 | nil=>rfl
 | cons z zs ih=>
  obtain ⟨l,f⟩:=z
  simp only [matchList,LensData.fits,strong_eq,ih] <;> rfl

private theorem assess_eq(p:LensData)(a t:ℕ)(f:Piece):
 assess p a t f=f.test p a t:=by
 cases f with
 | pre=>simp only [assess,Piece.test,early_eq]
 | band=>simp only [assess,Piece.test,matchList_eq]

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
/-- Use a corner of the rectangle as well as its midpoint to keep the
    denominator of the third-power bound away from zero. -/
def freeVector(p:LensData)(a b l m:ℕ):Vector:=
 qlet (l+1+m) fun j=>
 qlet ((a+b+430000-2*p.z)*672) fun H=>
 let trial:=guess p j H
 let q:=trial (trial (trial 0).next).next
 qlet (qmin q.w (H*scale/(p.T*j))) fun w=>
 qlet (qmax 1 (scale-w*w/scale)) fun f=>
 let u:=qmin scale (qmax 1 ((p.a*m-(a+215000-p.z)*672)*10000000000000000 /
  qmax 1 (m*(p.a*scale-w*p.T))))
 ⟨f,qmax 1 (f*scale/(f+qmin (3*10000000000000000/q.u) (8*10000000000000000/u))),w,0⟩

/-- Twelve-bit abscissas, in order of increasing time and radial index. -/
def ordinate(p:LensData)(v:Vector)(t j w d:ℕ):Point:=
 (form p v t j).vertex (w%4096*32768) d

def active(p:LensData)(a b l m w:ℕ):Band:=
 let v:=vector p a b l m (w%64)
 let x:=ordinate p v a (l+1) (w >>> 6) 0
 let y:=ordinate p v a m (w >>> 18) x.D
 let z:=ordinate p v b (l+1) (w >>> 30) 0
 let t:=ordinate p v b m (w >>> 42) z.D
 ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩

/-- The next low bit selects the free bound or four certified points.
    The checker recomputes and tests every inequality on the actual grid. -/
def bands(p:LensData)(a b n f:ℕ):ℕ→ℕ→ List (ℕ×Band)
 | 0,_=>[]
 | Nat.succ i,w=>
  qlet w fun w=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  bif Nat.beq (w%2) 0 then
   (l,loose p (freeVector p a b l m) a b l m) :: bands p a b n f i (w >>> 1)
  else
   (l,active p a b l m (w >>> 1)) :: bands p a b n f i (w >>> 55)

def upper(w:ℕ):=w%33554432

def strip(p:LensData)(a w:ℕ):Piece:=
 let n:=(w >>> 25)%64
 let xs:=bands p a (upper w) n (floorAt p a) n (w >>> 31)
 let s:=amounts xs 672
 .band (qmax s.1 s.2) s.2 xs

end

def tail(p:LensData):List ℕ→ℕ→ℕ→Bool
 | [],x,_=>decide (0<x∧p.Zero x 672)
 | w::ws,x,b=>
  let y:=upper w
  let f:=strip p x w
  let a:=f.cost x y
  decide (x<y∧a≤b) && assess p x y f && tail p ws y (b-a)

structure Grid where
 split:ℕ
 count:ℕ
 hints:List ℕ

def edge(g:Grid)(i:ℕ):=
 300000+(g.split-300000)*i/g.count

section
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
local infixl:75 (priority := high) " <<< " => Nat.shiftLeft
def initial(p:LensData)(t:ℕ):Piece:=
 qlet (p.lo*t*t*qmin t p.δ*(t+170000)/(200*p.δ*scale)) fun A=>
 let improve:=fun h=>qlet h fun h=>A*10000000000000000 /
  ((2*t+510000)*10000000000000000+170000*h*h-(t+510000)*h*scale)
 qlet (improve (improve (improve 0))) fun h=>
 qlet (scale-(h-1)) fun x=>
 qlet (divUp (x^3) (10000000000000000)) fun r=>
 .pre (x*x/scale) r (Root.radical (Root.radical (r*1000000000000000000000000)))

end

def walk(p:LensData)(g:Grid):ℕ→ℕ→ℕ→Bool
 | i,0,b=>tail p g.hints (edge g i) b
 | i,k+1,b=>
  let x:=edge g i
  let y:=edge g (i+1)
  let f:=initial p x
  let a:=f.cost x y
  decide (x<y∧a≤b) && assess p x y f && walk p g (i+1) k (b-a)

def test(p:LensData)(g:Grid)(M:ℕ):Bool:=
 let x:=edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && walk p g 0 g.count b

def Done(p:LensData)(x b:ℕ):Prop:=
 ∃y,0<y∧p.Zero y 672∧p.Block x y b

theorem step{p:LensData}{x y b:ℕ}{f:Piece}
  (h:x<y∧f.cost x y≤b)(hf:f.test p x y=true)
  (hr:Done p y (b-f.cost x y)):Done p x b:=by
 obtain⟨z,hz,h0,hb⟩:=hr
 refine⟨z,hz,h0,?_⟩
 intro m tab c hp hs ht hpay
 have hq:=Piece.sound hp hs ht h.1 hf (hb hp hs ht hpay)
 rwa[←add_assoc,Nat.add_sub_of_le h.2] at hq

theorem tail_ok{p:LensData}{ws:List ℕ}{x b:ℕ}
  (h:tail p ws x b=true):Done p x b:=by
 induction ws generalizing x b with
 | nil=>
  simp only[tail,decide_eq_true_eq] at h
  refine⟨x,h.1,h.2,?_⟩
  intro m tab c hp hs ht hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  simp only[tail,assess_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)

theorem walk_ok{p:LensData}{g:Grid}{i k b:ℕ}
  (h:walk p g i k b=true):Done p (edge g i) b:=by
 induction k generalizing i b with
 | zero=>exact tail_ok h
 | succ k ih=>
  simp only[walk,assess_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)

theorem reject{p:LensData}{g:Grid}{M:ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p g M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨y,hy,hz,hb'⟩:=walk_ok h.2
 exact Block.reject tab hb' hs hb hp hy hz h.1

end Iris71.JointStep.LensData.Rebuild.Quick
namespace Iris71.JointStep.LensData
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2AH:LensData:=⟨6335271,4820000,5483,833911,26446084,20123097⟩
theorem n2AI(tab:Layers (unitR 11168834))(hs:n2AH.Supply tab)
  (hb:n2AH.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1928000,117,[0x26287378,0x26337bb0,0x2a5256aafa63475e654e5f95649600243e83e8,0x83a70089476abd2e1081389145caac25e2bf2743f5f255b6155838ad22becd62c3525cada55d21ada6be2b97bf03a74f8657c987b7e5a6024498c20,0x8847508ae784ad36d1193b51759abc26fac4a79bb61057c61e58e7ed58c28d72c4915d0dac1d39afa3bed3a3bf23aa4b8767de87e7e99b2190f52271073e69e4426b64628824514122,0x22a1de2369ed274f04585064735eb169e8b3ca18d588163d8c5691db5d312364b1bbf7536be7606ce86fcceaefe4ecb1e1fdfae221fde4c8bc41c8fc474b9af91b9b59249b48336748f3773c2458f624,0x2341e92429faa150246c51c48c56b36a0cb62a44c58cd67d91d6ddbb6531bb6e326bb7616ce7706e17efeeecb006eeb06231fee25e0262c90c4849544e479b59259bd92f9349337549f3852c2460ab27,0x8c079e90c7f86d3cd18d4652391ac2a7b2d5a90ab61c5886425b262d5cc40da4c90d5cfdac9d89b65cbeaba1bfbbb4bd8657d88877fe831e90d322b1190e6123e668e46e2d0c4c451b4d4c7aa6a1cac4a3c936695556a55952ef1ece2f92d626a46fbb20,0x12ed0a537d1589aa925e2bc2741d5e455460b5804acf8bced44c24adc399fdccdaa17bd2388be4b9d358367a88597cf6f1970731dd0c0ee57233e5f63d1ecf84afd094c241a809f4aa0a178762950966754d16e9ec62f1ace63a27ecb1a,0x2bd2772cfa8d1360757c62d5a736d2ac14d74c6a85c89a61d21b093bd7b92beaba7ad83b7b28617db631910811d90cece5523325e23cdbcf04ac5014bf39a6b9e3a8ea097b5ed4df631526fee16beae9ec760a28ddb14,0x62a5a464f5cf26d5ac5ada6cae65cd5ac1d71b6cfbdcb9c3efbb1a58417bc8677e6531930891df0dcb65323365c23d57ce9ca7cfbcbbb3a559d7a789fd6b5b74b15ff4fee6d8ab7ee16c15da29ceb0d,0xd00bfed48c5435c21a09cb9ab4abc83853db39a9b8137938397bd3f13702d1850829648e27e52a3254cd3c944e64a82ba2e9aaa549d35f56d4655b54b2c6cf2ae6d86b81aa0abfb07,0x1c85a85d19b2c6bcfb923e2ba71381d7a18447cc331370411850967646627e5023250ccc48ecdf4a3a5a1699ca3b9c44f527433573484aec5aa62ceeafd6a0bb0b01,0x8227b18487db2313704d18309e5643e27e4d6320ccc4c89cd7c9e1d9fd98ca239b6434eb40153945496bbe9eac56a893a0ca1afb,0x10e9007133058363b21de44a2808cb04784c348c959d99649ff98d3349b3bb4e940c76b1a946bb69ed09ed92af4,0x4a8c734bc4878f9c09549e797e2745f3874ad3da5ea7a8ceb12970c9ee83aee,0x9a89479cd970174193574653a83e9da83ea768e499ef74ae8,0x293e7ba9d285859d065ae1,0x1d156adb,0x1b247ad5,0x1b338acf,0x19429ac8,0x1951aac2,0x1760babc,0x156fcab5,0x137edaaf,0x118deaa9,0xf9cfaa3]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ao:LensData:=⟨6335271,4820000,5483,1338916,26189776,18755164⟩
theorem n2Ap(tab:Layers (unitR 11168834))(hs:n2Ao.Supply tab)
  (hb:n2Ao.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3213333,162,[0xada9b4b069e93d8255c58756269b50306b59b11d700263d4a1a,0x4813e54b141b76a4290aa9a96f0d7054957a154a3b32ae2b44af74b70466972568e9ef46e10f82e5546105e9e179f1aac70c2347d431d7024498c20,0x4a740d4bc4266ea88956aae982f57895257c55720b41af3348afbc571f68772c69692f78e48f8ce632e15df02185f2e7c79c2e47dc335198e8f7996900a74553274613354c24514122,0x4bb41e4d243a62aac97ead69b0dd7d95698215c5db482fd3503074172a6947376a586f90e5cfa6e7b1e181f321a9f664c7f432c834384b99690299d90b9b45d3354693453c2458f624,0x13310c539d1455ab2a682bea76b16035696185836ed40c0ed64c3cedcdda91d1dae1fbe9b9e3f03a64186e7d78787e5872070e52190fd1e67641e69244a4d1bcd151e4d4c9acba3bacfa41962460ab27,0x12fd0a13911511aaba60abea762b5ef55a61458362d0cbe4d54c34d5c75a29cfdac1cbd9b903eaba33d8497b78697da7f1bd09b1fb0df065ca38664640e2d03cbb512ccbc7a9ba0cab7a2a8f65f53f69557b26f0accef76d425a46fe963,0x292a44aa4a5a195bd5275e255142caab80cf2bd29dbb5961c45a056bc23783d3b8bb181b78883d7ae6b16d03f1b1088e65362ea5b2379dcf14a8d00cb93da779e6a94a077f6194f765153506e96c42f02cba1a27f279f,0x5dd55160057b2ace0bbed28c1275c0d9cdc9da711bcb383bdcb972782479a8467c05716d04f1b109abe51e2e65a63799cea4a64fa4b7b5a659d7a859fb735eb4d362b516eee16be6e92c69ea28e65dc,0xd22c12d68c664dc65a4dcf9af0cbd138e3e3ba29f82b7a684f7cd4717305f1b90ac9e5062f259238d5ce54a2cf5cb52da519cda739f2635b34ab5f34f2ced96b76e12bfdaa29da418,0x3da399bec3ad958387b885b7df3316f0771b70c67e4ee2ee5763850cdf49fcf0cb225a3c9c2a5f9e8535814815c34caaed0eb12d8eb9d6a2ace255,0x11250231690704e4562524e62f0ccca48c4dc4a01da18998a3a9be3f53743957d4828ec7aa7ed06b153a0bc2091,0x243e2624c62fc7cc44894d5c9c13a0298ca259b22f4f940d53f4586ebea9fec76a94fa0cb5ece,0x9f2980a149a61f4c33eb5094364eb56992be6a2cba0da9d0a,0x2ac68feb5299879ee9db46,0x1ef91983,0x1d0857bf,0x1d1795fc,0x1d26d438,0x1b361275,0x194550b1,0x19548eed,0x1763cd2a,0x15730b66,0x138249a3,0x119187df,0xfa0c61c]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2AC:LensData:=⟨6335271,4820000,5483,2376566,24638288,16661867⟩
theorem n2AD(tab:Layers (unitR 11168834))(hs:n2AC.Supply tab)
  (hb:n2AC.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4971527,260,[0x44d3ae4643c8929de8a2a088d3356493d16914268b1c2cb324ad4d36da63d6e864eaaef6dbcf10ddd5e071e0209de36bc5ec10c63c165995d8c19678ccb73fd2c540d2d96ea7e80ea9a82edda05525a3555dd2452cbbc,0x117cef91e4f6e1a8023228b23f475a45045b951c96c86b52caab7d35b89921bc996e7bc2b73bc9b7bd182378a82f798a718d0511a10694e58e32a5b2356ad004b45044b8d7aa2a05aa9a0daf67f54f68955d5ef86d12f9ad2aca459bb71,0x287238293a46c15ac5135c252d8ac9ab60cc2b8f1dbbd949c0199a4bc5379bccb82cb82a78f83779e9b19505f1a90793e5a633e5c63667d01cb6d054bbd1aa1a07aa7a0fa367f54d6895594ef76d12f82d269a460ab27,0x1170f05220fc97a7d22fa92247b55974fd5c052b76c68b36cb6b8cf5b418e1bd998a0bb636a3c837e438077708297968b14501718705f1e4f229a5723264ceaca04fa4b0cba6f9d9a8d9fa9b6114e764952536e96c32f06caa7a4720440,0x297a4eaaba65a35c35325eb55f52cb8b8ed04be2b5bbd981c51a258bc1379bd338db581978583c7ad7315903b19b084ee4f62be57634dece9ca0cf94b1bfa649d7a819f8835e94d162350f0ee26be2e96c5e2a4835d59,0xc6ab44cb2b9a6db398ddbc99850bb1368bc2b7ca57f576581778c53110ff315503cb648222e5062c18cd94924e8ca3b3a459b6a629d86b5ad4935e54d0dedb6b6ae1ebe1ca294b672,0x3bfb79bd0b8d1780a78282a7a83712701b1670627e48a25a5062e91cd5c92ce54a427a399afa569d0535834795bd4bab6d3eb16daeb957a2a60f8c,0x114904518708c4e49229e50a32cbcd44934e3ca51ba279aba469ce3f55945759349886cc2ac2d32b3d1a2b768a5,0xa0e991a2a9b22351b42155346456c46a42cbaac4ca0c8c1be,0x20da1ad7,0x1eeb73f1,0x1efccd0a,0x1d0e2623,0x1d1f7f3d,0x1b30d856,0x1b42316f,0x19538a88,0x1764e3a2,0x15763cbb,0x138795d4,0xf98eeee]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bf:LensData:=⟨6434884,4840000,5752,456644,26716500,21472056⟩
theorem n2Bg(tab:Layers (unitR 11168834))(hs:n2Bf.Supply tab)
  (hb:n2Bf.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1382857,61,[0x261fa6ad,0x262a3392,0x2434c076,0x2169ca2241dab74c94304e244e7eaca998af89d11d8055a585960a5b4f302b57b0e4f00243f4d5b,0x39f3063d33414e8747448d47b0cd3550f94051c1dab826cacca83c160b57463159e8ed4ac1ed90c6d2dcedaa9d69b366beab9fbf9bb0518717da8897f8a602449da40,0x3bd3273d8348468ae7828e07bebd3c116d41d1d9bac4a7a2cea86bd62158d6335a386d72c4ad92c731dd41af5d7db3e4bf3baabfa3b24d87e7ec88a7fa9f22b10723f11f466b246a6d6496982451f6ec,0xf48cf4fc8d910a349eaa439fcab50546d52048d66b38a14b68a4ce58c96819216e9fb63b1b36db26c375c6cc76d6e08afe0ec0ffeee526225fd625a0165c8e446c9444dcd9af9219ba92d9f48536949737f44245a1398,0x3dc34a4023773a8ee7c29348129d4351f14b12857ad3a88ae1a99b563a5ab6545c976da4c7edd2cb4fdd95b5dde5bbe0bfb3b4c043bf4588c7fb89c80e8f23b123255143266ca4866f64c25d20cdb525ce1cdad5a46adea519e24623044,0x7f06c084872a65254fe530d0b52a9724c2ada65ad5c65315f356266cc6b92d1ebf4e5be9999c95a55ebcab7ebe0395c182b79a8547c58718305f1d30b51e56a3166063ba4cf7cafd0acc3cba889f3aada1a9b6375196815653eed2c82f5ed167a27119d6,0x85072c8a6794452ed0a53a1174eaa725eabe278255e255260f58456ceabcad44c2ec5c219e1cd5aa5bbcd385be339dbb82c79e8577cc7b17b0611d10bb0653a3065de3b61cefca9503cbec5a6f9e3a96a0c8f5fd4e764953726e3ac0eececaa5a2800368,0x1385169439234aab7a71ace28b1d5f85726275a44ad0cbf6d6ac5cadc41a29cf5aed7bcf38a3e5ba2338267a28537d16f1670551bf0b2ee4ee2de59a395ece3c9fcf8cb63fa4e9cba789f7875b34a56074fb16d96b7ae36c223a28eecfa,0x143522d4dd2f46ac82872deaa0976145936415c53ad30c2cd8ec9295c71a6dd2db354bd03903e73a8ad8247a48527d5631510511ab0b0d64ae2b256236dbcd7497ced4af3ba319b2a5c9e07b56746b5bd4c4feceaaded92b8e0a29dd68c,0x5df55d60c59026cc4bc2d20c2665bad995c69a610bb8377bcf390a57f47748227a5530f0ff114d052b63f21f24aa2b58cbfc804d6c9835a03984a309b36f50d40f56546ae6c3aa2ace6ae1da0acc01e,0x5fc5856265b616cf2bfad4cc5e4dbe19f1c99ab8cbb937dbd0b969f7f17768207a7470d6feb13504c9e3aa1be4662815cb4c774cc48faf9e396da1199d634c33cf51f42ed6b7e996c36a55ba0bba9b0,0xd22c40d7aca235c15a4dcc9b149bbcb843d439d197ee77d81d7af3b0c6fe51250488636219e41e2652ca6c6e4be487299c29519f19825b46f38d4cb3eebeac28eeb7a9ad8a0ca9342,0x1b719adc19a6c4ba7b6f3bdb878f7c37527f17832b06ef8d0ceff06e2b20ee3721b4fc90c584a8c71239969269c59574b417335477398a6a02842abe90159ed97cd4,0x3ac3793c1b90897c675a7f378b1f060f930bcff44e26a0ce32a194cc8544f49d4681d97590e9a49403f3c12f341f3568e9427929fe85529ee86666,0x1054f9b0acffa3623a0b62f21748c79c49490c61959548f7983928333732af3d33127687e6fa93a7bcf9ef74ff8,0x219602a2420e04c62433c7944c0f9298c79578f8273132593712bc5e7ba6368766f8c9d06398b,0x90a8b89368e7172c921b32327a3e6fe59e7b666099d15231d,0x126d1cb2c32261e6424ea6f25a459b240caf,0x1b32f641,0x1941dfd3,0x1950c965,0x175fb2f7,0x156e9c89,0x137d861b,0x118c6fad,0xf9b5940]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2BP:LensData:=⟨6434884,4840000,5752,1247690,26285093,19275220⟩
theorem n2BQ(tab:Layers (unitR 11168834))(hs:n2BP.Supply tab)
  (hb:n2BP.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3226666,163,[0x28a23c29724b4d5b55185cd534a2cb4b72ce0ba555bed979c3d9d6c80243d8b35,0x7b867e82a6fed51f4f812c906dfa8ea40aa6a5bc55bd5215e955392cc2b82d14bdf35c05999c99a3e8bd0382be1395d38407a585f7c8ab1bf0891f90c95e60a38e65e406c82449da40,0x8086d2840714c528d0252f1099caa0a53aaba613f5df5455f355d8acf8bc6d1cbf125c65a05ca5a4e5bdb38ebe23974f8527ba85e7c9a31dd0ad1f30c94e62a3ce64e3fa9d134c7d174ccd5ac2a2bacaa34ae2451f6ec,0x82a6ec86a738b52c906533d0edaaa725b2b426abb5e955260156e7ed14bdcd3cc0d0dc91a39cd9a923bdf3943e739dc98577c28657d3971e10b91f90d53663a3d666240a7d134c95184cf51abfa2bac7a35a6245a1398,0x4bc4254de44c5eab8982af49c8d57d9581845601db4a2fd35630bbf72c6997416b182f88e62face8f16181f221c1f723c7b43248243ac99918fb99d9099744d32b46134536b028aeb228d66daad62dadd674f24623044,0x83270288c768852cd07137d1394aa3a5b2b9a73af5e054a60b57a6acf0bc8d44c24e5c2d9f1cd1aa5ebd13873e539d418397a685f7d08719507b1df0cb1657e33a6123d63cfa4b250c4c4c9a849f9aa7a1d9763151167555936eb6c76f36cfe6a4715cbb,0x28423829aa51a15a250b5ce53c4ec76b4accebaab5b518f9bfd9b99bb636c3cbb833780477182d79d73139011189066f64ce282566325fce4c9bcf74afc1a5f9cda839f4875e94c762f51316e26be2eb2c763a2808933,0x5c052e5ec55f3ac9eb84cf8be695b8d94dc3da094bb9373bceb8b2d8067768307a46312901517d06ed649e26253e311bcda495cee4aabba469b8a6d9e27b5a54955f14e4fed8eb5ae22bfa0a28fb5ab,0xcd0bc2d28c226dbc99adc7da710bbeb7b3d4392a58077818327af53121017177070b646a2525123058cd1c8f4e64a533a2b9a7a539d26b56745f5b94b4e6ceeaded8eb85da29ee223,0x1c09a01cb5abcbbc1382bd739a9d8077858337b54310f0171650729643222e4de2e54cc5c87cdb49eada0f98fa399bc5f51d42956f47ec6c4aa4eceaaf59a2ae0e9a,0x3aa36b3c0383937d97578047872f0b2fb910b0187637a17242a2310caf4714c5488a59e3962a0e9904f4c53cf51b428aeb9e99ac46a4d6a0bd3b12,0x7da7628047911f0a8fb91010185633e1623ee21ccca5469cbb4811d9c594e9f197d434813934d73ee8eaea90eb9a9c53a0cc678a,0x231a14e3c62088c9b464cb147c159a793a9d3969334313574873b26ea3686eae6928fa0db9402,0x97990c9a593b233d52fb42d358569827baa2e870b9eeac079,0x28ce73297a7e479ef9ecf1,0x1d091969,0x1d1845e1,0x1b277258,0x1b369ed0,0x1945cb48,0x1954f7c0,0x17642437,0x157350af,0x13827d27,0x1191a99f,0xfa0d617]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bq:LensData:=⟨6434884,4840000,5752,1498971,26159740,18588271⟩
theorem n2Br(tab:Layers (unitR 11168834))(hs:n2Bq.Supply tab)
  (hb:n2Bq.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4148571,214,[0xcaca24d8cb2169e6197a001b4b946c3d049c40582a1a8e0a729431d6c94457694fa5b28adb33b2efcf6f165671367ca2f2adeaf6ae31560d5e6a149eeabc6a41cc77c2bd99748d998c8f4b343d2f145d3256c2449da40,0x34b2ab36b2d0527d669e80e6e2d5224fbd28d035ea9424729fa54c15ca52c5df5448ecd0b9ecf4bc925c159b1c55a026bd3384bdab8d4f8437ab8507baa31bf08f1d50ab4e5ee3926163c2ad0e4c0512cc555ab8a21ac0a2aae2451f6ec,0x1fd1b0a0d9c3af49c3fe4ba4216ea72942aa6980ed7654f57c55660b3a2ef3452fbc571467972768f8ef5ce32f7ce5926135ece16df125c734294794304d9848eb98e8f89f43b31344d32946aea886b0a8ae9da955fdacd63d3245a1398,0x8006d284e72aa52850153110b58aa0a532b0265375e05465fc56676cfebcad2ec04fdc5da0dcb1a720bda38e3e3b99458507b98607cc8f1d90ab1f50cd2660a3c263a3fe5d0ecc3d134c9cbab7a21abea2b9b6a15776af5893efb2d56fbed727a4623044,0x7ec6bc8547327d240fe13150cd4a95249aaf2662f5c352d5f65656acb8b8ed1cbfae5bd1981c95a51ebc637c3ddb95bf8247918507c0831750511cb0ad0e5422fe5e63ae2cf34aad074bfc7a7b9eaaa2a14936214ff66d5512ee92c4ef2acf26a473ff79,0x279a2d293a4a9d58d4f65c052e46c4eb22cb4b90a5b058a9bcd9857bad3623c5b7cb37f275d8227916f116fed171050e648a23e53a2f9dcdcc934f2caabfa4f9bda7a9eb835cb4a761f5010edeeba6e8ec562a285ceae,0x5ae5205e15592ec7eb62ce2bd275b4d905c199e51bb1b6bbca386a77f276782379b57102fed163054be4562165122e19cd1c8cce8ca535a319a7a5d9d76f57d46b5d34c6e6d42b0adeabbdda2979de3,0xcb8bb0d1ac2045b99979c61a54bbb6374bcf3901d7f776f8287a5430f8ff515b05e9641a1fe4da2d14cc5484cddc9eada1498ea439c15f53143158d492c6c86a76d3ab319a2a96d18,0x3a135fbb937a8f7c77457f977b2b09af950ff0026e35e142426218fcaec6dcc7488239e2961a129944b4cf3cd52f432a6bc69aec82a755a0bb3c4d,0x109af9f0fb0083e32213e3e6214aca1c65cbac80199c39469f597c3b47f38f4df3f67eafa90abbe9d91a0cd0b82,0x22fa12a3ba2005c97460cb047b0f9a59319d69672742b35148f3ba5ea32866af6938ca0dedab7,0x13d12f543335e369667b2a2687c79ef0a9ec,0x1f027921,0x1d144856,0x1d26178b,0x1b37e6c0,0x1949b5f5,0x195b852a,0x176d545f,0x157f2394,0x1390f2c9,0xfa2c1ff]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2AX:LensData:=⟨6434884,4840000,5752,234496,29198996,20718739⟩
theorem n2AY(tab:Layers (unitR 11168834))(hs:n2AX.Supply tab)
  (hb:n2AX.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨968000,48,[0x2c189e15,0x2c2276ea,0x2a2c4fc0,0x2a362895,0x8a079a8d27d89536514d3c11bd6aafa6eab927b350002a40016a,0x3d134c4033842a8aa7aa9068127d3751654212254ab0a70ac42872f5e456560958e6acd8bd0d1ac1ce5bbd9c1c35a4debbd379bc8b89c1002a49da40,0x2349f3240a021d4ef46d5054874aaea9e6b12a16ad7d95e582163d8b3dafd345b06b570068070e69072f0ae08f22e26f6011e26039e59fc4440444940a4390e88d9148978a02a51f6ec,0x23b1fb24a20c9950047a51b49b42b08a08b38a429d81d6218756896b45305b4eb113170c68e71d6a36af1ce20f3ae46e6041e4e071e89dc4b40a4504113d91689a9208a68202a5a1398,0x4a94204cb4492ea6095aaa09a47d6f14d57655592b242e0330aefab6d364c6e96675eebadaeee0ddccdf99d85fd9dd5ac37bf543ebfe398f28738fd882772f31ed307206f68165fa81e621f828623044,0x4894064bd44022a1c916a8898c6d66544573552d0b0f2ce3292ea276a26216d565856e4ed4ceb0db8bdebdca9f81d7d9c19bda4313f3358b58368e4868732711752cb1d4ee6fe4f27ae5aded204e1d35cf83fac2a44aeba718368558d6d95e30ef2ad1efbedc61a872be49,0xa5a95eac49d4456b54bd78d5a8cb16ad8331af51f6ae6316e366a46e5cd64ec4dd29deb5cc5f81da15c163d8c2fbf3af8ab8308dc8656325515f2b31c4ce69e4b675e581bd12cd5d29ceeb9aa2a29ad0a597763f54d6995aaf6e72c8ef22d45fa8834c4f,0x17095257dd6107b1c2e2b36aff956b363b6e967536e5cd6eec8de07dea5cc9f79da91c0fbd6c29bf2a78998228cd85a5722713b28d1a6b66364626fe5317d00cc8d19ce2b3a7ba06aaca396b5e74ff649562dedb2be2e6eca5ca893da55,0x302ac631cae30967f6076b664222decd06e58d7a55dc5be5e9dcccdbf63bac113d71f8627f0898829471bb0cd22513c9655e3866324614ce6cae5004c92ba479d1a79a065b5814955e7500c6ceab12db2be59a6a4685a,0x68a6176c065112df6d1ae60d8e35dc5bf9e9dce09bf13bac0c3d7178537e688981f371930af1ff1207e4e63365c24191cd549f4f04bb25a209afa549e64f52144958b4b6aec16a52ce6b296a6b4f660,0x1db1c0de89cf45bebbb7c07bd4918437db87a8152b15f08f1cf1026646e2ce54a3b0dcc3c8fcdf4ac1f9f298ba299c4434bd3ef52945e8eb3a98ac12a693a6c58466,0x8157ad84b7e6170f90331650a43e39e1fe47a2e49ca9c75cc5492979bf9579f7991374573874c53f876a5e8beb369a0fa4d6126c,0x10cf01313d086263361aa4162946c97c694b34858f9969339cd96d273ef33545f3a85e97a7f2a5a8d4ca4e6a071,0x47e44fc9946b8795d9009949391737f2c33ed3363e89670a9767f49a2f72e77,0x132327338f2e21e7b66528927385a307bc7d,0x23184a82,0x2128d888,0x2139668e,0x1f49f494,0x1d5a8299,0x1d6b109f,0x1b7b9ea5,0x198c2caa,0x179cbab0,0x15ad48b6,0x11bdd6bc]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bb:LensData:=⟨6434884,4840000,5752,846790,27225285,19931769⟩
theorem n2Bc(tab:Layers (unitR 11168834))(hs:n2Bb.Supply tab)
  (hb:n2Bb.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨2074285,99,[0x262a3391,0x2634c076,0x4a24044bc4237aa7c94caac9850d77d5097d55724b3e2f1b47afd4d00243f4d5b,0x2041b7a1d1d3ad4a840b4d643f6ea88958adc9b6f57915218295ce1b422f4353b07c771e68873e6ac96f7ce46fb6e8936161f0a1d1f828c7e42ec87c3cd302449da40,0x2141c6a211d6294c242c4da44866ac098caea9bee57e55918315edfb4bafeb53b094373469b7426ad8ef96e70fb0e91261a1f421cdf765c7fc3648443c4d99b9049a390e9f47134147d353442451f6ec,0x21a1cda299e0254d14384ed45a5aadc9aab0e9e6d58295c9881635cb52b0735c312bd73b6a974c6be82fa8e7efc8ea3161b9f661edfa63c83c39c89440499a090c9a99179747134948135f34245a1398,0x8827528cc7a8853751153f91b14abc270acaa822f61257c62c59b6ad60c2cd8ec64e5d25ad5d75b35ebf0ba6bf93b13f8777e58877f78721d0f92371191669244a6ba4823d1ccd45214da49acea3dad6a479624623044,0x86273c8be7a6653290cd3e519d1aaf266ac6a80ab5f756262559462d16bf6d70c58d5c79a3dd25af9cbdab913efba7bb8477b98707e57f1bb0972090ed065ba38665242a1cff4b9511ccd45a93a02ab7a298f64552f68d57b26edac9af66d2e5a471c10c,0x28ea45aa625f9b5b75205e655446ca0b74cfebdaa5b91951c49a197bbeb743d538c338147808417b06f14f0331a508ce64fa2ae5a2361ecea4a14fecb73fa659d9a8da03835f74d36435270ee42bfeedac9e2a28151d4,0x5d254560057932cc2baad20c1085bc1991c81a5d3bbfb7a3d73932b80e78383c7b45f14302519d084ce4be29656e351acdec9a4f3cb0b7a499c0a749ed775ad49b5ff4f2f6d9eb6ae3ec15fa290e29d,0x5e856561659922ce4bd6d42c3c5dbf59d5cadaa0ebc3b803db399a380c78a83a7bc4f12b01f189082ae47e2665363297cd1c91ce84a931a2c9a7a579d56756945f5bf4bcdecf2ae2d9eb95ca2a07365,0x1b198f9bd59c89ba8364bc037e197da7548097863b0befbd11f0228e3a618e4662553cb9c774d0c8fa99fd977a2b9a85b50d403567460bec3ea2aceeae58a0b0042d,0x3abb6d3c3386917d775b80678d2b0b8fb511901a6e372182432248fcae4704c6489239dc960a0a9914b4b73c1515422a6b82982c36a415a0bf94f6,0x7d97618087941f09efb90fd01e4e32a14a3e6214bca2c674ba4801b9ba9499ea97b3f46b37d4cb3e08eac28e6b7e9ad2a0cf25be,0x226609a3221647c89c4e4a1c67939899179b994a2f40931b46937e6e9fe822abe8e8f9edeb686,0x47e448495c608b96d90099b9321f3bb2e34193464e93a7869fa84cb9eee474f,0x136529f3c13022e8766d693279c79efdd817,0x1d0d68df,0x1d1cf9a8,0x1b2c8a70,0x1b3c1b38,0x194bac01,0x195b3cc9,0x176acd91,0x157a5e5a,0x1389ef22,0x11997fea,0xfa910b3]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2CL:LensData:=⟨6558501,4860000,6049,747486,26650526,21150886⟩
theorem n2CM(tab:Layers (unitR 11168834))(hs:n2CL.Supply tab)
  (hb:n2CL.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨2082857,100,[0x262a6036,0x2434f844,0x2051b62159c93d4a740e4c54318aa88956abe9972d7815217e95967b412f234caffd371e68673469eaef7ae44f9ce73640243f9052,0x3702d33ab3145a81a6e8886762dd2a5045371125faa2a56ab9a70c55e554961057996d00bd2d50c2b3dc6da15d01ab68bddb8fbeeba2d58557bf8757e2af1e10b521b0f56663a3d669244ac8244a2860,0x38d2f13b031a5685072289076ed53090b1381139eaae2632bba72c35fa56061257c8ed26bfed52c312dcada61cfdaba6be43983ed3a2518607cd8707dfa71ef0c920d0eb5663e3f267242ead15cc9d1bcd0d7ac2a2facda3cb22452cbf7,0xe64bfcf0ccb93a199cf22c9e4b14d04374f345f72ad09aab109f2fd8115b58856361b4db04b5ab13c77366a074d6ba92f96e74fc2ea736195f421e1f9a7c7d435485c3ed19938fe9a2910a744f33146934f4eafe8aeb2e8e6ada9561daf568d7245b6f8e,0x39b3073cb33e4687073e8c87a4b53510f13f51adaab826cacaa81bb60657462759b7ed3ec14d7cc5b0dce1a91d4db0e2be5b9ebf23acc98637d08797e9971f50cf21b0fd366423fa68a44e7d10ccad184d34fab6a25ac4a35a36975756af5934ef7ed42faad729a4641325,0x3912fd3c53383a84e7268b879ca52f10a93c518d8aa8a602c327c375e655561958c76cf4bd4d58c40fdc359f9cfdaca1bd03893e83a2458327a58607d68f18906d1e50cf2e55632260a3de6cf34ad5084c3cda769eaaa0a169f60d4f565f54b46e56c2aefacd29a4730f8c,0x7be69882670c5d1d4f852a90711a87a3c2a2a592b5a55135da54c62c74b52cdcbc2ddb398f9c099d5dbb13693cab843f7f676782779b8311cff517d05b0e48224a5423123cd94924f04aac9a449b7a709e5935a94916014ed2edaab66e56c1a6a2820bf4,0x126902d33d118da9524e2afa6b235b552d5eb56756c8cb72cf6be4bdb59925c2da09abb2b6cbcd388b97ef76a82279f770fcfe7163050fe43220a4fa2da0ccac88ce2ca1c3a22999a529cb8b55f44f5bd4af1ecf2aceda6b8e4a291085b,0x12fd0d93cd1c09aa2a612bd27d9b5cb54860158246ca2b9cd0ec10a5b71955c49a356bb13703cbb8c317e876681c79d6b0dafd9143044e63de1c64aa299dcbdc7dcd6c97bd9ff980a309b37f50740956746d06c2ea1eceeae61a2a004c3,0x58e50b5c35452ec32b22c9eb967da7d875b559592b93351badb6e297b172a7e67625b06cf6b0d6fd8c62f20ee3c61c9aca34604bd47b379cb94a9ff9807749f39f505408f6b66952c2ea21fa0af012a,0x5a552c5d75651ec4ab4ecb4bc05da998a1b6d984eb93354bae371237a872b7dd7634f046f590b2fc8ae29209e36a17d7c924544ad470339a59299d99606b44b3534b33bedea968a6b6297dca0bdfd92,0xc6cb86cd4bf645ac58e5b999c8bb93b5a3af3771d79e72b7d47644302af45096fb69624606631e1454c83c4ac9ec66ad97e90c9b39435f3e9305453372c69be7e2a928bdaa0ccf9fa,0x19ed821ab99006b7b33f39535b1376c6f97a173232fc4edf032f507e165f9a24207d1c6842ec8344b259468d497d90c5337b2953e7306b68e27069ba7e579edbf661,0x37c348395b638d7686fb79d73326fa8ed9014f485e119f621ee044dc594254744411f9238b695a8ef4732124f38d2c09e8066528de73149eeaf2c9,0xf8eec8ff6f38460b5f2a18e008ac4a418c65434998fb8989328d13b2c51ff3332708672a59e80267d19ef9ef30,0x2005e7e0d5f586c31c02c4bc1e118c98668fe89e2b25719b2c320a6664a4be7265a0e9d08eb98,0x8a284a8d78811f1fd14d2691bc4e56e40a6464e8b9d17e7ff,0x11930ed1fb1582e49233256640c79b26e467,0x1b35e0cf,0x1944dd36,0x1953d99e,0x1762d605,0x1571d26d,0x1380ced4,0x118fcb3c,0xf9ec7a4]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Cg:LensData:=⟨6558501,4860000,6049,1198237,26393058,19847832⟩
theorem n2Ch(tab:Layers (unitR 11168834))(hs:n2Cg.Supply tab)
  (hb:n2Cg.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3702857,190,[0x13a8eb1691201b31b2783732da5e77863c81c6f2ed188f012b50521a812332a4259c95a75065e754d9ac8eb56d04bd945bb192dc89a1eabc5b783deb93d782f78f85e7c2b31a10671f30c76e5e635665e3fae8244a2860,0x56e4345bc49074d5caecdf0b9569fb9ada0c1c1374963fb4b541e7ea6a934aa2977157514e97b555e4b392ec3442f94b70a67671f68e9ef4ee1ef74e4946111eb2155efe9c70c24c7842d5597d8e598b8f5af43530544d3215eada87ab068aecda9d5ddae563592452cbf7,0x16411697b131193672cc3922fd5280a6d685a730cd28d02931d0cddaa0a542b0a66bf5dd5455fb56786cf2bc4d28c011dc559f9cb1a664bd7b8cbe2b994d8497b485d7ca9f1c709d1e90c5465f63a26323e68d0b4c0d11cc8d3aafa1aabba29ab68f5676a558156f9ad32fbad5eba45b6f8e,0x36c2cd39e3054a8126e086e748bd2990393410f5baa1255ab4a6b3b5e254760556e7ecfabced38c170dc59a09cc9a862bda38dbe6b9bc784c7b98627d2971c70a31ef0cf2e5ea3a262e3f26d0acbfd124c8cfaaba1aab8a2aa368156169957b46f6ad16f96d469a4641325,0x3592bf3973053a7e06b885c7409d22cfcd3250d97a90a47aaf268355bb5255f756576ca0b7ed16bfcfdba5951c89a460bbeb76bda3944581578184b7ba8f14f0331b70a1264fa2ae5c63865ce7ca1500cbb4da659d4a95a069b5eb4d36495373ee2abe6ee2caa8a475b8e5,0x75e6347d46bc45128ec521cfd4ea70226a8fa482757c4e45b95265ac22afec9eb80cdab1855ba1955bba0b583be3773b7da7458137827b0dcfbd14d0350641a1ca4f62b21cccc85ce74a1c5a3099da649d48f5854695eb4d526d66b1ee26bea4a2875ea5,0x11c4fa12b50a88a81239a9fa5b1b5935055d154846c48b2ccc4bb0a5ac18a1bb59a56ba0b5a3be379b17d174480c7836b0c0fa9137024e63aa192492285dcbcc77cd8c94bda0897ea3e9b77f52d41959748906c8ea6ad5eb461a2990465,0x295252ab3274115b052c5ee56e32c6eb66ce8bea7daf98e9bed9f12ba2360bc0b81297cb7488077885b0a2f9d11b01cc635e15644a24d9cae46d4cbc8c379e1960a1b99d734cd3cb53f442eebaa9aac8aa91ea2aaaa25,0x5774f85b153912bf8af2c70b7445a0d7fdb01904cb84b433a3b641f79070d7ce74e47024f2909efaa9e26205a3561595c8f44e4adc6e2f9a49229e0961634553534c93ccceabe8baba69adaa0bc4fe5,0xc2cb38ca2bba25a45861b359647b86b4a3a536a957897107c77523700cf1b086f9c7e20a02a3021291c7f44349e4632797b9039b7942533ed2fd46737cb69ca7eeaba8e57a0cdf5a5,0x36cb3338a352897556dc79171c1efa2eb101cf3256121f52216054cc62426480c461d93b8c89799084336f27f3eb2fe968d26f29c67ed39edf9b65,0xf8ceaf004f30360c9f261be0248c5241b470c3b159118a894e8e8333052293812aa767d661e8ca71cf9ef14125,0x2075eea165fe44c42410460c300d8e68889238c82329d1d5317254566d654a7ce648b9f02e6e6,0x8b38558ee8940f22b16d2a31ec2e5de4626ce56079d148ca6,0x1d263266,0x1b37d826,0x19497de6,0x195b23a6,0x176cc966,0x157e6f26,0x139014e6,0xfa1baa7]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Cu:LensData:=⟨6558501,4860000,6049,1594699,26183567,18720787⟩
theorem n2Cv(tab:Layers (unitR 11168834))(hs:n2Cu.Supply tab)
  (hb:n2Cu.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4397142,228,[0x11a8f39240fde3a86237a97a4acb5ac5105cc5339ec98b62cd4ba54dbb5945c219beabc6b78bd3386d782d7918447abb31990631c50936e5b634660639edd064b8d104c35daaea11abea24ba244a2860,0x1e59981f79ac3b4703d04903f486a1e8eaa5892d1d6cd4517354ca5b28adbb34ae94f6ef65570466ea2f22de6f48e134e0b9e560fdea6ac68419c6fc225596c8d497a8e4af4132e342d2ff66aaa83aad686acda3d57da8d5ddb2452cbf7,0x7b26728046d0dd1dcf7527101dea8d23da9da51415b651e5d55418acb0b76ce6bb525be1971c459e25bc9b7ebd4b8b4d8337988467ae9f19b06f1bd097465ae3465ee38e9d054b850bcc053aa3a0eaafa1dab68355169756956f7ed16fa2d46ba45b6f8e,0x7b66868166f0cd1f8f812a5045ca8fa412a3a57bd5c05245e354c82cc0b8acfebd30dbe5991c59a163bcbb7f3d8b8dc983579c84b7b6971a50751cb0a12e5a635e5ea3ae6d024b6d09cbfcfaa0a09aaca189f67554968b56546f52cfef7ed2e9a4641325,0x79065c80e6e6ad190f2d2890398a7fa33a9e254b759a5035d654376c68b3ccdcbb8fdb398e1c199d20bb3b693cf386457ff76b8347a48f12f007197075264ba2725823424ce2c99cfacb2cba5b9c9a8a9fb9b5e34c163d51f36e1abd6ecac927a475e178,0x25fa12a7e2342555a4c25985045abecabcc64b3ec5a457e9b318e5ab95b4abb2b69397c67307fe76b770bef9312d008fe3e218e4b62720cc847e4e2499c3a28994a5a9ca8b57f4595e14c11ed5ab12e16bd63a287afcb,0x5734e45b05263ec08aecc82b6e95a6d821b5d9215b9634fbb3b6f2f7bd7307f776e6709af8310cffad638a14646a235ccb8c734d44903ba00975a369ae7b51d409587478fec86a4ed56b260a2997e1f,0xc30b28caabaa6da9186db899710b963543b4374257b87307f476f5307ef790f4ff4b632a10e4122017ca84674c5485b39db954a149906b4c13bf531432debae996c86a79ca2ab4c72,0x37bb39b9a35a1977f6fb7bb73b3b00cf05086f848e24a02a3361252c8cc4b4aa46a299a091e9d995a5744d3494c13c0beac68aabaa9958a0bd1ac5,0x77a7007b574026ff8efb070f7a661e5ffe2d60fcec7ac3e49945e219788fa9b3938473e92f745f3729e9da7e2ac28d54a0cee919,0x2195fc22820c09c6bc34489c539794f8db98b91a373832a73fb322768e67169d280d0a0e0b76c,0x9168a79528e62331323538b2b2567f26368de72cb9ef285c0,0x26fa56a7ea66079f045413,0x1d162266,0x1d27f0ba,0x1b39bf0d,0x194b8d61,0x195d5bb4,0x176f2a07,0x1580f85b,0x1392c6ae,0xfa49502]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2BZ:LensData:=⟨6558501,4860000,6049,325316,29199827,20723384⟩
theorem n2B0(tab:Layers (unitR 11168834))(hs:n2BZ.Supply tab)
  (hb:n2BZ.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1157142,48,[0x2e1cf4f1,0x2e2841cd,0x2c338ea8,0x2c3edb84,0x144925d5153418acb28b2e2aa5b761559a6415cb76d30c32d82c8cfdc59a71cf1b1a1bcab8dbdbba145002c4a2860,0x5284af5434ce5eb54a58b84a92cd8996b98f1721bb53b15b5db213b7286ab73a6c17ef46e58f66e7f0608dea20c5ee61c4f414455c1bc591e8a39298b08e02c52cbf7,0x5334b85544dd52b66a70ba2ab4bd8c96dd93575d9b58b1b364b29b772f6b57456cf72f5ae66f82e94f60a9ec60edf19fc53c17c5b420c19238ab9318bc8734125135926d1687269289a6c6382c5b6f8e,0x137d1694252291ab1a722c5288295eb56760e58f5acdabded1ac28c5bd19c5c41a49abbab7c3c738b377fa779810794730fefff12502cee3fa20e43e261fcc1481cc848a3fa00986a0c9968350540951b4250c2a641325,0x4ac42d4f347a3aa5a95eaea9f6956bd4c57d95f14b18ad9b3b2fe2d6b26356f567c62e64d6aeeadf8d5ec9cd9fcddedbc193db438bfcb98b18368ee8777725f16b2d71e8f66ba4d27a25c5fd15cd9532cf741aa9a2fae1a6a8764b55b6bb5cf16e8ecaaf62d8a2aa775c91,0xa80996b12a326d6f150d8156410b1a2e033e306256b16386f868352e50d68edcdfcb5e91cb1fa1dd17c0fbd3c31bf7b38958238d88696b2211332a31bcde61645271a55dccffcc4d1f4e5bba74a03ab2a447b5db4f365356ef6d9abcae86cbdfaa8aa5fd,0x2fc2c2320ae8996755fc6bf6493eddacf2e6cd8a8dd91bc5eb5cf13bee3b4c11bd9a98587e089e8295b19d0b9229148be51634e6264698ce04a4d01cc7b3a369c4a78a096b5574755d94fcdec96abed96bc9ca89def69,0x6736046bc6512adcacece5ed866dd61ba5e85cd8fbe53adc09bd4238377ce8808194b1530771e310ca646e2b658e3dd5cc6c8fce9cb42d9fe991a449d95f4df407569494c6b829d2c92ae99a8b138d5,0xdbacf0e4ed8c4dd15b85e3dcb8bbd93a4bfebcb1b81b7b78648033b11103f1a50d6863c22364e63611cac47a4d0c9fa79c595ca0d9a7534593934e9426aea668c2b829e96a8c48241,0x3bb3893e0baf917df77a8297c72b08efc7123060662be12e3e625cdc8bc59cb0c801f97f91c9c9967433cf30946139e8e93e7b2a5e8d92a6d7cbad,0x103ef8d0d50264620e0923361c09c70443c95c69979438e598d9313334328f3d93287681269693a7c8fa6eb1519,0x44fc22c754490f8fd8a39478f0232b520334b29c566e257e80e6acba4fe5e85,0x25b24626de5947a511a7f2,0x2324f15e,0x21383aca,0x214b8436,0x1f5ecda2,0x1d72170e,0x1b85607a,0x1998a9e6,0x17abf352,0x13bf3cbf]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Dd:LensData:=⟨6654464,4874000,6237,443170,26937095,22512706⟩
theorem n2De(tab:Layers (unitR 11168834))(hs:n2Dd.Supply tab)
  (hb:n2Dd.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1624666,74,[0x2622b4e4,0x262c9f6f,0x243689fa,0xe14bc0ea8c699a111c4a221d83d4bf4264df44a8aab8988af29c92d7d158183d5fe8b48afcb5530a5372e6967456afaef90e66fb6e9564024407485,0x3892f03c33316284a71a8b6790ed3090a53d11861aaca632c3a7cc75f455d61f58c9ad20bf2d70c4945cada51d41af69be3397bf43aad58607ca8807edaf1ed0cb22910b666523ee6b2466d8244a5f10,0x5fa4ca64e52c84e60c04f00cb97a199ce22c1e3394ce4384ef45d7ead09a4b0c9eb158095b58756324b4db0335a311cd73369f74a6b99ef96e70fc2ea14e18df421ddf9aac7dc34486c3e579928ff9a3912b345532f47335166b068bab3e8faddaed635b2d6a5b24536d60,0x18593a99e1569d3a530f3d33435687c7528d27b2d535d10d3fd1bdeab826e2ca282c160857562859a8ad48c18d84c5d25ce9aa1d55b1e6be839fbf4badcf8657d487c7eea31f50d521d1034e63a3fa686452ad114c9519cd357ab6a27ac5a38af6935756b159766f92d3afbad76ca45c7bb0,0x18613b9a315c9d3aa3103e134e5288675e8ec7cecd36d1214251f1cab92702cea87bf60e5776355a386d46c24d8ec751dcddaa1d61b324be839e3f6baecb8637d587d7f39b1eb0d121b1073e61e3ea67644e8d0ecc5d18cd153aada21ac0a36ab67d56569d58b56f4ad0af8ad4eba4658a00,0x32428a35b2cb3277e64c7f26cc9d16cf092550098a7b22f29824eb95914fa5ca5377ac56b2acc6ba10db258bdc019a62bb13673cbb83497fa76682e79d97122fff189069364a225a5663267cdf496cf74afd1a549c3a839f4a75d34b362f5114ee0ebbaec2c72aa2747140,0x34f2bb3842fa227be6a0832720851d4f892c50895a8623caa3a5c3359d5105d754e6ec66b42cd8bbcf5b218ddc059ca0bae3663ca383437eb76182279a8f0fcfdf16904f2644620e51a2e65ccfc8b4e94a5cda309a3a629d79f58546b5e54d13ed4eb1ae0abe28a2835881,0x8086f687c7766525501d34511d2a9124caaea6c2d5ae5255e956466c72b64ce8be0ddb298f9c119eddbaab673c7b853f7e075a818794830d4fc914303d0e3e21ba4be29e3cc147ecdbc9ac9a0a986a3f9bd9752741f58d4892ec82a5ed4ab326a2923fc2,0x85474e8c47cc4d2c10b53ad1b0ea9925a2b6a79a55b95355f55755ac80b7acf6bf6c5b1d911c05a09aba6b65bc3b84397d375180d78e7b0a8fb111b026fe36616244624a0caf46f4cac8bc39e2963a1999b8b4cd3cf53943d1ebaa9aec7ea8a4a2a12703,0x11a8f9d2850947a78236294a55995764f25b253246bfaaf4c72b72a5a11805b019017b85b443a3b63b379270f7cd74d6f030f2d0a4fa6e627a072362165ec92451caec6f3f9a99289e29638345d35d4cd3cf0eace8cebaa9ae2a0b00e44,0x285a49aa22689358c50e5c754d3ac10b20c88b9c8da29831b1992d4b83b473a1b66ad78370b7bf7496300af11082f8ad620602a2f2119bc7ec42c9c4613b97e9019b893d7b3f330546537afe9e67faaca8e20a0bef584,0x293a5aaaf2788d59d5295d75682ec28b40c9ebbe75a2d861b1d9591b7eb47b9cb67277757017b17405afd8ef3050f6ebe18dfc627e0b99c6dc3448b452b59518df98d91c733912ad407324ee8fa7369e6821ea0cddcc5,0x5674f559e53116baead4c22b4e4d93976da21864cb62b293803481f73c6c97797084af68e82fe0efea6099ee218dfd96c4ec1546d434b19158a29518e06731923338f2acd680e6428fa735c9edcc406,0xbd2b02c42b7c359557b1a3d8a8ab6332c38134b1b7336ca76f7083ef40e6efb8eea8e035e92125f8d3c3d408c5bc282b8e787e9248bd5f2a91d9321252c671a56680a65999eebab47,0x19717f9a558ec7b61b2fb7eb4e957256c676070432f18e50f90ece7dfb9e420adf3d1c2b3f9c49c18a58b985b8f68995324317d2bb1f8ae62649671a59179efa9288,0x34931ab653388b6f369572d6d222ea8decf20e685def1d61fe1e58dc0f3e042d3ff1f8818228bd861471c710b2411869652e3a262249949d0979c8,0x6f169e7296d916e8ede8f02e6245e91d2df79e20abfdbd3c1bbf2998587ff89583d3b1610bb1db1367e43a2d652a3cd19d186109,0x1dcdc81eb1d706be53bbc023d9918217ce85c80b2b0f304b1690c6663421f64362ece9b27484a,0x3d73b33f3bd08b7fa7b18347ed1f08effd1050764e25212e33e220a9b362f8b,0x101af9308b0082e16604224e1307994516cc,0x1953fe0c,0x1762e54d,0x1571cc8e,0x1380b3cf,0x118f9b10,0xf9e8251]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2DN:LensData:=⟨6654464,4874000,6237,1266534,26430947,20044907⟩
theorem n2DO(tab:Layers (unitR 11168834))(hs:n2DN.Supply tab)
  (hb:n2DN.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4177714,216,[0x1e7198a049b93f46f3d24a740f8ea208e8a869592d6c54557815267b292db33eaf2d36f265671a682aaf24decf6ee3f5e0c9e5e155ef2cc6941b47942d5b9728d69908f7bb4252ed45b32b74244a5f10,0x1f19a3a051b93d4833e74a740f86a4490ea869592570949d77d5225b302e333daf24f6fe665716680a2f38e06f62e374e0e5e82135edeac6b41ec74429579738da9838edb341f2ef43d31166ab2852aea88edda4558daad5fdb24536d60,0x7d86a2832708e522cfc12d107dfa94a47aa7a5d435c652d5e95548ecd0b96d0ebdd2dc119b5c81a366bcfb84bdcb92cf83a7a48517bea31ab07f1d30ad4e5ba3666063bead044b9d0ccc355aa1a0dab1a1eaf67554d69156d5ef62cfef96d36ca45c7bb0,0x7dc6aa84871ed5230fcd2f50a5da95248aab261c15cb52e5f355c86cccba0d16bf31dc059adc89a424bcfb82bdeb93cb8387a48537c29b1a107b1d10b13e5a23565f63b67d024b650bcc151a9aa08aaba1ca766153f67f5614ef2acd2f62d12aa4658a00,0x3372a237d2ee4a7a867683270abd1b0f612c1085ba842382a5a5bbb59e50c5e05517ec72b44cf2bcd0db398f5c319fe2bb13693cfb89477fb7678367a59311d00118f0792e49a24e5763366cdbc954f74b1cfa4e9bca839f4a35bf4a762751146dd2b8ee9ec629a47731f8,0x1090e291a4f512a5e214280238ad5584bf59c50766bdeab8c64b46dda2d7cdb318e1db90347bb0b69bf7bb7257fa767830a0f7f11afff0e3a215249624e3cbe476cdb49547a14981a4d9bc9354f4335bd4a72ecfaaaedd2b926a288d9f0,0x112ceed239014ca6ea2729124ba356a4e15af52952bf8adcc82b6cbda39801b4991d9b903493b136c377ab7247ed76877078f610f8fe6f633210642e209fcabc68ccac88c19e695ba2299a874eb3d556145116c0e9e6cf6ada3a29a81e8,0x27ca3a29f25e995814fc5c654642c12b0ac9cb9a9da45835b559555b8cb4abaeb6e2f7a071d7e37636704ef4b0d2fd2d62ba0ae3be1c1cc9a4594bac7abb9ba9389fa97a7b48137d4fd3fefeb16912c0aa120a2ac29e0,0xb9aa90c22b2265955745a65864fb6c32cb8e350a57606dc7a472352fceec9056f54b61bdfae2ca0c58c78c39c99c5c339778f59b99396b3fd2f747f37ee6a1280ab12915da0bdd1d8,0x1961779a71898bb6ab2db8d3519d7536d979772142fa0eaf02af3c96139f5224a06d4c65c29487c4c2d9488cf98b9155f38b29940f322c6906726a0e8359a0cf79d0,0x34d312b6eb369171769d75b6e52ef2ae36fb2ec46e035e62149f810c45408c6742c2390288e9478d54f2ff20d38929aae7f661290272969ee121c8,0xf06e28f8ceb64dfc1e1a0d5f38cc31bfa45441e1d8d18689168af3f2891ab3132388e6de5267ee63d29ef2c9c0,0x1f55dc6061edc7c1ebecc40c0f938a08418e58882f21314929b1d66e5c64366da550f9f0471b8,0x8658068a984d1f1910d321b1604e4b23365c244ca9d1619b0,0x1d27c1a8,0x1b3969a0,0x194b1198,0x195cb990,0x176e6188,0x15800980,0x1391b178,0xfa35971]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Do:LensData:=⟨6654464,4874000,6237,1695981,26195486,18786725⟩
theorem n2Dp(tab:Layers (unitR 11168834))(hs:n2Do.Supply tab)
  (hb:n2Do.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4641904,242,[0x16ad43d6f948e9b262d832eae1d56ed6516fc662aef1ade2f36e03660b5e4a0ede82dc6441946ac1fdb9698cd9748dabb4132db4292f374244a5f10,0x7706387c06910d174ef1208f963a7e23128f243cb5a05015bf5239ec7eb4acb6b8945b89911bed9829bc0373bcb3805582278583779caf17f04f1a5079665863125ca35eccff4b35074bbdbaa0a03aaea13b767954969556776f7ad06faad3eea4536d60,0x77e63e7dc6a8f518cf11238fd21a81234294a4a475a45065c852e92c8cb52cccb9b35b8992dc019b27bc1b73bceb82d182378883b7a2a717d0511a70814e57630a5c2362acfe4b15064bad5a95a00aa5a12af6695356835555ef4ace2f7ad1eca45c7bb0,0x7826447ee6bced190f19258ff5fa80a34a97a4e435a35065cc5348ac86b4ecd2ba525b8d921c159be5bc13743d0b85cb82178783c7a69b17304b1a50833e55a2fa5ae35e7cf94add02cb8d1a8e9f7a9fa0ba76555276715494ef16cbaf46cf69a4658a00,0x74e61a7da6b0cd110ead224fd1ca70224292247bd57c4e55be52a82c2eb02caeb890dac986dbc197a3ba5b5b3c437b497e575081f78e930fafd316d04b2e45620a5362f26cd648d4f1ca94fa449b1a779e89f5b549161b4fb46dc2b7ee86c4a8a4775c11,0xff0d89104eb12a4ca0026f224ad53649d57a4e566ba6a74c2cb02dd9bd75dac5871db85b39ba535b3d7a570f7e47508307ef550fafd50e36611245620a2cb946ecd648d47a0b977a439b18f54741f5b349126ceaa9edc2b7e5a2892e22,0x25b21327da37a15494b958d5024ebb6a98c40b28b59cd77dad98998b82b3bba3b5eb579770a7d774d6f050f370d0fbcee2fa0b23f21b9eca74614c5c813f9de952a1a991834db3c754f43f06c069caceaab61a29b0033,0x5614d65a451e36bd2ac8c5ab58859dd7b5aed8d13b7fb3dba1360ab78c7037cf7495f028f230aafaac6282062386171ac93c52cb3c73b79b392c9f196d7347336f4ef3eeeeb128fac029f1ea2acd244,0x18f16c59fd7e4cb6231fb843431f74d6c879070e46faaea302ef2c9e189f662920795c75433496455af9718ee9b2932633f32ed471370cea167f6b0e8f9aa0bea455,0x361b24383347957416c678570d36f88e8b010f167e109f2221a0391c60423c81446259438c49859095338328f405316ae90e716a0e8216a0d07666,0xf5ee7efe4f0a560a1ece1a9fe4cc4dc15c6f4389d91489f9578e54330f2313952ba8e8026329067412a0e24877,0x430bf8c5241b938d48659178ab2f2911b131723c6e6f25327fa644e9ef41a88,0x121d1532a31dc465de44a6ea560a9f05ec99,0x1d17beaa,0x1d2990bb,0x1b3b62cc,0x194d34dd,0x195f06ee,0x1770d8ff,0x1582ab10,0x13947d21,0xfa64f33]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2CZ:LensData:=⟨6654464,4874000,6237,303501,29264185,21080020⟩
theorem n2C0(tab:Layers (unitR 11168834))(hs:n2CZ.Supply tab)
  (hb:n2CZ.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1160476,48,[0x2e1d0a4c,0x2e285f7d,0x2c33b4ae,0x2c3f09df,0x244a06a622272d50848d53f4c96ab18a1ab80a8ae582d6458ed715fb47b0835db204170e6947376c18af18e24f66e791e045e460cdee25802c4a5f10,0x24ea0f25fa22ab51a4a153a4c562b38a3cb72a7edd8656858d16fddb4d30eb59b1cbf71c69f7316b882f2ee40f56e6f0e05de6e0a9ec23c49c0e451c17c99138989218a89332723134124f2e83a65e866696682c536d60,0x93e8449928a2a548129151d33d7ad02922e22a6336205a56405c96ed3ec4ad7ac8ce5c79a91ce5b09ebce391bda39f3f81a7a18307ba8312f03f15706b0e45627249a2c22cc8c8ccd0c95c7a0d996a1c9a69351342552f4432c2c5c7bb0,0x4ca4454fb47b4ea9c99eaf8a02b575d54d8056098b2d2ee340303356e265f7046866eec8dcef06e14edfa9da2019e21ec353f7441c05bf8ef86f905888832dd1e73052170e7ca5ca80e61e2d384fbd3fd0445af3a75b00a858e2a658a00,0x2099c9a309f39d4964164e54694aa26932ac49d8ad65945d78d5a17b0c2cd3322f4b369a61c6e366a6ae36d3cec6dd4e5e6dc7df89da5dc0e3d0430bf43d8968208da8677f22b1372b11c10665246a7565761d094cc5294edc5a91a17acea578b61d52b6975a91ee2ec4af1ed424aa78c7d4,0x4a742d4f748136a40956ade9fc856794917b55d93b0b2d13322f9ab69361a6e166b5ee16d30eaedcec5e1dc3df4dd75abff3c6424becb787a8038c384e731e10ff271192ee5ae3d66ca4f9ecf0cb85134dbbfa5c9e6a9fa2b7f5a14c162554906d2ab56e2ec621aa8c05a8,0x156d3996ad4e8daea2afb122d9a16525d86a162b4ad94cace32d50a5d09b39e45c816bdd3a3c043cbaf8327bf87e80e6315d06d1f5108d64962ce5c2401bcce4954f34bb39a139a1a5a9eb7351342f59f4c0eec0ea36d26b55ea89f437d,0x2eb2b5b132df996495da69a62d3ad7ac9ae1ad4085cc1b05e01c4d2bcf39a3f73c3298117a28607f35710902d1a30ccb63da2225123618cb1c7dcd84a4b39d5968a219b66b48f3b552544ed6ae6932c0aa5dba8b28151,0x6465db69662f2ad5ec94dfed3a65c61acdda1c18ebc0b8e3e8bb7a17ef78583f7d74b0aefe714f08a9e30217243e2b54c974624bec8aad9969329e49825f3fd3374973d4be9ae80eae29458a8c5bf25,0x1b699d5cadb24aba1b6f3ca399197a77477f879b3b020f570c2ffc7e1e605232a19d1c7143ec994682594b8e699a9384f36729f405340a68726e29aa8215a6d8fcfa,0x392b65bbb38f117897297da77d2afcef1b072fc266119fb225e0fcdc5542547dc4f1f9088ae959901432cf21b36f2be8e72a5b286e6f52a6ec3ace,0xf4ae96fecf3c3e00dea6155ff09c2ec0445742d978bb86190d8b4332351812d7226765e247a72a5c4fa4ff78a2,0x412beac3b4140f8798298ca87c231990fb23d1a05649a3465de490ba512b677,0x234e21249635c7a325f44b,0x2139321f,0x214c6ff4,0x1f5fadc8,0x1d72eb9c,0x1b862971,0x19996745,0x17aca519,0x11bfe2ee]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2DT:LensData:=⟨6944999,4903000,6339,900002,25716581,22743719⟩
theorem n2DU(tab:Layers (unitR 11168834))(hs:n2DT.Supply tab)
  (hb:n2DT.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4436047,230,[0x81a6ea870747252a90493450f67aa32572b5a6b535e154a604570aecfabccd3ac1365c4da09cc5a8adbd738c3e539b5d8497b38637cfbf1c909d1fb0d1865fe3a665a4070d0d4c1d184cde3ab5a1eac9a34c6244ad058,0x36a2d239b3097a8166dc8707431529903d33d0fa5aa02552b3a6acf5da5455fe56ca6cf0bbcd32c075dc459f5cc1a7acbd538b3e339adb8427ae85c7cbbb1b508f1e50c3765de37e6363defd074bdd11cc961aa6a13ab9a28c367b55569f57d86f66d06faad531a4553332,0x16c92118c1442f3752dd3af31f7682a6f289676b0d2bd0653851463aa4259abb273cd5e154d60b57c9ecfcbcad4ac234dc55a09ce5aaaabd5b8cbe639f578417b085f7d1b31af08d1e50c9665c236e62a3dedd02cbad0ecc7dda99a0aaafa22bb65b53d6855697ef1accaf66d1efa45f960c,0x16b91f990148ad3772db3bc327728226f88a4784fd2ad05939d1622aa22582bda76495e15496135809acf0bccd4cc333dc359f1ce1aae8bd3b893e739ed383b7ac85f7d3ab19f0811df0c95e58634e5fe3d2bcfc4b350a4c259a899fdaa3a19b763551d6655516eec2c7ef1acdeea469f8e7,0x2ec25033329e527145de7a4678d50a0e391bcf65ea62a16285a3b435614c95a65128ebfaaccc80b592da61805b6991a7b9934e3b936fd17cb73680a778a70c8f9f14301f563f21a24da29aacc9c804e649e57a29997a629d2b358145d5ed4cf66d56b12e2ebf2da27a7740,0x31c28a3602d73e76863c7f66d6b511cedd23d00dba6d225a9124b3d5724de5b852882c08aecc92b7f15a55821b699424b9334d3b4b704b7bc72b7fd76f9b096f811170073e36a1424662468cb746fcd5c8fd39fc972a389b1ab51340358947b56c6ea3ad56b26ba28af599,0x3512ca394316327bc6a484873e95198f852b90b57a7a23529e25ab55824f85c954376c14b0cca2ba0fda5d83db7595e1b8f34e3b2371c77aa7237ee7699306cf5f0f2fe92e2f20ee3fa1fa6ca34604c3c81cf9cb94ba0a98c9f4ab3a152742146b7a966c6ea629a29b73f3,0x109ce711b4fa10a5821527ba3b2b53e4b35854ff62b8ca84c1cb1add95172da6d855db6e32c391b513f7696e07af72986fe0edd06af6b161f1fd63020ee3c81c40ca34634998e9079d094b974273254a93ab36a76862b7a96a7a0abf24c,0x1134f3524105cca65227a88a4d2354d4cd59551956ba2aa2c32b38c5951755a7187dab6932cb8d351397556d679c7207afb0eb303cf4506169f722820921c6bc2fc8e453459588db99d9228f3b52bb43b3452696a77aa7688e5a0bc70a5,0x11ccff92d511c9a7523aa9825f9d5624ed5aa5384abb6accc46b62ad95177da718a97b66b2c38ab51b57466d178d71b6ef7ce9500cf28ee0ddf0e1fa031ec57c1dc7ac41bf9278b396d8fb8733d2593c72e50e85a68e96a7a62a0cceeff,0x25ca22a7ca460f52f4ba57450432b42a64bd0af8858696959897c13b4730f36b334ad70769274f6dd62efee16f90eaad5fcde120edf39bc363fbc59c20bb8df8709268b97b2af1c733d258fe73e57285668e09edd6d58,0x5464dc58952426b64a90bf0b246d8816d599d8010b44311b68b37276f768c73f6d756ecadf6f5ce8cbdf51daa071ed18c1ebec442c11358ab8418f388b6f2331612c31f2e661e47a73e59de9eedebb1,0xb0ea3ab8eac83d7b56218c9744bb2aaf834db1d1d6bd6587056a346e4cd82edce189de55ca9f75dd55bff3ccc233f1af8678028af84c631a10d723316cd64fa35261a479b9cfe6a0b,0x17e96818f57a08b2b2fe34e322976b465a6fa6a336e24d6eeb2e0285dd5c55ef5d812bea3bcc0e3e2298327d887b8225712306f1b5102be3d62564f638189d0ee864,0x318aec33930f0d6876336cb67b26dc8d16e52da65dcf1b9de0dcc4ebcaba03eebc5217f379983c7e34b09aff112b0849e2ae1463d226d59b1f66bd,0xda4d12e2ad9e45c91b55da5c74abb93943dc3b8197c07768077bf3b01cf890ad01c8618a04e2aa17119b2fe517,0x1bd5ac5cd9bd86b9e37bbbfb9f1178373f7c97872af98f0f024f9e66069f42182060d99406370,0x75972079b7651af2cebafb2f443df4de6a061f8099950e1c9,0x17616023,0x1571de7c,0x13825cd5,0xf92db2f]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2EB:LensData:=⟨6944999,4903000,6339,1545654,26361970,19684657⟩
theorem n2EC(tab:Layers (unitR 11168834))(hs:n2EB.Supply tab)
  (hb:n2EB.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4669523,243,[0x5b251a5c552fa6ca6b6ccc8b955dbcd95dc119a6cbc7b7c3cf3845b82f79483d7a3b71950691b1085765ae33e5de376ed05cb850bcbe5faa7a10ab1a1bbe244ad058,0x77663c7d66a70d170efd220fc24a7e230292246cd5a15005c652aa2c80b4acc4b974db79911bf599eabc1371bcf3815781f7868397a3b317b0491a907d6656a30a5c2366dcfe4afd084badba99a01aaba15bb66d53d68f56176f62ceefa2d32fa4553332,0x77a6427ee6c0fd188f0925cff22a81233a99a4ec95a15075cd53896c88b4ccd8ba735b85925c199ca7bbf3733cfb85d181f78383d7a4a71750491ad085565562fe5ba36aacfacad505cb9d7a8f9faaa3a10af65352967755166f1ecbaf62d02ca45f960c,0x76c6347f66caf5170eed26d0020a7da30a9aa504559f5005d353a8ec78b48cd8bb325b65905c119ca5bbcb6f3d0b854d81477e8387a69f1670331a707b465322e25a63628cf24a8cffcb753a819e9a98a04a763150d65d53d56ed2c76f1ecceaa469f8e7,0x30526e3532c16273e6127da6b6e50f8e8d228fcdea6ba21290a48415744db5bd5278ac16af0ca4b871da89841b9d9624b9eb53bc0376cb7d27428147869b0dafaf157033364021c64fa2c67cca482ce84a1d1a2c999a669d5a357d4615ef4d74ed56b0ee32bf29a47b8f6c,0xfbcd4d0f0e916a441f9a6aa21b552248d56d4dc72b80a4cc14ae8f5961715a85841fb7ab2eb9e353c378c6fa7d27428b046f230cefaf1e2f609e4021b24ca9c614c9c82c99ec957a2b999975013e357d46336c66a16d52b0e6a28d25f2,0x1028de1158f250a4f206a75a2f2952e4a357a4f25eb84a64c1cb02d595971da81851bb7532db99b53bb7776ee7bf7397b014ef90a0f8afe27203a38615a0c944504b6473c39b992c9fb9718b49337b5154031eb6693ac62a3e3a29ebc78,0x25aa17280a3f1f53f4b858c5094eb92a86c2ab24ad94d739a7d8717b6eb2bb93b52b37666e17b072e6efdeed5070f6ce61ddfce2fe0f9dc7fc3e4a3462bd9879049cd94c7f41d3174a73a506a5684eb629620a2b052fe,0xb0a9feba4a9e7d8416259717652b4ab0a370b31a971f69976a6e75af50e46fe6ee0c60c9eb61edfe59c5ac1b47fc413793e8ba9869047338d28541d318ee93a72ea5284dea0c1e984,0x1845655979794eb4630ab6c332a170b6907576df4af16e20faeebca6029e3e159f756c44c07c6a42e2f90888e9528da6330f21b3a12b0ce81662e936759aa0d3800a,0x3272e934cb10956c86527146a136e90d9af28e367df09d32039e6d1c213e3c46c0aa78bc8469078945727718130d21ab66ea50281263179ee5168f,0x6bb64970669826e60d7eef6e1a5de7dcd1fade08dc0a3d24303f91f8848198d0867471f31132891ac965ba3f66e652d49ef6ad15,0x1df5c71f21da89bf3bc0c19be79784c7eb89883a3716d0a120713e7e4862ee5b642509f08439b,0x80a7a98557f7230df01d1750b85634e1ce482304c9d19da21,0x221e0c634a1f879d2b70a7,0x1b3d072d,0x194e9db2,0x19603438,0x1771cabe,0x15836144,0x1394f7ca,0xfa68e50]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Eo:LensData:=⟨6944999,4903000,6339,2250191,25345429,18201106⟩
theorem n2Ep(tab:Layers (unitR 11168834))(hs:n2Eo.Supply tab)
  (hb:n2Eo.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4903000,256,[0x6f05ae75661f4d078df5130ec2ba61211276a29595674c758e4f3b6c20ad6c68b2775acd851b518e6ebab35c3ba36cdf7f975b814779bf136ffb1690337e4f62825522e70cefca14fa4ace1a819e4a949f9c364550b66b5358ef26c9ef6eceb1a4553332,0x6fc5ba77263d3d08ce0d168efe8a63a13a7ca2fd356a4cb5984feaac24adec78b3d5dad185db69906bbaab5cbbc370597f675a81677db312cff71670376e4da26e5462e2dceb49dcf6caadba759daa8b9f3bb6294f564f52176edec66f26cb2ea45f960c,0x6f65b478064d3507ce01180f1a7a61a1227fa32cf5664c859d504a2c1cad6c7eb4545abd84db719169ba835a3bc370d37ef75481477eab11cfe915f035564b224e52a2d2ace5498cf2ca7d7a679cfa7f9eaaf6074d96315095ee92c1eedec7aca469f8e7,0x2c722c31627e866cc5987666391d014dad140ee64a51a04a7622b4b5404a75874f29abc2a88c4eb1b3d9f5799b018b27b8c3413ad363517b371d7f275fa3098f6f114fef4e39614648623e9cbf4754dbc9353a16983a4e9bdab55b4375c74a756d26acadfaba6ba47b4bb7,0xedcc6d00cdadba2b1dda50a053d4f545b53f4a882b269f4bb6a8b0d8d96619f17862b69b1db8bb414776f6d77b271d93016ee9096f6f2629a03e3961465ca04554bf4754d9da945a159839b4e73bd55b4373ec469e2d26aca7a28c9e87,0x23a1eea5fa162f5084785534c56ab3aa1abccab2e58d96899f97b1db6531db883423d75d6cf7a27167efeaec5070f510621dfea3260fa1c8cc464acc67c59af91d9ee95f8f47f3694f93e71eb52912c42a0a4a29df157,0x246a0026b2272151c4905674de52b4ea42be0adab58dd6ad9fd7dd8b6031db843433574f6c579670e6efbcea9046f38e6199f8a2ae0a5dc7a435c9bc583d97c8f99be93d7f41130149338706a56836b4e93a0a2af4428,0xacc9beb60a587d7d95a99016dd2b40afdb653232970b6857536d05af36e20fc4eb2be091e7e1adfa19c57414c79c38b593c8b29808f96f38b28341130ce694a726a52839da0c096f8,0x17f15e9911718cb3e300362b261f70268074a6cb46f02e0cf92ea09e019e1a139f415c43405c6642a2d90a88a9508d25f31321f39d2acc683663a9467519a0d1e9c8,0x6f367c73a6c732ed0deef60e8275f8ddb20a9ed90c2ebf3c52c18a58d28629198ab4f29b1af32723ea671e5468326655a0e33c98,0x1e91ccdfb1df4bc0d3d4430bf99b88f81e8d78683f2091272971ba865fe42671654919ef48f69,0x85c7f58a383f2b18d0c121d154664de32e5fa450d9f05e239,0x23be2224d634489d173509,0x1d2887da,0x1b39daaa,0x194b2d7a,0x195c804a,0x176dd31b,0x157f25eb,0x139078bb,0xfa1cb8c]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2D5:LensData:=⟨6944999,4903000,6339,549282,29170780,20631636⟩
theorem n2D6(tab:Layers (unitR 11168834))(hs:n2D5.Supply tab)
  (hb:n2D5.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1634333,75,[0x2e25682b,0x2c31e03a,0x8dc7e2920830dd3cd1c5449259eab9a7bac828c435f85776135968ecf2bf8d22c312c002c3e5849,0xf90da10b0ed94a349f4a56218b14ee46e52c4b16eadc9e4b50a64f57c95c98a16b60b3b2fb354316c56f567a7246ad8eef0df2f48e5325fdddf6081ea66c3dbfdc50412cf90388091e8a59e02c4ad058,0x3f53754243aa528f27f4948854bd3f11f54912a9aabd280acfa95395fd57f61e5a47acfec02d3cc4905c05a0dc75a8e1bc1382bcdb91457fe7878157a18f0ff0071290372640221244e2665cc04824c8c8c4d9fb984a0b9979f4f74015154213c2c553332,0x3f237442c3b34a8ea7ee956864ad3dd1e94a52c58abca7e2d3a97b55fa57e6255ad72d00bfed4cc54edc01a15c8dab1fbc0382bd0394c17ff78481c7a5870fb007131043163ee20a44e2763cbcc804c748c479f797ea0a994934e93f750b41f2ebc69e2c02a2a5db857adbd582cd2c5f960c,0x2081c422a9e9a74974154d745b56a48938abe9bac56a54a57815959b1a2d73332f3376b96396e666c72e84d7aed6dd8edf15d1dfa9dc1ec263e4c373f83f8ce8518ec873832a91a52df1e50e7525627b65d22d2ccecd374f945ad8a5eaeba748f6b95bb6d95e11ef82d86fbadca4aa69f8e7,0xd6cb7cec8cecd9f09afa1c1dda54663e54bc43f569d68d4a80986bd5a93bd6f95199af72b73202e2356715f26c264672de8ceae86d90eddc5be1ef9d25ebf9bbac1f3e23f8747f78be844831eb0f127b1890e5c23ea6da50a1cf84bad1acde45a6f9f5ab2a3a8b5dd4e96615711edb2bcaeb6cd64aa7d18bf,0x1fb9bd2279eb1b4713fb4c9456429e28eca929a09d5b13d970953d5af32b831e2e4af6655eb6b964262dbccd2e64d7ed5d5db8dea5cddbbeabae4133d7b984d7da89c82b771950a5231144f650a33e63a475ecdcca3501cc9bfa349bda7ea09835574735e550706c9aabedb2be21aa903898,0x42d3b54844112694e860a009186d4892ad5e941d0acea93afaac0a561d5a16745fb52d2ec42ddacf4b5c45a71d99bcd7bc5b8b3efbb63180478f8577e5670fb01319d0bad63d620a51a351bcb747d4deca6399e5972a349c3774bb3d5555472f6b6698ac96abdea8a35871,0x95a882a0a93a4548d2c55ed434bacc293af8ac11d60e59d6665f742cfcc26daccd895bcda09d29b714bb437c3df3a82b7d876d82d7c45b098fb9143066c630214245229d9c97c62cc148d339a29349f49876b42d34f4cf3f4dea2286ab669b1ca8b6784a,0x14a52f56054607aca296af62c4155fe5986585f336cd2c06d84cbc7db699b9cc9b210ba236f3ce39c257af7498067a24f032f670e1018ae22607a37e1d96c79c46ca4c72af95c8f79b294e6338d2c343536ec68d672ea228819a8c99823,0x5bf5586175b41ec4ab86cfcc3e55a3d8a5ba1a10cb7d34a3a9b779d7656ff7be75a42fa0ed5050f888e0d5f562360b92c5041d47bc49a790a8a49618fd572e921f3952ceae77a5e68d27416a6dcb7fc,0x19d5869b399d48b6db3d39a36a9573b6df79473a32f36e80feaf3675ff1e82155fecfc30c0045d42da18c18669198c04724318d2f323e9661a49a77a5fd3a6efd7d4,0x6f669a7506f622ea2df6f54eac4dec5d5a02dec4bc093db435c089b86d8168c68713b19b0e324d1987e4b634a6164b10a502f7ad,0x1dddc99f41e047be6bbe4133eb938227d187c82c2b0f104f1a31046634e1f24b235cda5161786,0x7d378782c7e21b046faf0f9064461e209e34a2089a329375f,0x213c5738,0x214f7711,0x1f6296e9,0x1d75b6c2,0x1b88d69b,0x199bf674,0x17af164d,0x11c23626]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2E9:LensData:=⟨7100000,4944000,6883,1475614,27111062,23300629⟩
theorem n2Fe(tab:Layers (unitR 11168834))(hs:n2E9.Supply tab)
  (hb:n2E9.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4708571,245,[0x1168f091ccf76ea7e22fa8a23c5f5995015af519c2c74b3cc9eb698db6d8fdbb99532bbbb703c4b79e581877c82978ecf16703918705d9e5522e258e3233cfa4ac5014b469a909f9a9da07d366152967b545a6f46cd6f76d0b4a44b7080,0x1258d61480fbcb2f3250333296a672a5ee7a2673650dce691bcf5eda6c21da8623a5d57d4dc5ad511bec3ab04c94b6585af1885b9993f1bb0360bc3375e37fe76482278bcb13900717b04f964e628656630b2cedc9f4fccaf67a799e0a959fecf62d4fd6615359eee2c6ef46cd73a45667ca,0x1228d314b8ffcb2ed24933929ca671e5e47ac67f5d0c0e511ccf72ca68a1aa87a3c5b5754d65af514bac28af4c92b697dac9865b8d93efbaa35bbc1374e17f175981b787c311afed1690418e4a224a5362e71ce4496cf54a963a629cda839efcb5f94cf63751196e6ec06ee2c832a4615f15,0x1190c69498facb2d6237331299a66f25b679a66d65080df91b8f4eda60212a84a3a5b55f4c55a350fbac06acac84b5375a81821b6d91eeb9e352bb9b705f7dd74180f778bf0eefc514d0297e4461f24f22af0cd7c8b4ebca0e1a479b4a6c9dcc35bf4996034e386deab8ee6ec1b1a46c5660,0x10c0bc93d8efc32b521d3172829e6a457476463b54fc8d5d140ee2ca461fba7422b5b5264915804eebab86a56c36b0b7596d721ac5886eb793303a335b5f78d6f77df74bbf044f250e4fc97e2de09e4161e2fca845e4cec85e19e4955a2e9a2c34ef3d358146986c3a9f2d56b170a47e5e9f,0x2511b72b421e7a5e84ac6ac5771ce44be4fc8d767a169cb2461fc534cd43252a492aeace9a4b86a615d8015b1969726cb4cb02b78b305973669e78d6f7b6f9ae77044f256e18df4a2de09eec7fc344a845e5d9949039e3955bb4513334ed3d376b0a8b6c3a9f2fa29066df,0x26f1e02d1246666104e66d45b304e68c30ff0dc64a189cfa48a014d4c7436527498a2ab0998b6ca5b4d7b55759296f2ab3e2f936bb27d571068176a6ddaef46e2aff6edf5e0c1ea221e006cc6141ac8c446d994f8c79a391db73c12a94653516e9c2796b068e2da2a26f1f,0x28e2042ef26a566365246fc5eee4ea0c81028e120a1a9d6a4b208c74c143a52249d9aa9a98cb5aa513d74d5498c56ca8b2f2ec35db1bd16e86637446c1a6ee2ddaf9ae9555feddde155f4aac41c0046e42d5790c8889638e2af3292233d52d35e86e6669c27beca2b4775f,0x59047a6525489cd3cb2cec4cc599ee9aa21f9dcbd46a3e14cb445869e28dcaa49a31d5f53d57755625b042c13342f1cd68e60d6ed66e9ee32d26eecde53de8dc7a001df28c143d4441c02d38b182d90b889a727516d3272235670e4fe86e666aa0c67f9e,0xda4ba8f28d3d69f59b6a269e9374683f04ca4547a9d48d8a989a10d5b13bd73554a2af6ab8326ae9c966e5f26ce65396dd2ce6e90da92dda9bb9f21d3a6bf53b7c23be74f8697ef8c684d9f1d30dd289197465a23ba70a52a8a0d887de,0x1cc18f9fc9c22941a39c47c4016292e83c9f2906e546526d5ed401facb28f2fbac0c161759a6785fd8ad26c38de8cfd1dc51a61dd1be64bc7b8cbf7bbd4b81079586e7f49711702b1d10e93642a24259e3ba79eea901e,0x1d619ca061cea141e3b04804155692a8449ee90ecd41d2695a53f9babf2862f02b83d5f05836525e77eccebead90cb105b619b1ce5b3a2ba7b6ebd7b9fc77c075481f7b58f06cf8b12b04b262ae0ee42a26e59efc985e,0x4273c44894294a9288569ea920ad3ed2615753f18ab3a7fae4ab1b75ce56c6305d072c76ba6d38c6cf5a85901c0da89fb86b533b7b84c17747127d577486fc0ef3080fb71612df962ae11a39f0ea09e,0x8a27de9648a47d2e11554692e53a8fa5e2c0a90ad5815245e358862bd0b0ac94bd2d593d7b5ac5941cb5b32a38c35bbb71d6bb77e71e7ef06e42fcaf0905fa9e2212dfaa09d20a8dd,0x12b11554352e0fa842582b528a2556450c5c657056b80ad2c46b9abd85d7159e98a59b39b0e36b340356cf6787326dc72e58da8f1ce70ede21cc5fa5e4de9d32b11d,0x26623d29626e9951d4d057e5333eae6a42baab0a957295e18b176d4b10ae7b41b192d6776256da68962d9ccf8e62dc0d5c95b4de1dcd9b9b44b95d,0xa649d6b24a9a6d6094d978d664fae9ac3b1aaf52561f5d868163c52ce0c48da6d10b5b099d5c91b6579956c19d,0x155d4596d95dcaacbaadafc2df1b5d859c6395ff3ec32bbacf4c808d97d875b05a0539968c9dc,0xb84b18c44bda5d7f571d9798a4d977ad21c,0x158cda5c,0x139ee29c,0xfb0eadc]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Fr:LensData:=⟨7100000,4944000,6883,2616584,26192035,18767658⟩
theorem n2Fs(tab:Layers (unitR 11168834))(hs:n2Fr.Supply tab)
  (hb:n2Fr.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4944000,258,[0x2801dd2c4226ce65850a6d8593a4f5ccc5048dc75a411ee25ca0beb52748755a4bed6ba0a58c00abfad9e9755a958174b8eb3fba3355697c57227eb74bd30daf95120fe1a64561ca4da2574cdbc8d4eb49d69a5f9bca7b9dbd360d4c9643501a6eb6c2ef1ac9b4a45667ca,0x2761d32c722ac66464f66dc5999cf38ca1050dcf3a3c9e9a5ca0ce951d47e5594beceb8ca44bfaabd9d9b972da8580b2b88339ba0353657b77157e3745cb0bcf7910cfd19640e18a4a622f2cd24844e349765a489a9a699cbcb5db49b6174dd96e46bcaeb6c432a4615f15,0x2661c22c5227c66284d86d859594f00c65044dc72a331e2a58a0be750f46b5554b6ceb70a2abf2ab7959696f5a5d7fb1b80b3039cb4e637a77067db73ec308ef590eefc1863b213245e1f30cc8478cdc48ee1a2e995a539bdc35a14675e54b186dcab56e4abdf0a46c5660,0xd107f1040b3572451a72aa20eba5da49469e55f7ce4cbc8fccd570a199cc2489fce34d7438532496c6af49b8ba6a719585d5fd9b97631b5c30e386b39e17596bd7ab712c2fe8ebd088f6386251fe6386126fc99c4ccbf473df9cc938a16983bf4d53a35634377ec1e9bed36adafa47e8ec9,0x2621c82c622f9e5fe4ce6c459954e70c10ff4da2ca1c1d0a4ba01db4d243d53049dbaad89aeb90a6d758155c598173aeb4f305b7b332db7366a378d6fcb6f9ce79044f256e195f4e2e20a2dc7e4354a645edb9929019e0952b744f32f4e93cd6eaf28b2c1e9e6da490c733,0x54040c6084db14cf4a90e84c2a69ed9a121e1d3d14773e04d7442aaa248f8ae29bb5d6a145d8155deab212d6b4f305d56dc6477366a4aaeecdc2f9ce7956039dee195f4eac53c09c7dc355593e8ac991901ab3ad28944f32f569b676eaf28b2aa2a2ff9d,0x57a45c64252aecd40b08ed0ca219f19aaa231dd494763e84d744c9aa0e8f6ace9bb3d6654317e15b67b14acf343afecf6ba62e71668d9ee94d7ef4ae393df65d3e0cdeaa7c343ef46041c4f8f786d94e8c6a330b1f93b72a74686262a9b27828a2b53807,0xbf09b0d7cb4d99c79801f99b33d41d3944803f986960844a2290d155092d568d45e3aea2a3b1a2d4c76665d96c463a92de2cd6e9ed9525e09bd9f79d524c093c3c36bf24b8a28178fc8739726514f3152052e7064de8626425a0c77071,0x1cc18a1fd9bcb342139d4834027295284aa16914f54c52b964d445fadca9b30d2ccc16405be6a061f82d8ec8ae4ed4d0dd39b35eb1cb21beaba9c193d94585b7da8b78388b1c30c127917b1e59e39a70650a3a0d9a8db,0x42a3b048d4165a95085ca14926cd4952b161d441aad1a953022c6b96205a868160a76d3ac4adfad0eedc69a89de5c0debcb38fbfabbfbf81279b8707fa7f11d02f1d70ed0642a24e59a3c60a0ebe145,0x8b47cc978896953611794e930d4aa826ead92a02d5ce55562f5b862c8cba6d4ec6ccdb0d92dc91ab5ab9db643cdb95377b87408177a17305ef7b11d03aee2b20d2426251d9efe19af,0x29d268ace29aa35ad53e60e5a24ec34b62cf8c2aada3587dbb9a096b7d3493adb7a3176c6ff7cd76166fb2ee3072fa6d6131f7a2ae0fda9f105219,0xb9aac8c5eb90858ed749a718d52b51b20382351277106a777170a56efae2afbceeeb5fa9e0a12df9179d228a83,0x18116b199983cdb33b04b643361d6c466c7256ce42e4cd92f10e5695e25cadfa9e3939d34c2ed,0xd94ce2e56da865c9db3de21cc4e9b46fb57,0x1b5933c1,0x196b6c2b,0x177da495,0x158fdcff,0x13a21569,0xfb44dd3]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2ET:LensData:=⟨7100000,4944000,6883,1031527,29282106,21178258⟩
theorem n2EU(tab:Layers (unitR 11168834))(hs:n2ET.Supply tab)
  (hb:n2ET.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4473142,232,[0x1de98f1f89ab414603c24913f68ea068caa6092d3568142172d4d67b21ad2b352e8536e464770966faaf02dd2f46e1d5e089e1a109ea2cc62413c70c23d99658c89818e6b74032d543730d76a8a81aaee882eda3553dad5605d244b7080,0x3032643452ab7674e6107c86950d128eb1208fa63a76227a90243cb58e4f15bd5259ec68b24cc0b8745b518e5bf19969bba36cbccb815581477983579eab1670311a50775e5462de5ba35eccf84ab5054b9d9a8e9f5aa6a0fb36595276875596ef3ecc6f92d22da45667ca,0x2f72583452ad7a7345f87c86970d108e7d218fa63a72a23a91a46495864ea5c05299ac4cb16cb8b8b35b198adbdd9867bb2b65bc937e5180876a832797a714d01b19706f4e50e2ae596346acefca44ffcb555a7b9e4a98a04ab62d50166353b5eedec6ef3ecdaba4615f15,0x2de23933b29d8a7045c67b26831d094e1d1dcf7e4a64215a89a3e4b56f4cd5b451996c1eae8ca0b7535abd851ba99566ba935a3c4b77cf7f075882278e9f118feb17504f464a224654a2fe8ce4496cf74abd1a629cda859f3a75f94cf6375154ee6ac06edac829a46c5660,0x2af21631a2848e69856876a6412cfb8d45154eee6a449f9a77a2dcd52448e5884f59ab86a52c4ab1b3d971721af18aa7b7ab30ba9360cf7926fa7ed758a3052f2f104fe5463020ba45a21e8cad4624d7c8e539f095fa429b4a75093eb5ab48f4ec76a26db2b6aaa47fd565,0x5c048c69656afcdf4b90f9cd4a2a0f9c12441f7474bc42452348e92aae980b7aa53257dd57197170e5b492fe37a3314b72b69778c6fa9af94e61052f2536189f3e2fe0ba6c7d433caac62cf9968ff9ef95a9f45b3375093e93eb228c6c76a268a293546b,0x5d44aa6ac588e4e08bb8fb8d75fa0a9c3a401fa414ad41a51648686a88964b58a39157555258f16ca3b35aed368b21477016707656d792f20e0cfe6ed726095e56219fe64c5cc1548cc464b9478be9a591e973b529946f357369b277eb1e8f26a2a6d371,0xe1cbf8fccdb5ba0a9c62409fd3b4a241a50d4877aa5e94eb32a27056d94d188167e0b21addb55b12c36ce6487366b18aeb4da6f80e7715f95d7e129f163c37bf5469c27c78f987495c8d8933071fd3c92c3268326229b27aa4a2ba5277,0x1d919420f9cc314403b74ac4256e99088aa68966e55593357054e9eaf1aadb26ae3bf66a5e86d36537edeccdeebedb305e09bedfa9d961c043c3c37bf7c389480d8f98758b23d1333071ff166a648e8326223a0cdd17d,0x1d899920f1d1294353b64a14255e970874a48950cd4ed2f56994a9badc2a0311ad6b963a5bd6a562976d78c7ee4cd56f5cf9b05e9dcb1fbe03a1c143d6bf8417c58a982e8318508d25315d0e50a31e6a24ba1a0e15083,0x3dd35d4493cd468b47c298e8a0ad37917d5293397aada712e3aa8335de56064a5ce6acb6bc6d8eca0e5b79981d21b35dbad371be2ba73b7dc75f8467ca7b0b0fc3183098fe36a17a50a31df9ef4cf88,0x89e7b69788948d30914d4bd3094a9d2632d3a9aad5ad53f6195ad62c4ab64d22c3ecda5d8a9c0da5dab87b4e3bd384b77817147ec78072ff0f0d0c6fe4ee1c1ffa3661a5d9f084e8e,0x12ad1094612c50a89a582c028fa75815185ee58756bdcb0ccb6be8b59597cdb099858b61b2db97b643372a6c87967356af2ee5f006f38de011e721be025b9f1bcd94,0x5284cb59653942b20a5abfcb38957e16559958114b302feb66b362d6c86657356d35ee60d9af38e76c5e5dcd6011e8999d2f4c9a,0xabea0cb98aea7d6d958d8917491b09addb40315256706186dd68752d9aceae74dc6adca9b49e5dd0169d42cba0,0x2db2b1b11ae91d60d5bb67b62942ccac24da4d0295af19a9ca9b6139b564aa6,0xbf8b5ecd4c3c6d939805af19c0f9969c9ab,0x197d48b1,0x1790c7b7,0x15a446bd,0x13b7c5c3,0xfcb44c9]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2EO:LensData:=⟨7100000,4944000,6883,2991765,26268496,16439592⟩
theorem n2EP(tab:Layers (unitR 11168834))(hs:n2EO.Supply tab)
  (hb:n2EO.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4944000,258,[0x25b1b32a01fee26184c069854bc4edcc44fccd478a309de24c9fc7150b46753f49ee2b72a20bd4a89bd9896f9a3d7bf6b85b33b9a34a6b7b37107da739d70b6f710fefbda64221824a62134cd8486ce749769a579b5a749d3d35ff4b96334f19eeaec12f12c7b3a45667ca,0x24f1a82a2200da6024aa69a54fb4eb0c18fccd4b6a2b9d924c1fc6d50045c53d49edab5ca0abcca85ad9596cda297af4b7eb2db97347e77a57037d1733cb096f550e8fad963da1424721e71cce47dcdfc90e3a419a1a619c4c75cf48f6094cd86e46bb2eaec270a4615f15,0x24319a2a3201d65e2492694551ace74bd8fc0d3f5a241d1a4a9faeb4f244d53949ad6b3e9eebc2a7da591d691a1179b2b77326393344e37946f37c872bc3074f330d4f9b7e37e0fe42e1befcc24724d5c885da28989a4c9b0bb59745b5d94a376dd2b42e46bc6da46c5660,0xc40720f90a7e523018d2981f7ca5b046c67a53b94df8b74f84d0b2a119c1a421f3674c7428525489cead4998b8ca559d81d5bd98172f2b54b0637fb32e374a6ae79e704c2fd6e9f078f477e22dfc236a106ec95c484bbc6fdd9ca930a1497cbb4d139f5614336ec1e9b6d32ad6da47ef0cd,0x23419629c1ffaa5a447467054564dd0b5cf60cfada081bca391ef5d4b0415511478bea9496cb52a2d7d7a55419156baeb412f736eb25db7206887786e2b2f72e4d01eefd5e159efa2aa052bc7742dc9fc57d598a8f39d9944ab44131f4db3bd56aee896c1a9ceaa4918b3a,0x4de3aa5ae47f24c4c9d0de4b7679d818c20a9bfd344d3b64b041baa9dc8a4a9e96d5d6253cd7a5556ab152c7b43af7536c462f72068da2ebcd92f72e4d45ff9d92159efa7c4bc01c76c2dcf93589c9898f29f39d27544131f3e9ae74eaee8966a2a425a7,0x5203f65ee4c8f4c90a54e28bf629de194a109c84944f3c14b34279a9cc8a8a929733d5e13ad76553e6b07abeb37aefcb6a06146fe67492e6cd4af26e0925f1dcf2089e664c2ebe645b414498ed8629458bc8f3051e53b12951e85a61e9ae7763a2b6c014,0xcd0aa8e6cc4dd9e199ca141d0c144b3c84b042e8a9b28a0a7896d0d59937972550a1af9ab5b2aae74367b5f86db65a82e0ed00eccdc305e51c35fc9db20c0dbccc3bbfbc18a682090287d8326515931920f066f64de85a6460a2c95a81,0x3fb3714603d86e9087fe9d08ccdd4492255d93b9cacd28baff2be396235a068560372d62c50e24d16e5ce5ad9e65c61cbe0b9f4103cf3984e7c68ac825771ab0a7265162ee58a36a6f64ddda0dbf4ef,0x9008029ca8d0ad3fd21558d3b16abea822f0ab4ad6015826645e75ecfec0cdc2cd4c5c09a11d91b9d8bc0383bf0bb5338037858637e7671030111c10d2ce40e21a5863959a0ee8f5c,0x5ad53361159946c58b64d1ec2e95aa98c5c35a553b94b57bc5389a97a772e8087915704af5910d01cae28e0aa40e23169f0129c9,0x19c9825b559b4eb7333bba4b6d9f75a6eb7bc74f42f9cebf05ef848e105f4e28e0d529f13c436,0xed6e02f9aeca65f7ddc2105f4cd9d265ea3,0x1d38f910,0x1b4b937e,0x1b5e2deb,0x1970c858,0x178362c5,0x1595fd32,0x13a8979f,0xfbb320d]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2AJ:LensData:=⟨6335271,4820000,5483,935321,26393327,19849235⟩
theorem n2AK(tab:Layers (unitR 11168834))(hs:n2AJ.Supply tab)
  (hb:n2AJ.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨2120800,131,[0x262aa850,0x2634f440,0x4a540c4bc4287ea8a952ab69851d7895257d55825b412f334a2fd4f00243f4030,0x82a6fc882760bd2d506537511dcaa825caba271bf5ef55461157a8ad12be6d50c2d25ca1a39d11aba6be1b96bee3a54f8617c78797e1a6024498c20,0x86c742896776ad34d0e539d145aab626babea763b60857061858282d4ac1ad64c3b15cf1aa5d1dade3bec3a03f13a6cb86f7dc8777e79b2150e72230f93e68243e69e45a8824514122,0x2269da2331e9a74e84514fe46c5eafc9d8b24a08d58656098a9661db5930eb60b183f74c6b77596c786fc8ea0fe0ebd1e1f5fa6219fd64c88440c8c4464b9a89149ae91d9b47f35948b3693c2458f624,0x22d9e2a3c1f4214f545f50f47f56b1c9f2b4aa2ac58996498ed6adbb61b1536a3203b75a6c77696da7efe0ebcff8edd06215fd224200a2c8d444c91c4ac79af91e9b6929934873674933772c2460ab27,0x8a877c8f27d46539d1594312091abf274ad228a2b6105816365ab62d4ec28d96c78d5ce1aadd6db49cbe4b9e3f5bb13d85e7cc8807f2831dd0c521f10d0e60a3ca68a4522d08cc3d184d447aa5a15ac3a36936675536a35932ef1acdef8ed5a6a46fc42d,0x12d107535d1248aa325aab5a709b5de54860357446ceabc2d34c16a5c1d9e1cb1a897bcf385be1399b38347a28587c96f18b0711d10bcee56e3265f23b9ecf84afd084c13fa7f9f3a9fa168762750766754b16e9ac5ef1ace23a27edd34,0x2ba271acba87116005756275a136d1cc06d68c5c85c71a45d09aed3bd4b8fbe73a42b8367ad85a7d55f18f0731d70c2ce54e32e5de3c9bcefcabd014beb9a6b9e3a8ca08775ed4df62f524f6e1abeae96c71fa28df63a,0x61f59e6445c922d4ec42d9ac9865cc1aa9d59b54fbdc399bef3aea383c7bc8617e54f18907f1d30d0ae52e31e5c23bd7ce74a84f8cbb31a559d2a799f86b5b94b35ff4fcded8eb82e12c11ca29d0f41,0x1c0d9f5ca1a9c9bc5b82bd8b981981378e83a7b83f12f02f17b0808e47e26a51630d3cd3c914e6ca5aba2f9aba539d35b56d4655b74b4c6cfaaead86b859a0ac2847,0x3cdb8fbe03a49181979d83f7c72f12f03917b08c6e46e26e502310fcccc8f4dfca3a3a1799ca3d9c54f52b437575486a6c5ea62cf6b016a0bb414e,0x8247ad8497d71f13104f17b0a04e44626e4da310bcc548acd849e9b9fe98ea249b73f4ef40553d4568ebc69f2c5aa8d2a0ca5a54,0x23a61e643a2887cb1c76cc448b139d79669fc98f2f4a13b54ed4066eb2694ebbe9f0f9ed9735b,0x4aac754bc4888b9c39579e99812346538d4b13e056a868dab1e97cb9ee88c61,0x142135f46d3ae369ea852a7e8f079ef7a568,0x1d06be6e,0x1d15d775,0x1b24f07b,0x1b340982,0x19432288,0x19523b8f,0x17615495,0x15706d9c,0x137f86a2,0x118e9fa9,0xf9db8b0]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Aq:LensData:=⟨6335271,4820000,5483,1382454,26168452,18636834⟩
theorem n2Ar(tab:Layers (unitR 11168834))(hs:n2Aq.Supply tab)
  (hb:n2Aq.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3442857,175,[0x3342963522ba5e7aa6707e26b0ed1d8f6523cfda1a8ba3d29724acb5b851b5cd5339ecbab78ce0ba54dbf9989c3d9d6abcfb813d838ad98447a484e7b5b60243f0a64,0x3442a73762e04e7c868e8266f8cd210fa12bd061ea922442a5a5a435c35285e75508ecd0b90d10bd92dc1d9b1c91a367bd3385be0b95518457aa85d7c6a71c90931f70c75661e3a265a402b824498c20,0xd94b28df8ba51a019b420d1c22f4a64074ba4206ea86954aac980f578151d7c556e1b3eaf2b45afb4771a68272669192f6ce3cf80e5736159eea181f1a7c7942dc7d432d198e8f69958ffa745332545f3334c24514122,0x8326f6866736a52d10753310e58aaaa5cab5269375f05596025707ad1ebe8d3ec1105ca5a4dcd9a921be1396be739e478607c68697d3931f10c92010df2e6563f267241a6d16cccd19cd0cfacaa31acea38a22458f624,0x84c71488a75e8d3150a938512d5ab22652be273b15fd5686125826ed34c02d58c30edcd9a79d19ac9fbe6b9dbed3a5c18687d18727df872050d92170f11e67241a6924464d18cd0d1b4d4c9acaa35acea3c962460ab27,0x83e70e8927745d2dd08138914d0aa7a5cabda75a95e75526125825ecfebd6d50c32cdc59a0dcf9abdbbd6b8d3e9ba23b8427b08687da7f1b108d1f90dd065b637264240a1d00cb8d11ccb45a96a05ab6a298f65353369557926ef2cb6f76d3e5a4727894,0x290a44aa5a5d955ba5235e35543aca4b76cf8bd895ba9955c4da0d4bc0b76bd5b8daf8187848417b16716103b1ad08ed651a2ce5ae375ccee4a55004b8bba719e0a94a067b60d4eb64f534fee6ec2aeeecba0a2844602,0x5e255560c58622ce2bc8d34c285dc119cdcb5a88ebc9383bddb9aa38207958487c24f15d0471ab0a0ae5022c659e3717ce6ca24f94b6b1a599d0a7f9f96b5cb4bb61350adeddaba6e66c41ca2961370,0xd2cc28d7ac842dc79a5dd21b1c9bd1b90be5ba79782c7a58557d33b16105f1b10b8864e22ce5863812cddc9dcf24b429a449bfa6b9ea5758f4915db4e2b6d3ab2add2bd18a2a7e0de,0x3c0b7fbd4b970b80578482c7b11f11300f16506a5644a2324ea2e4cccb48acdf4a11da1a999a429c54353b43b58b49296c9aa86d36b313a0b9ae4c,0x11230291730842e42e2524ca3007cc2c874d649d13a03987a2b9b42f4fb40d54b4666ebeea02c92ab0fa0cb7bba,0x4bcc864cfc9b899ed97ba149a71b4bb3e150943846b4697ebe6a30aa0dd4928,0x2a9e8eab3a99859eef1696,0x1f00e404,0x1d12b172,0x1d247ee0,0x1b364c4e,0x194819bc,0x1959e72a,0x176bb498,0x157d8206,0x138f4f74,0xfa11ce2]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ab:LensData:=⟨6335271,4820000,5483,270601,28884658,20530204⟩
theorem n2Ac(tab:Layers (unitR 11168834))(hs:n2Ab.Supply tab)
  (hb:n2Ab.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨964000,48,[0x2e1a7a20,0x2e263ea0,0x2c320320,0x2c3dc7a0,0xb62a64baeabacd8bd6d5945771b8002c498c20,0x154d35d58d3ad3ae7aac2eeab4ad64e5d365b5e266d9cca6db2cc0ddd21b49d45b79dbe3ba63e7babbd002c514122,0x5674ed57a50546bc8ad6beab00a59857a19c17ed6b6f33337533b3175a6e27656f06afacebcfbeed4e6145f6a165f91d802c58f624,0x2d0291adb29f216255a46385bc4ad52c52d74c7cadca1ab5cddb017bd5b963dc39e3382e7b08387bd6b15706716707adc02a60ab27,0x13f92014c52ec9abe27fad8a9d1b5fb57e62f5b942cf4bfcd5ac6c95be59f5ca9ad14bbb37e3d3b98ad7f477a8237ae630e2ff113f052ce3b61d246e299bcb5478ccb490b99e696ea1199c774c53d551742ef6b7699ac1aa49fdb05715bfd85c12a73d4bf,0x1865689939770ab4730e361b2b1b70869173c6ca3ef04e16f68e868dfd9e160a1ef13c37bfcc50c17ab8e88739188a75b2b71d731723ec674e57e80a6459d25cebd3cd0435abda4faeaa7f6f66b5836c35e0e6eb2ce6f5ed9ddaa86fe58,0x6df6677146a226ea6dc2f12e3865f21d59ff5e40ec213e5c3bc02218b68458eb87d4b2611752c71e29e68e4ce75e5a95d0bcd3d24ceeada90a1bac1a4f5f60752966758ec6deec1eeaace59a89a27f1,0xebade0f26e543df35d82009e689c1ebe8439404978ac8408e1879372391612a31d07e62e4826fe55d0cfd4c7d17ce325a6a9ffa9da354f5b34dd617546a6d22b76de6c455a8ad5189,0x41bbea436c070f8a183a8d88742720f14927d1be5e5ca42e69e510ccebcbad06cd71da429dba77a133f54f48d5b94fa86c46aaed1ab8d2a8c07b22,0x11bd0f722916c3650e3865ea46c8cd4ca3cefcc013a0e9aca459e62f4e942755549666b669e2c42ac4ea6d3a4bb,0x4c2c96cddcb38b9e5988a1c9c21f4833d34ef44446a86916b5e9f89a6e6ce53,0x29a6846a7e92c5a4f9f7ec,0x250d2185,0x23204b1d,0x213374b6,0x21469e4f,0x1f59c7e7,0x1d6cf180,0x1b801b19,0x199344b1,0x17a66e4a,0x13b997e3]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bh:LensData:=⟨6434884,4840000,5752,650017,26606923,20935914⟩
theorem n2BC(tab:Layers (unitR 11168834))(hs:n2Bh.Supply tab)
  (hb:n2Bh.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1843809,86,[0x26279058,0x2432fe50,0x4b14194ca43782a9a968ac89a11d7b554180d5aa6b44af8b4eb045100243e6c48,0xe08ba8ee8ca93a119c322b9e0b34be4274ee45d76ab2986b0a9e9057d157587562e3b4a2fc35cb114b72e6987506be9ef90e66fd0eab4618df361fdfb69c81c3448ac425502449da40,0xea8c50f18cd52a221d722e9e62f4e24484f94636eaf69ccb1e9fef584d5fd8996561b55b0bb5e315c77436af7526c196fb4e8efceeaf361d9f7e209fb67c86c3dc8bc43d19a49119ad91ca7477351485365542451f6ec,0x3b93253da34c3e8ac77a8e87c2ad3b51694211e99ac4a78ad0a873961f58d6355a77ed72c46d9ac750dd39af9d7db4a2bf1ba9bf93b2c987c7e78897f79721f10123711d3669e4526ca4827d1d4d65224dbd1ad4a3fadaa49a6245a1398,0x8c679890e7ec9d3f91a14792357ac9a81ad82923562c5976465b676d8ac60db8c98fdd5db25dadb860bf73adc003b8c58847f38948058f22b113245133266aa4666d64a25d1f4d7524cddcdacea43ad7a4e9e24623044,0x3c132e3ec3622a8a87849027ec853a115d4552254abda75ad4a8eb160f57f63a5af6ad42c24d9ac82edccda95d79b4dfbe2b9bbf73b1c18557c887e7f48b1cd0b521b1091e5da3aa67244e4d02cbd515cd14ba95a0aab9a309b64753368f57f3eecaca2f56d327a471296c,0x12a1059355128daa0a55ab726ea35d554460257656cd0bb0d2ac12c5bed9b1c9da71abc737fbdcb973982079184b7bf7b16d0491c10a0fe51e2ea5c239a1cec4a5d004bb45a689dca8fa068f5f14d963d52b26e32bf2ecac925a2802294,0x135111d4011e89ab126b2c7a849b5ec56561959746cf4bded50c42a5c259f5cd9abd7bcbb863e239eb381f79a84c7ca6f15b0491b10a4e64ea2c6596379ece0c9f4f5cb53fa4d9c5a769f1835b34a56034f90ed92b76e32c1e2a28f1bbd,0x2bfa7ead5a97936085816355b336d18c16d74c7a85c45a41cfdb053bcab8a3e13a2ab81e79984b7c95f14504519f0a4ce49629a54a355bcd74954eccac39a319b2a5b9df7756746b5bb4c2f6ceaae2d8eb8dfa29e14e5,0x5d354d5ff57e1ecaebaad08c105db81969c39a30ebb2b723c9b8b237e976981779a4f0e6fdb14103cae3de1de49229d7cbd47dcd449533a0397fa2f9ad6b50d41156546adec3aa2aceaae1da0ad0e0d,0xcdebe6d34c483dbb59c5c6da8cbbb6b783cdb911d7ec77081a7a2430ccfe112b0429639a1aa45226d4cb2c74cc9c8d2d9e4969a119995f4c53cf52142eceb8699ac3aa55aa0bc0736,0x1c01a29cb1aec7bbab81bd139a157ea7788187aa370befdb11b03e7e36618e4222511ca746ecbec87279c39539f19835347138f4cf3f0b6aca8f2b829b17a0cb005e,0x3a5b6abbb3828b7c074e7ec77f23068f850c4fe85e2a60e235e1a4dc8f456ca6c6f1f9939229c29534741132f46f3909ea0e836ac68f549ed9f987,0x7bf7587ea7881705cf850b4fe43e2620c631a188ac8444dc9b4669997290b9a293d3b3c72ef42334e7e94e79ea0a86119ee8f2af,0x22360ae2e616c6c78c47c90460939578f69859262b37b2b73d73186688e70694a7c8e9ef7ebd7,0x46443647ac4e0b92d8cb95b8fc1f31b2613792c24e7ce646886708a9d06e500,0x12d322532d2822e7125b27c667479d15de28,0x1b24d750,0x1b33d079,0x1942c9a1,0x1951c2ca,0x1760bbf2,0x156fb51a,0x137eae43,0x118da76b,0xf9ca094]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2BR:LensData:=⟨6434884,4840000,5752,1299277,26258661,19132420⟩
theorem n2BS(tab:Layers (unitR 11168834))(hs:n2BR.Supply tab)
  (hb:n2BR.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3457142,176,[0x7b26767f06bef51e8f75258ff62a8da3f29aa4e4b5bc5205d453ba2cbcb82ce6bb34dbfd989c4d9e2bbd0381bd9b8c598447a58527b8b60243f4d5b,0x3422a537a2e3567c668c82e700dd210fa12cd071fa922442a825c455c45295ec55592cc8b92d10be335c119a5c95a3a8bd1b843e1395538437a885f7c7ab1c508f1f90c95e60e39a662406c82449da40,0x3642c93822ec4e8066d083e712cd28901d2ed095daa02532aba60415de5445f255c8acf6bc4d1abef25c61a01ca1a4a5bdab8e3e1b96cf8517b985d7c8a31db0ab1f10c74e6263c664e3f6ad12cc7516ccc55ac1a2aac9a33ae2451f6ec,0x2071baa179cdad4ab4134c94356aa90960ac499ced7a15317fd59dfb41af6b4c302c371e68873069d8ef7ae44f9ae6b26159f06191f4a5c77c2dc7dc34cd9888f49929019f44b31b45f33146afa8aab1a8d29dabd61dae565d3245a1398,0x20d1c1a201d7294bb41f4dd44662aac980ae89c6d57d55698415e9db472fcb5330abf72b6927406ab82f86e60faae8d1617df1e1bdf6e3c7ac31c81c3a499908fa99c9089744b32945f34336afe8aab1e8d26daa5625add66cf24623044,0x80a6e487475c7d27d02134d1093a9ca512b6a6daf5d253c6055746acd4baad38c16e5bf59b9cb9a8debcab80be239a3f82c7998597ca831850611dd0bf1654e31a5fa3d23cf44abd094c249a7e9edaa5a17936255056735572ee9ac5af36cfe6a473e99a,0x11a0f5126d03c9a81234a9aa521d59b5045cf53d4ac6ab3ccd0baeadb258e5bed9bd7bb1366bc9b81337fa76682a79a6f124ffd183062ee49225a54a31decddc944f3cac3fa519bfa7c9ed835cf4ad6235050edf6baee96c5e2a285a2f1,0x299251ab226e915c15335f456d32ca2b88d08bf87db81951c4da2d2bb83723d138d297ff7738307a95b11b00517d06ec646e24252e311acd4c8fcec4a8b7a369ada649de735874775e14d4eed42b22deebd9ea2975c47,0x5e355f6145981accebc8d36c3a55bc99a9c95a88dbbbb7abd53961f7fc77a8307b24b10300116906ca642e2164f62e95cc8487ce0ca1afa14994a449c76353143158f494cec82a72d3ab35aa2a9159e,0x1b098fdbcd9dc6ba3b623bcb7e137cc74a7ff781330a4f9f10900c7635e15642622d0cae46d4c7488259e095fa13995534cb3c952d432aebbe9a6c7aa716a0bacef4,0x7d075780278e1f0a0fa71030124e32a14a3fa228cca2c674bcc829d9c19499f397f3f4773894dd3f48eaee8febb29d12a0cc884b,0x1092fb90f70242e2ea1323b220c7c9845ecb1479939a09339d39692f4233474893b46ea1e856ae6928ea0de41a1,0x9719049a393a1b3c52e94293544694a796a1686ca9eeffaf8,0x287e6f29427c459f01b44f,0x1d136da5,0x1d2526fc,0x1b36e052,0x194899a9,0x195a52ff,0x176c0c56,0x157dc5ac,0x138f7f03,0xfa1385a]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bs:LensData:=⟨6434884,4840000,5752,1524364,26148315,18524397⟩
theorem n2Bt(tab:Layers (unitR 11168834))(hs:n2Bs.Supply tab)
  (hb:n2Bs.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4148571,214,[0x11b0f292710020a8623829c250c75ad5105d553d96ca2b62cecbb53dbc1955c4d9ee9bc837abd7b8c558347948517b4af1a90731df0ad665ce3626323cec82449da40,0x1224fa528d01dea93a46a9f254415c552b5da5448ecceb92cf2bbf25c119b1c559fe6bd0b84bd7b8d4f8427a584f7b5a31bf08f1d50a94e5ee38e6163bead0e4c05124c555ab8a20ac0a2aae2451f6ec,0x4963f94b541c6ea66936a9c974f57514dd7b154e0b3a2ec344af8c570f67872168e8ef5ce26f7ce4d2611deca155f0e5c7342647942dcd97f8ea9898f79f43930744b31d46ad2882af68aa9da955cdac560d3245a1398,0x4a04044c342c62a8094aac0992dd7815157ed595db3f2f234b300bf71768372c69c82f68e36f8ce6316141ee2181f2e3c75c2a47cc32c99818f098d8fe9743930d44b3252eada886afa8ae6da855ddabd61cf24623044,0x1248fed2fd0b54a9624b2aca63b15c55305f155f6acbcb92d10beee5bd9989c7da39ebc737d3dab92bf82479284b7bb871770531c10a3165462fe5d639a3cf34aad04cbd49a7b9eaa9da0f976215016615452eea6c52f26cda6a47176c1,0x27722b28d2441f58d4f05b95224ec4cb20ca4b80b5b018a9ba99658bacb623c1378b57f675c81e7887311cff516b048ee49624a52a2e9ece0494cf34a8c1a579c4a7b9eb875d94b761f50116e1ebc6ea2c522a280bd3e,0x5ab5195d754a36c80b5ccd8bbe8db41911bed9cd3bb2b6a3c7b812b7f97688227955f118ff916b050ce46a2425062edacd6c8f4ea4a439a3f9b1a659da775a34875ed4d6f6d8ab56e1abedfa29003bc,0xcacb9cd00bfa5db81965c2da20ebb5b71bcb389237fa76e82579c4f108ffd15d056ae43a2264de2d16ccec894e2c9f31a269a1a4d9cb6755f4555ab4a6d6cf2aced86b6dba29f4a39,0x1bc59cdc6da889bbb37a3d0b91997fc77a8267a83b10300115705a864062164ae2c92cc3482cd849929a0b98ba349b65751f41f571474bec4ea4eceeaf98a2ae90b7,0x7cf74d7fa77b270aafa70ff0025e36a162416218ecadc6f4c24859f9e095fa0a98b474cb3c951d4209ebaa9a6c4aa514a0bdd734,0x23361563de20c9ca4468cb947f179c494c9ee9793747f38f4d33e87eafe90eba29bd0a0cd1db2,0x49b461cb04788f9a793a9d19672743b3554913b05ea52886af6938ca0dc642f,0x13e530b437362369a27daa4688889eebaaad,0x1efaf12a,0x1d0a37a8,0x1d197e25,0x1d28c4a3,0x1b380b20,0x1947519e,0x1956981b,0x1765de99,0x15752516,0x15846b94,0x1193b211,0xfa2f88f]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2AZ:LensData:=⟨6434884,4840000,5752,252884,29191056,20674303⟩
theorem n2A0(tab:Layers (unitR 11168834))(hs:n2AZ.Supply tab)
  (hb:n2AZ.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨968000,48,[0x32189e15,0x322276ea,0x302c4fc0,0x30362895,0x3040016a,0xa9a9baaeaa12bd7095457a15e9ab1b2e332caf6b96aa63a6cb65e7ae3ed5ee78da0fc003049da40,0x13bd1ed4152592ab0a79abaa85ab5d85655ea57b62c92bb8cb4be0d5b01935b3d97dcb98b6239f36a3b7a27357ad7437b02ef4d044f670622207224609e1803051f6ec,0xa4695aa7a9988d67149d6d150d4b0b2d0b15add2d68e61a6a163162e04d26e26d4ed5de9c19e21c61bbf8bbf3ffbc73b8697f68748047b1c10db1d30f2fc02e5a1398,0x29525baa526e1f5a752f5c45504ac3cb56c70b94a5a5188dab18f96b8834cb923593178571479772a66ff4f15012f3ad61cdffa20603dcc73c3c479c43bb95b8ec9658f87a02e623044,0x28424aa9f2679b57e50b5b454542be8b04c52b74959a97e1a758bd4b6d337386b522d74f6de78171362f86ea6fe8f0cce0e1f22199fe9ac55c1dc6d436b991e8af94c8df773192453732a4f67fe6428ae6fdfd3950254e5183fae4a76b0daa2836ad5d16ff6270ef2ad6afbee122ae72c03b,0x5935255c955f2ec08b2cc74ba0759d5821aa99050b7033cb8ab58a57516e478571c52f82eaafe8f16ae0c5f16191fed7c4dc1ac66c34b190b8a093b8d3672f521f353282d67a65fa85e6bdbd294f6d4050eb9ac0a56aeda857765d5896b55e6f6e6eccaf1ed81fae835032,0xbacad0c18b44459057659e184cbb59b22b74b3f9b7246b67596ef3ef1ee4ef8aec08e001e4e0d5f2d3c35c0244fc1da98db86f90f8a55b2971bf2fd22abe6d653e7a26118d12cdd52b4f6b3a8fa29abfa5c6b5fb52765b58adedb2c0ae6eccdcac93e029,0x35eb2a379b47137246c175a6fa2ef14e50f82ec26dfd9e3a0b1f1cfc2e3fd449c19a38c88618fd8994b25d19b2c72069e6664ca73a5a55cffccf519cea2da6aa03a9da395f59f4dd605546c6ceab4edb2c219aca47020,0x7236c575b6ff22f14e4ef82ec255fb1e3a08df20cc26bf84424149b8b48518eb88b3f22d1712991e2865de46a6b25491ceecbdd09cd9a7a3e9e1a73a195353f4855a94f2aec16a8ece6b696acb50018,0x1ef5d7dfd1e647c0fbe0c2b3fd938818238b885d2f1c510b23317c6651239a5ee480ecd2ca44ee4c09fa079aaa3d9e2434d141753d4868eb3a9b2c12a913aac5900f,0x86c8198a38521f1910e12011544e496336572418acc0c94cdccb1999de986a159bf374753c54e343676a5e8feb369dcfaad62006,0x23de27a4b63606ca747dcc2c9a119ab9529e298b2740535d4753d05e97a81aa5a8fcca8e6affd,0x97c92e9b49671b39d30140d3743e89674a97a8309a8f73ff5,0x27b667e8967605a707cfec,0x27185fe3,0x2528efda,0x25397fd2,0x234a0fc9,0x215a9fc0,0x1f6b2fb7,0x1f7bbfaf,0x1d8c4fa6,0x199cdf9d,0x17ad6f94,0x13bdff8c]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Bd:LensData:=⟨6434884,4840000,5752,1266993,26268496,19226555⟩
theorem n2Be(tab:Layers (unitR 11168834))(hs:n2Bd.Supply tab)
  (hb:n2Bd.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3457142,176,[0x33929a35a2c1627b46787f26c0f51ecf7925cffa2a8e23fa9b24e4b5bd5205d453b9ecbcb82ce8bb54dbfd989c4d9e6bbd0b823d9b8c598457a58527b8b60243f4d5b,0x3432a637a2e4567c868e82e700d5214fa12d1075fa92a44aa8a5cc55c55295ed55592ccab92d12be535c119a5c99a3a8bd2384be1395d38437a885f7c8ab1c70911fb0cb5e61239e66640ac82449da40,0x3652c93832ed4e8086d2840712cd2890212f1095daa0a53aaba60c15de5455f355d8acf8bc6d1cbf125c65a01ca1a4e5bdab8ebe1b974f8527ba85e7c9a31dd0ad1f30c74e62a3ca64e3fa9d134c75174cc55ac1a2aac9a33ae2451f6ec,0x20a1bb21a1cdad4b14184ce43a6aa9a96aad09a8ed7a55498015b5fb44af6b4f3034372368d7366a38ef7ae50f9ae772615df0a195f4e5c7842dc7e4354d98e8f59989019f44d32545f33b46afa8aab1a8d29dac561daed65d3245a1398,0x2101c1a231d7a94bc4254de44c62ab8980af49c8d57d5581845601db4a2fd35630b3f72c6987416b182f86e60face8d1617df221bdf6e3c7b432481c3ac99908fa99c9099744d32b46134336b028aeb228d66daa5625add66cf24623044,0x8166e688075c7d2950393651213a9f2542b9270af5d254260657a6acd6bacd3ac18e5c0d9bdcd1a8debcb383be239d3f82d79a8597ca831870611df0c11656231e60e3d63cf4cae509cc4c9a7d9edaa7a18976275056735592ee9ec5ef36cfe6a473e4bb,0x11b8f552810409a83a37a9da551d59c50a5d05434ac6cb3ecd2baeadb3d8e5c059c17bb4369bcc384337fb76b82b79f6f124ffd185062ee4aa25a55e31decddc974f3caebfa529c0a7c9ed835d14ad6235050edf6bb2e96c5e2a2859932,0x2992522b2a6f115c25345f556d32ca2b88d08bfa7db85951c51a312bb7b71bd1b8dab7fe7738317a95f11b00717d06ec646e24652e315acd4c8fcec4a8b7a369ada649de735874775e14d4eed42b22deebd9ea2974daa,0x5e35606145981acd0bcad36c3a55bc99a9c95a8cdbbbb7abd5b96a17fc77b8307b24b10300116906ca642e2164f62e95cc8487ce0ca1afa14994a449c76352f42f58f494d6c82a6ed3eb35ba2a90221,0x1b1d915be19f06ba6364bbfb80957d174f804786330acfa91150187e36e16643e2451cb0c704c9c8aa59e5964a1799a534d53d553743aaebba9bac7ea857a0bab698,0x7d575d8067931f09efaf10501c5632a14e3f6224cca2c674bc4821d9c09489f397f434773894db3f28eaea8fabb69d13a0cc6b10,0x1092fb90f50242e2ea1323ae2087c97c5ecb0c79939a09339d29692f4213474873b26ea1a852ae6928fa0de1f87,0x480449c98c64099719039a29391b3c32e94273524694a792a12868a9eefd3ff,0x28766ea9427c069f018876,0x1d133ced,0x1d24f165,0x1b36a5dc,0x19485a54,0x195a0ecb,0x176bc342,0x157d77ba,0x138f2c31,0xfa0e0a9]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2CN:LensData:=⟨6558501,4860000,6049,824083,26605409,20928409⟩
theorem n2CO(tab:Layers (unitR 11168834))(hs:n2CN.Supply tab)
  (hb:n2CN.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨2314285,112,[0x262d0639,0x2436bc46,0x2029b62129c83b4a74094c442b8aa86956abe9952d7815217e55927b3eaf2b4a2ffd371a68272f699aaf6ee3cf96e6b64024407253,0x36f2d13a530e5a8166e487c756e529d03d35910e0aa1a55ab726dc55e354760b57496cfcbced46c213dc65a0dcedaa68bdcb8f3ecba0d58547bd8717deaf1dd0b12150ed6662e3ce68643ec8244a2860,0x3822eb3a53135683a70c87a756d52f108536510deaaaa602b8a6fc35f455a60c5768ed1abf0d46c252dc95a45ce5aa26be1394bea39f5185a7c686a7d9a71ed0bd20b0df566363ea66e42abd12cc9518cd057ac1a29acca36b22452cbf7,0xe38bccedcc8d3a161c92291df314c54304e845872ac4992b049dafd7e559985961e1b4aafeb57b0dc77306997476b492f8ae68fb4e993617df2a1c9f7e7c7a431c82c3bd198d8f899b90aa344d3234673434eae68aab168e2ada8d5edaed65d7245b6f8e,0x3942fa3c53324a8627308bc796bd3350d53d9191aab22692c527e3b5ff56862158f7ed32c06d6ec4d0dcc9a75d35af62be539b3f1ba9c98627cf8787e8971e90cd20f0fb3662a3e266e4367d104c7d17cd04fab5a24ac3a34a36955736ad5914ef7ed3efa6d6e9a4641325,0x38f2fb3c43373e84a7248b479aa52ed0a13c11898aa825f2c227bb75e555461858b76cf2bd2d56c3cfdc319f5cf5ac61bcfb88be7ba1c58327a485f7d48f18706d1e10cb265523226023da5cf2cacd084c34da759e9a9fa159f60b4f365d54b46e56c2aef2cce8a4731567,0x7b268a8187005d1ccf6d2a50551a84a3b29fa582b59f50d5d454562c68b44cd0bb4ddb358ddc059b9dbb13693ca383bd7f576682679a83110ff31710590e48223653a2fa2cd94924efcaa47a439b6a6f9e5935a948f5ff4eb2eda6b62e52c166a28217aa,0x124d01531d0fcca8f24b2aa268235af5225e555b52c80b66ceabd8bdb41911c119ed9bafb6a3c9b85377ef763822799770f0fe715504ef641a1f24e22c20cca485ce2c9f43a22999a519ca8b55f44d5bb4af1ecf2ad2da2b8a3a29119ec,0x29fa5b2ba2781b5c55415fb57b46c96b90d02c04a5b5993dc31a1d6bae36d3c8b89317e27608167986b0d8fcd141038de3c61c2492299dcbb47b4d44953d9ff97aa309ae7f50740756746d06c2ea1eceeae61a2a01c2f,0x5885055bd53e2ec26b16c92b8a75a6985db3d9411b9034ebab36b297ab7247e175c5b062f5f0ccfcec62ee0d63c21b1aca0c604bac7b379cb9459fe97b734a13a1505408eeb66952c2aa1dea0af1e72,0x5a45265d755f1ec48b4ccb2bc05da9589db6d984eb90b54babb71237a27257d875e4f046f4d0b2fbcae29209e36a17d7c92c544acc6fb19a59299da9606b44b3534b33bedea968a6b6297dca0be20b4,0xc6cb7ccd2bec3dab18e1b859c4bb91357bac3741b79e7267d475f4302af45096fb69623206630a1454c83c4849ec642b97e90c9b49435f3e9305453372c69be7e6a928bd9a0cd22f7,0x37833eb9335b137676f479c72c2efc6ed5032f4676165f9a23e07d0c6842ec8344b259478d497d90d5337b2973e7306ae8e670a9ba7e569edc2539,0x7646fb79873322fa8ecf014f3e5e105f621de044dc59422c74c3e9f91f8b79558ef4332124738f2b69680a6528e273549eeb277c,0xf8eec8ff8f383e0b9f2e18e00c9c4ac19465435178fc8999328d1372c72013352727e72e5a280668109efa29bf,0x1ff5e820c5f5c5c32400c4c41c0f8c58678fb89f2b2591932c52025e64e4c27265a0d9d092c01,0x8a484b8d88821b20114f26b1be4657240e64a4f0a9d182e44,0x249a33a56e41469b273087,0x1b3632c9,0x1945350c,0x1954374e,0x17633991,0x15723bd4,0x13813e16,0x11904059,0xf9f429c]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ci:LensData:=⟨6558501,4860000,6049,1254314,26362530,19687611⟩
theorem n2Cj(tab:Layers (unitR 11168834))(hs:n2Ci.Supply tab)
  (hb:n2Ci.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨3934285,202,[0xc94a08dc0b5979e3194a061bbbb4673ca4a841286a108d6a8895d256b54317915266b26ad8b402f4d16ed65271c685a6f22de2f7ae435e0c5e5a165f0acc6841ac7b42f5b9728d59918fbb743b2ef46532d74244a2860,0xd44ad0dd8b7d69f89aaa091be374903f54af4187ea5e928a9696b157394cd79d5464b362e9341af64d70967071e6889ef4ce1cf72e474610deae151efa9c70424477c2cd597c8e498a8f4af43330344b31f5ead6876b028aacda955cdae562db2452cbf7,0x7f46c084471acd274ff930509dda9d2512ada63bf5d753f5f556186ce6bb8d1cbf51dc399ddc99a4e5bd4b89bdfb964d8487ae85c7c49f1c509b1e70c3465f239e62e3e28d0acc05114c853aaea19abaa28ab68f5676a357f56f96d2efb6d5aba45b6f8e,0x8066d486273cbd29501d33d0ddbaa0a552b3a6abb5dc5465ff56d7ecf8bc2d36c090dc55a01cc5a822bd738d3e339b4784b7b28617cc971c50a11ed0cd2e5e639e62a3ee6d0a4bf511cc84faaaa19ab8a29a368155f69757946f66d12f92d429a4641325,0x3532b93912fe3a7d26ac8507349d214fb530d0bd7a8da44aac265355b551e5f155f76c9eb72d14bf0fdb8d94dc71a420bbe373bd9b914580f7808457b98f14d0271b7095264e22aa5ae3825ce7c9ecffcb84ba5f9d3a8fa059b5eb4c964952b3ee26be6ee2ca68a475be70,0x1110ebd204fccea6fa2328ea45275754e35b35255ac20af2c9cb74cda99851b89951bba03553bdb743b7d574480e7817b0dcfb314b026fe4061c64de2ae1ccc482ce749ec5a2b99da5f9d38f5854615e94c91ed62b1ae26be64a28769bc,0x27e23929ca5a9b58d4ff5cb54146c3cb20cb8ba4a5abd889bb198d6ba0359bbe379b17d074480b7826b0b4fa912b024e63aa17e48e26ddcbcc774d8c94bda0797da3e9b77f52b41959748906c8ea66d5eb461a2991507,0x5aa5265e856932c62b5acdebde7dae18d1bd99d92b9f35dbbe37e297c57428027825b096f93111010c634613e4322399cabc6acc8c89359dc95ba16997734c13c1535436eebaa996c8aa7dea2aac053,0xbf8af0c70b7245a097f9b01900cb823433a0b639d78b7077c974947022f1d09ef9e9e2620563561555c8f44e4ad46dad9a49229e0961634553514cb3ccceabe8baba69adaa0bc6b9e,0x1a4585db359647b86b4a3a536a957897107c77523700cf1b088f9c7e20a0263021291c7fc4349dc632597b9039b8942533ef2ff46737cae9ca7eeabe8e57a0ce16ea,0x7556dc79171c1ef96eaf012f3256121f3e21a040cc624264814461d93c8c8979909433712813eb3008e8d26f29c67f139edfc235,0x20cdf161be0107c5241b47143b959118a894f8e93330722b3832aa6e7d661e8ce71cf9ef16d81,0x8e78849248c31f29f1d73192564e6da54a7d264cb9f0318cc,0x25e246a6d256469d14c418,0x1d266f63,0x1b381aaf,0x1949c5fa,0x195b7146,0x176d1c91,0x157ec7dd,0x13907328,0xfa21e74]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Cw:LensData:=⟨6558501,4860000,6049,1644829,26157850,18577718⟩
theorem n2Cx(tab:Layers (unitR 11168834))(hs:n2Cw.Supply tab)
  (hb:n2Cw.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4628571,241,[0x16e54757294c27b2cadeb34ae7d36f465e70366eaaf2adf2f44e115e0d5e66105e9ecc6ac1cc70423599708d997b8e5b74212eb4353016c244a2860,0x1e51951f71a93d46a3cf48a3f386a1c8dea569211d6b544d71d4c65b282d8b342e64f6ee65470366da2f16de4f3ce114e0b5e3e0f9e8eac65418c6cc21d796b8ce9798deaf4112e142b2fd66aa6836ad6866cda35575a855d5b2452cbf7,0x7a46667f86c4dd1d8f5d26d009ea89a3d29b250c35b55185d453b8acacb74ce4bb325bc996dc2d9de5bc937bbd43884d8327978457ad9f19906d1bb095465aa3425ea38a9d04cb7d0b4bfd3aa2a0daaea1cab68154f69556756f7ad16f9ed42ba45b6f8e,0x7b46788146e2cd1f0f7d2a1041ca8ca40aa02573d5b951d5dd54682cb2b7ccf2bc715be1979c559fe3bcb37ebd838d4983479b84a7b5971990731bf09f2e5a23425e63966d01cb6509cbf4fa9fa08aaba189f67354768b56346f52cfaf7ad2a9a4641325,0x7826508026daad174f152710218a7ca30a9b251b75944fd5d053d76c5cb30cd0bacfdb218c9c019ba0bb03663cc383457f976582e79e8f122ffb18b069264a225a56a32a4cdfc96cf7cb04ba559c3a849f59b5d74b563151336e16bc2ecac7a7a475e6c4,0x25c20fa7b231255544bb5924fe5abe0ab0c58b30c5a2d7d1b198cdab92b47bafb66397c072a7f8765770b2f87120ffcfe3ca17649e25a0cc547b4df496c3a2298ea559c48b57544f5d54b516d56afae16bc23a287ba64,0x5724de5af5203ec08aeac80b6c95a5581db4591d5b9334cbb136c2f7bc72a7f776867098f8110cffad6372146452231bcb8c704d448d3ba00975a369ae7b51d409587476fec8aa4ed52b21fa2998e04,0xc2eb1aca8b9e6da7d86db6d96cfb95b513b4371a57b272f7ee76e5307ef6f0f2fe8ae31610a3fe2017ca8464cc4c82b19d6955a0e98f674c13b5531428debaa992c86a79ca2ab61a3,0x3793373973571777f6f57bb7353b00cf05084f848623602a3221212c8cc48caa467a99a091d9da95a5744d3494bf3c0b6ac68aabaa9998a0bd3543,0x77a6fb7b673b26feeefb064f7a5e1e5fee2d20e8dc7b43ec98c5d9f9788fa9b3938473eb2f945f372969da7e2ac28d94a0cf08e3,0x2181fc22720c09c6bc31c8a4519794a8dc98691a3338529d3fb318768ea71a9d2810fa0e0dc82,0x9128a394d8e21f30b22d3812a84e7f26228e271cb9ef2b022,0x1f0483c2,0x1d165761,0x1d282b01,0x1b39fea1,0x194bd240,0x195da5e0,0x176f7980,0x15814d1f,0x139320bf,0xfa4f45f]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2B1:LensData:=⟨6558501,4860000,6049,373147,29119104,20613353⟩
theorem n2B2(tab:Layers (unitR 11168834))(hs:n2B1.Supply tab)
  (hb:n2B1.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1388571,61,[0x2e226e2c,0x2c2fac3d,0x2c3cea4e,0x14212255093258ac3a86adeaa43760b58c63c5c276d1cc1ed78c84fdc35a4dcddb0a1bc9388bdb39ec7002c4a2860,0x94a84c986892a549d2a55093217ad2295ade2a4336255a863b5c26ed4cc52d74c82edc89aa9cd1afdfbd13933d939cc181d7a782b7b78713b0451550631647628a4a22be3ccbc90cd0c96c902c52cbf7,0x256a18268a2d2552d4b154e4d756b5aa62b96aa8bd8b16c591d7419b55b18361b26b77296af73f6c972f4ee5af74e88f6091eae0d5f01fc50c1445841dc191d8a592b8b68733524534d2611685a67a8826ae382c5b6f8e,0x136515140d2111aae26eac1a84a95e45616085895acd8bd2d18c1ac5bb59c1c29a45abba3793c6b88377f977880f792730f0ffb11b02af63f61f643a249fcbdc80cc5c8a419ff980a0b990835034075194230c2a641325,0x4ab42c4f34793ea5a95cae89f4956bd4c57d15ed4b182d9b3aafdad6b16346f467b62e62d6aee8df6d5ec5cd9fc9de9bc18bdb4383fc398b08358ed8767725f16b2d51e6f66b64ce79e5c1fd15cd8d324f6c1aa8a2fae0a6a8764b5596b95cd16e8acaaf5ed862aa77556d,0xa7498ab06a266d6dd4f58016290b1a2ddb3db03256ab6386f268252e4ed5eedadf0b5e8dcb1fa1dcd7c0cbd3c2f3f73389581e8d78636b2151332991bade61643e716549ccffcc4d1f4e5bba73a03ab1a437b5db4f165356cf6d9abcae86cbdfaa8a97b6,0x2fc2bfb20ae6196705fc6b96493edd0ce8e60d808dd91bb1eb1cdd3bee3b4c113d9298537e08998295b19f0af22913ebe51634e6264658cddca4cff4c7b3a369bfa78a046b5574755d94fadec9aac2d96bc9ca89dd9ff,0x6736046bc6512adcaceee5ed866dd61ba5e85cd8fbe5bae409bd4218387cf88081a4b1550791e310c9e4722ba58e3e15cc6c904ea4b4ad9ff992a449d95f4e140756b494c6b869d2c96ae99a8b11c48,0xdbccf4e4ed8c45d19b85e41cb8bbda3a53febcb1981c7b88658043b1130411a50d8863c62364ea3611cacc7b4d0ca0259c595da0e9a75345b3954eb426aea6a8c6b829e96a8c45e90,0x3bc389be13b0117e077b82a7c82b090fc91250605e2c21323ea260dc8c45a4b14809f98191d9ca968433d330b4633a08e9427b6a668dd2a6d7a0d9,0x1042f910d70283e21209633a1c89c7144449646a979458e698f932333472953d932a6e81a69e9427ccfa6eae322,0x450c24475c4a0d8ff8a59498f2232bb20734d29e4e6ea5868166b4ba4fe256b,0x25be46e6e659c7a51167b4,0x2324a9fc,0x2137ec45,0x214b2e8e,0x1f5e70d7,0x1d71b31f,0x1b84f568,0x199837b1,0x17ab79fa,0x13bebc43]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Df:LensData:=⟨6654464,4874000,6237,625781,26818517,21959448⟩
theorem n2DA(tab:Layers (unitR 11168834))(hs:n2Df.Supply tab)
  (hb:n2Df.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1856761,87,[0x2627d77e,0x24335a04,0xda4b40e3cbf1aa051b6a171cabf4a740e4c84348ea86956ac499b357815217f159e8b40af234db00d571d6857366a0b2f7ae44f9ee776c0243edc8a,0x166919989941213692d03ab319628166da890762ed29d03d38113a1aa1a55abc273495df54761057d9acfebc6d58c2b45c69a11d11ac69bdab8f3ee3a4d78507b98747e1b31d70a921b0f36e6363be6a244ad8244a5f10,0x5d64a662a50884e18bb8eb8c717a109c52231da394c14254e344c82ab698aaf49d1157d55818455fe4b472fcb53b0b4d72769273e6ada2f7ee56fa8e874e171f0e1bdf66ac79c30482c3a5798b8f899b90ab344732146334166aea89eb228dedda9d5fdaed66db24536d60,0x17c12e19494b1d3922fb3c13315a85872c8ae78ed53290c13c9175eab1a67ac3a7c415fa56761c58d8ad2ebfed6ac4325cb5a6dd25aea6be1b993ee3a74f85d7c88747e1a31e50c520f0f34e61e3de66a432ad104c6518ccfd5ab4a25ac3a36af68f5716ad59366f82d32fb6d6eca45c7bb0,0x3972fc3ce33a568607388c67aacd3350d13f11a5cab2a692c82813f60056962759586d2cc0ad74c5b1dcc1a6dd41afe4be1b9a3f0baacb85c7c88767e69b1dd0c120d0f73e6163ce66a42e8d0b4c4d154d053aaca1babda2fa767956169958756f46d02f82d46ba4658a00,0x3112713492b2327586267ce6a69d120ec120cfbd8a74a26291a45395844ed5bd5297ac3cb10cacb8705af5889bcd9722bab360bc5b7cc97ee75a82279197114fe517b04f3648623e54a30a7cdbc934f3cac51a529bca809eda35d14af62b50d4ee06bb2ebac6eaa2747d2a,0x79867080c6f07d18cf4127903d4a7d233a9aa52b15904fe5cb53c6ec4cb28cbeba2edaed8a9bd1999fba83603c437d437e475581a78d8b0f0fd315b0411e42e1f64fa2ca4ccec884e84a24ba2f9a2a619d59b5834695e34cd3ed4ab16e06bde8a2837054,0x7e46d28567505d20cfd52f90d11a88243aa5a632b5a15135dc55262c5ab4acd0bc6d5af98c9be19b9cba4b613c137f3d7d974d811788830c6fbd13702f0e3ca1a24a22822cbe47bcd8c9747a0a980a3e9b69352541d58b4872ec7ea5ad46b2e6a292637e,0x83a7328aa7b04529108137917cda95a53ab3273255b252e5ed56d56c72b6cceabe8c5b018f5bed9edaba33623c0b80b97cd74b806787770a4fa3119018fe36215e4422460caec6e4ca48b439e2962a1899a8b4cd3cd53943d1ebaa9aac7ea864a2a156a8,0x271a3028ea4f1756a4e75a55253ebe2adcc5ab5a9d9f97d5ae58d16b82b413a03603178c7097c77466b024f2109af9ae626205e34a149dc8f44ecabc6c3d9a49239dc95d7f4533514c13c306ace8baba699a1a0b049d2,0x27fa4329c262115805025bb54132bfab08c70b86859fd801aed8fd3b80b41b9e360ab77e7057b97435effef05076f7ece1f20122da101ac7ec4049bc5e399799019b293d773f32fb465370f69ea7faaca8e1fa0bf3cfc,0x59251e5cb55c26c10b2ac88ba66da01831af192d0b7bb42399b612576f6fc7ab73a52fceee9044f62b6179fae26a0a58c6ac31c884503394c8da9879176f3872a33fd31ae68fe7229e680dda0ce3026,0xba4abec14b383d921755a0d84cbb6032637db451d7376c377370246f5ee76fd6ef49e099ece189fc55c4f415c6cc342d9158a29518e0633192353912aece8126468fa735a9edd2350,0x194179da258908b5e329b7bb489772e6bf76a6fe3af36e64faeee086021e7e111f752c3d40645bc25a98e887f9248bd572ab1d9323254be71e56680e65d89eec167a,0x19617e9a418d85b5f32db7c34c117256c17606ff2ef0ee52f86ece6dfbde320adf28fc2bbf9c4a419238ba85c8f689a4b24517d2bd1faa662a49e71a59159efb09a4,0x6ef6917286cd1aeacde4f20e604dee1d69fcde5cbc0d3de42b3fd1b88281e8be85c3f1cb10d2431888e5363a662649d29d09fcce,0xe92de0f04e5a35e81d35f69e248bfebd241c3f09585580189083e331650b31dd12e764422de5323d0f9d18eff8,0x3e63bcc02bda8d8237d085d80c230f704f16d0c85634e1fe43a2f0c9b27e322,0x7f87af8317eb1708aff70ff0703e25e12634621489b36d64c,0x217605225213c49945c976,0x1954bca0,0x1763afca,0x1572a2f4,0x1381961e,0x11908948,0xf9f7c72]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2DP:LensData:=⟨6654464,4874000,6237,1338624,26390619,19835078⟩
theorem n2DQ(tab:Layers (unitR 11168834))(hs:n2DP.Supply tab)
  (hb:n2DP.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4409809,229,[0x11e8f752890263a8e23faa0253cb5b85205d95459ecb2b78cf0bbf4dbe5975c599f6abca37ebd7b8dd783479984d7b4b31a90731d70a56e5d236662a3c2ed07cbcd124c7ddab0a14ac2a29be244a5f10,0x7ba6808086d8f51f4f852810261a8e240a9ea53495bb5215d95429acb4b80ce8bbd3dbe1979c419ea8bcab7e3d5b8ad383379a8467b0ab1a106f1c50995e5b23525f639ecd04cb8d0c4c159aa6a0eab4a1db768555769f5736ef9ed1efc2d52ea4536d60,0x7ca68a8266f0e5210fa92b9065fa91244aa4a5a455c05275e254e8ecc2b88d02bd12dbf9999c69a1a6bccb813d9b8fcf83479e84b7b8a319d0711c70a14e5b634e6023a2ad03cb950c4c2d5aa0a0baafa1daf67354b68f5695ef5ecfaf92d32ca45c7bb0,0x7c4692830708dd218f9d2dd079ea91a452a825e415c45285ed55586cbeb92d08be51dbe9991c6da2a4bccb7fbdbb90cb83279e84d7bc9b19f06d1cf0a53e59a3525f23b27cfecb5d084c0d1a99a02aaaa16a765f53d67d55f4ef26ccef5ed0eaa4658a00,0x79066881c6fcbd194f312a9055ba7e234a9fa583b5985005d95467ec64b38ce6bc10db218ddc199e22bb0b663ceb86477f576682f7a39311aff318d06b2e48224655e3326cdb4924f6caecfa489bba7d9f29f5bd49b62550546dd2b8ae9ac5e9a47738dc,0x1074e25188f4d2a5d210a7fa352d5524be59650666bdcaacc62b38dda117c9b198dddb8fb44bb03663f7b57247f37668309ef73118ff30e38e14e47a24a2cbe473cdb49247a0f980a479bb9354d4275bd49b2ecf6aaadd2b8e6a288e7b9,0x268a23a8b248235644d55a851d52becacec74b5ebda217e9b2d9059b8d3463ae369377ab71e7ec7627306cf5f0eefe4f631a0ee41a1f1fcab465cca485c19e595ba2299a874e93d556145116c0e9e6cf2ad62a29a9695,0x279a3729ba5b9757b4f65bf53f3ec06afec90b8e95a2d81db4193d5b89b47babb6b2f79a7177dd75d63042f3d0c8fc6d62a209a3a61a5bc97c56cb7c77b99b49339f49757b4753734f13f2f6b168fec0a9f9fa2ac4572,0xb8ea84c16b166593d729a4d84cfb69329b8bb4da575a6d679e71d52fc2ebd04af4ab61a5f9a2b20ad7c78436c99c59339778f59b99396b3fd2f947d37edea1280ab12911ca0bdf44f,0x195d775a6d894ab6ab2db8cb519b7526d879772042fa0ead028f3c96135f5224a06d4c65c2948744c2b9488cf98b9155f38b29940f322c6906726a0e8359a0cfa32b,0x71769d75a6e42af1ee34fa8ec46e035e4e145f68fc45408c67c2c2390288e9478d54f30120f38929aa67f661290272959ee15208,0xefce28f82eb445fc5e060d5f24bc323fa45441e1b8d18689168af3f28b1ad313238866e25267f263d29ef300e4,0x41c3ecc3ec10138a183d8e58832b21514b29d1d8665ca4366de550e9f04afc1,0x11930d521b162464b633a5c245099d165e9e,0x1d280d7a,0x1b39bc57,0x194b6b33,0x195d1a10,0x176ec8ed,0x158077c9,0x139226a6,0xfa3d583]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Dq:LensData:=⟨6654464,4874000,6237,1740090,26172005,18656599⟩
theorem n2Dr(tab:Layers (unitR 11168834))(hs:n2Dq.Supply tab)
  (hb:n2Dq.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4641904,242,[0xc96b5ecb8b8555b9d941bdd986bbc3b763cb37e5982778c83579bb71910591a90756e5a23325d2366ed044b6d09cbc5daa8a0dab3a18be244a5f10,0x7646227b467d0d148edd1dcf824a7ba2ba8c23ecd5964fb5b451e9ec72b34caab7545b718f9bd996aabbd370bc8b7dd581d77f831796af17504319b06d665722fe5b2346ccfecb0506cb95ba9aa02aa8a12b767953f69355b76f7ad06faad3aea4536d60,0x7726347d069cf5174ef9224fba1a80a312942474759e5055c252d96c80b46cc2b8f35b85915bfd99a7bbeb733cc3825181d78283579da717b0451a50754e57230a5be35eacfb4b0d03cba55a959fbaa4a0caf6675336815535ef46cdef7ad1aca45c7bb0,0x7746367e26b0ed178efd240fddfa80231a9724b435a25055cc5348ec84b4ecd0ba325b7591dbfd9ba5bbe3713cdb82cb81b7818367a09b17103f1a30773e5562f65ae35a7cf94ad502cb851a8d9f6a9fa0aa76535256715494ef12cbaf46cf69a4658a00,0x74260e7ce6a4cd0f8e9520cfb9ca6d22128f244bd5764df5b852482c22af6ca2b7d0dab1855bad9623ba2b583c1b78497df74a819788930f0fc916103f2e4421f251e2da6cd3c8a4eeca64fa3e9aca729e29f5a948560f4f146dc2b66e86c328a477608b,0xfd8d6d0ece992a499fca6c221ad5304975744df66b9aa68c20af6dd9a5745aad859db82b36ba2358bd79f7097de74b83074f490eefc90e34e0fa43e1f22cb6c6c4d348a45a05971a3d9ac8f53b4155a948726ceaa8adbeb6a5a2893716,0x257a0fa7aa34a15484b358c4fc4ebb6a98c3eb26b59b577dac18958b7fb38ba135bb57967047d77476f050f370cefbae62e20b23de1b5eca6c5e4c5c7e3f9de952a189907f4db3c554f43d06c069c6ce6ab21a29b0da1,0x55b4d559f51e36bd2abcc58b4c859c57b1ad58d13b7fb3aba135dab7867027c97485f028f170aaf9ec626e06236e16d9c93c4fcb3c70b79ae92b9ec96c734733654ed3e4eeb128fac029f1da2ace42c,0x18d96c19e57e0cb5f31cb813409f74c6c278f70946faaea102ef2c9e175f6627e0795c75430c95c52ad9718ee9b2931633f32ed471370cea167f6b0e8f9aa0bebab7,0x7416c178470832f7ee89006f167e109f0e2160250c60423481c46259438c49859095338328f405316ae90e716a128216a0d09142,0xf5ee72fe4f0056089eca199fe4cc4dc1346f4361d90f89f9518e53f30f2273952b08e80263290a7412a0e267cd,0x42e3f644fc19138d08609128a52b2871a930d232666f251e7fe634e9ef43e58,0x121314929b1d4465e243a6ea54c99f0614e3,0x1d17eb6e,0x1d29c1f9,0x1b3b9884,0x194d6f0f,0x195f459a,0x17711c25,0x1582f2b0,0x1394c93b,0xfa69fc7]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2C1:LensData:=⟨6654464,4874000,6237,366590,29226874,20874002⟩
theorem n2C2(tab:Layers (unitR 11168834))(hs:n2C1.Supply tab)
  (hb:n2C1.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1392571,61,[0x2e228790,0x2c2fcf65,0x2c3d173a,0x23d9ffa5f2242d4ff47f53d4c36aafca06b70a84e58096098e16f5fb43303b5bb1ec170468a7336bd8af10e12f66e711e021e320b1ee25802c4a5f10,0x24b20c25ca1fab51949b5394bf62b2ca3ab66a7cdd86166d8cd6e5db4cb0e35931c3f71669e72b6b782f2ce34f54e630e049e6e08debe2c4940bc51414c79128979208a79331b22f33524d2e83664686667e682c536d60,0x93c8429908a0a547d2895193397acfa91ae1aa5b361f5a463f5c86ed3cc48d78c8ae5c75a8dce1b05ebcdb913da39ebf8197a082f7b98312f03d1550690e45226e4962c22cc8c8c4d0495c7a0d995a1b9a69351342552d441242c5c7bb0,0x4c343e4f54754ea90990aec9f6b57455357ed5ed8b2a2eb33d300356dc6596fe6806eebcdc2efae08edf91d8a001e09ec34bf4c41402bf8e986e900888832dd1dd30320b0e7b65ce7f661e1d384f8d3fd01c5aeea74afba848e2a658a00,0x2061c622d9f01d48f4104de4634aa24926ac09caa565545978959d7b0baccb31af43369461b6de6696ae2ad30ebcdc8e5e59c65f75d8ddc0b3cd42dbf13d89681a8d98617f22b1352af1bf066524667565761d09cccd28ced43a91a17acea578b61d52b6975a91ee32c4ef1ad423aa78cd6c,0x4a142c4f148036a3e94aade9f08566148d7995d52b0aace3322f6ab68d61a6da66a5ae14d24eaedc2c5e09c3df35d759bff3c34243e9b78758028be84e731e10f3271186ee59e3d66b24f5dcf0cb5d12cd93da579e6a9aa2b7f5a14b762753f06d2ab56e2ac620aa8c10d8,0x156d3816ad4d0daea2afb11ad91f64c5d769c62a4ad8aca0e28d44a5d09b25e41c695bdd3a34043cbaf8327bf87e80d6315306d1e9108ce49a2ba5c23e9acce4954f2cbab7a139a1a5b9eb7351342f5a14c0eec12a36d2ab55ea89f5445,0x2eaab2b12adc976495d969962d3ad6ec9ae10d4085ca9aeddedc392bcf397bf6bc0a78117a28607f35710902b1a50ccb63c62224fa3617cb247b4d84a2319d6968a219b6674913b552544ed6ae6932c0ea61ba8b297b1,0x6405db69162f2ad52c88df4d3065c61ab5da1c04ebc038e3e8bb7a17ea78583a7d7470b0fdd1510809e3021724422b54c94c62cbc48b2b99692e9e497d5b3ff3374993d4be9b280eae69498a8c5db1e,0x1b559c1c99b0c9b9f36cbc7b96177a77427f879637020f570c2ffe7e1e605632a19d0c7143f499c682594b8e799b9394f3692a1407342a68726e29ae8255a6d91e8a,0x393365bbb38f0f78472a7d577d26fd0f11072fb85e119fb2262100dc52c25c7b44f1d9098aa95a8fc3f2cf21b3712c08e72e5b28726f92a6ec61f7,0xf4ce96fecf3c35ffdeaa141ff48c2ec01c57c2b158bc86190e8b5332371812d92266e5e647e72a5c8ea4ffa563,0x8798298cb87d2319b0fd23f1a24e49e34a5e2494aa512e8d0,0x23562164963606a3262c3c,0x21396fa8,0x214cb315,0x1f5ff681,0x1d7339ee,0x1b867d5a,0x1999c0c7,0x17ad0433,0x13c047a0]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ef:LensData:=⟨6944999,4903000,6339,565426,26986900,22741069⟩
theorem n2Eg(tab:Layers (unitR 11168834))(hs:n2Ef.Supply tab)
  (hb:n2Ef.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1867809,88,[0x2628142e,0x48e3f349f408a2a58922a7a94b5c002433a83c,0xda4b40e48bf9ca031b6a161cc434a840a4ca43192a88958ac89a13d7855257f95aa9b3eaf2b4cb025771a68173469eb6f70e3cf9ce73740243f3c4a,0x59e46a63050e9cdb0b4cec4c79aa049b82249dbbf4a540d4e144e8aa82954af29cd2d7755198415fa7b3f2f1356b0b537196827456b2aaf68e3afbae956613dee21d5f8adc7542a48743d5b9858ee9a6913bb44f31547b3577c244ad058,0x17212598c143253802e83b031f6683870889276ef52e108138513e1aa925e2bc273495ed55760f57e9ad0cbe2d4cc2b3dc81a2dcf5ab29bdc3923e9ba1558517bd8697d8af1d30ab2010df666063ba656412cd0ccc2d164cddbab0a1dac2a31bb69156b6b158f76faed32fd2d7afa4553332,0x17512919414ca33862ee3c032f628427148ae78ee52f10953b91760aab2602c227a455ef55a61958992d18be6d66c3d35c91a45d1dae27bdd3943ed3a6518517bf86e7e0a71cd0ab2030e7565ee3ae65241abd084c0513cccd7aa5a15abaa2cb367355569957f66f4acfaf92d46da45f960c,0x173127198950a33822eb3c83385e83a70e8bc79cdd2f50893e5191eaab260ac6a7f435ef55b6215938ad0cbe6d68c4f25c71a2dd19aea5bd9390bec3a64d84b7b686e7de9f1bf0a11ff0e9465ca39263e4129d024bb50fccad5a96a09aaea24ab64f53767d5695eef6cb2f46d0eba469f8e7,0x2fd26133d2a8427386007ba68cbd0e4e7d1e8f91ba6ba1f28ba40bd5734db5b251d86c1eaf0c9ab7115a95851b8594e4ba03553bd373cb7d97448127809b0e4fbd1530313e42a1de5022be8cd0c87ceb4a2d3a389a6a6c9dbab59f47b6014e356d92b4ee56c1aba278ca1e,0x32328d3622d33276e64c7f06d89d140ee92450018a71a2a29224c3757b4e75bb52b7ac1aafec9ab8505a91849b8994e2b9ab54bb9374477cb73a806778930b6f9f12b0192e3be17e4a226a6cbec79cdac96cfa10982a479bba353d42b5a749946cc2a8ed92b669a2879b55,0x34a2be387304267ae69883072485198f6d29d0815a7a23529aa57315824f85c353c6ec20b0cca0b92eda75851b71959fb94b50bb4371437b672e7f376e8b082f750fcff31e33211a42220e4cabc68cc8c86cb9e195ba1a9979b4d53cd54543f36be69becc2aa27a2966c8c,0x7e66da864764651ecfd92f50ed2a7fa3faa0a622b5885045ca54862c22b1aca6ba2dda51859b55965db8e34cbae36dbd7a47217e47638304cf530cafd30e2b60ae3aa1aa2c99c594b8478479b49389f0975934733734e93eb2eafa8fabe29e65a2a53dc3,0x10cceb91ccfccba5b21b27c23e2153f4ba5824ff52b92a86c16b10bd949735a4d8459b6ab2b38b34d3775d6da79e71c76fcaec504af48f61b5faa2b20ae0c77c39497459439768f49b39338b3f92f54733731ea0a806afa8fa4a0b40efa,0x1140f552390648a66a2928724b9b5504d059251546b9eaa8c22b32a593574da418617b6632938734b3374a6d078c7146ef9ae9f01cf24e612df4a232051ec64428484448bf9458cd98590e833852954033150e91271ea0a81a2a0c2e032,0x271a37291a599555c4e759d52b3aba0ac0c24b488d925751a2d8654b61326b823492d7366c777870b62f5ee76fe2efed60a1ed21a9fddbc4dc16c6ec383b9148a09558e27b3192333992b4fe81264690e74a0a0d1b169,0x51f4aa55d4ee22b24a44ba6acc6d82d6559357690b3fb07b60b2a276f868373b6c856ee2df8f68e82bdf95dda0a1ee99c2f3f5450416b58d28639138a66f2951ad319232ee70e53e80e645e9ee082a0,0x5324c856e50a16b3ca68bbcaf055831689935798db3d30835eb2a216e967f72b6c34aeb0ddcf34e64a5f1dd72025e856c1abe5c3c407b18a483a8e687e672251532a91d8d660645e70a569b9eef53d7,0xb4ca8ebcab123d8256a59257b0ab38b06359b281b6d56757176b93ee7cdb2f02e3c95e89d0df99e1d4c03bd3c253f5ab87080b8b38505f1a90eb22f172c64fa36660247599efe250e,0x17755f98697005b1faefb3fb11936a26426e368632e0cd4ce90dd475da9c29eb1d390be73b74083d9258327d28758175312d06f1b30f6ae3ea26e4f637d79d0cf646,0x31e2f1b3db128d69463f6d568326ddad30e5cdb85dd19bc5e21cd4dbd2ba53f3bc71f7fe7a98417ed470b100713508e962de1723ea28549d1bc77d,0xd76ccedf6d523dc39afdd3dc089bb3b893d43ab177c076b8027af37034f8b0b90127e1ce07a2da18919b2a98b4,0x1bddab9cd9bbc6ba2b7dbc2b9e917937497d478c2afc2f2f046fb4660c1f961ca0a4e9b3969eb,0x7577137967541af40eb6fc0f3a45fb9e8e0bdf98a99483b22,0x1eb5db9fb1ebc699570c5a,0x1765dd91,0x1574aec8,0x13837fff,0x11925136,0xfa1226e]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2ED:LensData:=⟨6944999,4903000,6339,1634830,26310068,19409179⟩
theorem n2EE(tab:Layers (unitR 11168834))(hs:n2ED.Supply tab)
  (hb:n2ED.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4669523,243,[0x287a39292244d15ab5145bf529aac98b60cbcb875dbb5945bf598ecbc43793cc3815b82978d83779db719305d1ad079765a633a5da36efd02cb75084bddfaa5a0aab0a15be244ad058,0x75e61a7c068715140ed11f4f964a7aa2aa8f2414d5954fa5ba524a2c72b34cb6b814db618f9bdd982abbb36ebc937e5781977b833798b316f03d19d071665662ee5ba34edcfb4af504cb9dba989fbaaaa0fbb66b53b68b55f76f5ece6f9ed2efa4553332,0x76c62a7e06ab05158eed230fda2a7da2da96248c959a5005c653196c7ab3ecccb993db69909bfd9ae8bbbb6fbcc3825181877c83679ea716903b19f079565522e65b2352acf74acd02cb957a8e9f3aa1a0aaf64f52567554f66f1acb2f5ecfeca45f960c,0x75e6267e86bcfd154ed1250fea1a7a22d29724cc55984f95cd53492c6ab3acccba52db5d8e9c0d9ae5bb9b6e3cd3844d8137788367a09f15902f19b0794652e2c65a234a8cf1ca7cfecb6d3a809e8a97a02a762f50b65953b56ecec72f1acc6aa469f8e7,0x2fe26234d2b5667306047cc6a8e50dce7120cfb1fa6821da8da454356d4d45b65208ac0aae4c98b791da85825b999464b9bb52bbd375cb7d173b8137809b0ccfad14b031363fe1ae4f22ae7cc94824e74a151a2b997a649d4a357b45f5ed4d54ed52b0ae2ebee9a47b9783,0xf88d2d0c0e757a411f326721bb551b4865674d572b72a40c06adaf59496f9a69825fb77b2b39b350437866f37cb73c8b042f150cafa31e2e209a3e61ae3ca945e4c947fc99e6956a25998975013d75794552ec62a12d4eb0a6a28d3620,0x1008dd913cf1d0a4c20327222ba952c49c5794eb5eb82a62c18afecd941715a6984dbb71b2a3963503b7766e87be7327b012ef709ef88fe25a03636e1560c93c4d4b5c70439b892c9fa9718b49337b51340116b62936c62a3e3a29ed4bc,0x257213a7d23c1f5384b25855024ab84a78c1eb18ad93571da618557b6b328b90b4fb37606db7a97276afd2ec9062f5ede1c5fb62e60e1dc7cc3b4a045fbd9818fe9c79467f41330d49b398fea56836b6294e0a2b07359,0xafe9f0b96a907582560d9557491b4a306b7032e2971e6987696e65af44e44fdaedebe0b1e9e1d9fcd9c5ac1847f43e3593e8ba9869046f38d28541b318e693a72ea5284dda0c211f6,0x182d63d95d77cdb45b07b6bb2f1f70b68f7576de4af14e1efacebaa6029e3e155f715c44c0746a42daf90888e9528da6330f21b3a12b0ce81662e936759aa0d3b092,0x6c864c71369b32e90d98f28e367df09d32039e691c213e3c46c0a258bc8469078945327718330d21aae6ea50281263169ee54f2f,0xe54d7eeece1a55e7dcb9faddf4dc0abd24303f91d8848198d0867431f311128b1ae965ba3fa6e652d39ef6edcb,0x3f3bc0c19be79584c7eb89883a3316f0a320713e764862ee5b6424f9f088c68,0x10df01d1770b84e3521ce482308b9d1a2b05,0x1d2bc9a1,0x1b3d683e,0x194f06da,0x1960a577,0x17724414,0x1583e2b0,0x1395814d,0xfa71fea]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Eq:LensData:=⟨6944999,4903000,6339,2594747,24847191,17477452⟩
theorem n2Er(tab:Layers (unitR 11168834))(hs:n2Eq.Supply tab)
  (hb:n2Eq.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4903000,256,[0x2b120b2e9247ba6ac56c7145dd7d000d6d0c0e3efa52a02a68a1ae154e4a95764d6c2becaa6c36af785a657edaf18871ba0b4f3b0360e37e3746800765c7116fd114b00b8e4b623e5162ab1ce9c98cf54a565a759d8a8a9efcb6394f565f51f96f0ac82f52cd32a4553332,0x6b457472e5f965010d7d0f0e72da54204a6da20db5504ad57f4e0b6beeaaac46b096da657f1b058a2eb9fb4f3b1b635d7e0744801768bb10afcb14700d7649622a5022a2fce4c954f14a2dfa689cea7f9e7bf6194db6415097eec2c46f0ac96fa45f960c,0x6b85787446115d014d85118ea2ba54a05272a26575504ae5884eaaebe4aacc4ab1b5da657e1b198aabb9cb4f3b1366577dd73e803768af0f8fc513d0116647e2064fa28eccde4924ec4a1d9a5e9c1a779ddb35f74c76234f966e6ebfeec2c5ada469f8e7,0x2a92092f825b9669055c72c5fd44fb0d350dce6e8a449f826921ed152b48e5734d8a6b8ea60c1aaf14d9a1731aad84a9b81b36ba2358537a37087e1749ab078f510f2fcf5636e1064561faacb9c6fcd648d57a10978a479b1af54f42b5b94995ed0eab2ddab86ba47b2a5d,0xe64bf8f94d35fa1e9cea441f6434dc44252548e8aafe9c2b8ea571d87561198d7364b5fb113813344975b6c479d70896ff8ec1076f452e25e0063561066c9bc4e4b946d4d9d093ba0a9789f4df3ab54f4213ec329ced0eab28a28c5bd3,0xf04ca9030de56a2e1e2a53209b34f146053a4ac6eb149eaba4a80ed89163d9a9761eb5eb143813383f7506c179370882fd0ea9054f330e1fdfb23020be2c88c424a7c62c59a79159e49558f4793574f13d526b4a906c329fa4a29d8d4a,0x50547954f4c656b2ca14bbcaaabd8956699b57919b5ab1537db39b57446b97887016efa4e9102cf1ce6181f5e28a071dc77432c97c543d97b8f29bb9357f4112ff48d38306a52836b469320a2aebec0,0xaae99eb3ca367d79d5698b96992b3baf5b5f31aa970167b7486c45af22e0cface9cbe081e56195f719c55412c76c35359388ae97a8f36f38d27b40f300e694e72aa4e835da0bff036,0x33a2f935db1e1f6f96787406c146ef4dfcf7ee8c95ffddfa111f194c424024644252b90888894c8cf5f31b21b3a12a4c684664694e7599a0d121ad,0x6ed6767326be2eed0de2f5ae726df8ddb20a1ed0fc2ebf3c51c17a38d886291d8a94b2a71bb32d2469e73655e8466755a0e25323,0x1e9dcd5fb1df4ac0ebd5c30bf9178988218dc8683721b1392a51c67e62244673256109ef3849a,0x11a50d722d1645650e35a61a474b9f04b610,0x1d15e786,0x1d2718fd,0x1b384a73,0x1b497bea,0x195aad60,0x176bded6,0x157d104d,0x138e41c3,0xf9f733a]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2D7:LensData:=⟨6944999,4903000,6339,605329,28984257,20565569⟩
theorem n2D8(tab:Layers (unitR 11168834))(hs:n2D7.Supply tab)
  (hb:n2D7.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨1634333,75,[0x2622e9c2,0x262ce367,0x2436dd0d,0x2029b32149c82d4a34094c442f6ea8294eabe994fd7795157e95922b402f134d2ffc971e68573569f9af7ce44f9ee753c02440d6b2,0x7f46c086a742ad270ff934d0e9aa9ca502b626c3b5db53d60957182ceebbed44c1d15c519f1ceda9e4bda38c3ec3a04b8507b98717de9b1e30ab21f0ef3e64e3da69e45288244ad058,0x7fc6ca858732a52810093290c98a9e2522b1a68395dd5415ff5687acfabc2d38c0b05c61a05ccda862bdbb8e3e7b9cc78517bb8667d5931df0ab2050d92e6223ce66641e6d134c651accf4fabfa2aacca3aa224553332,0x2009b1a1d1d1a74a24054d74405ea7c94eadc9bad577d50d8295d1cb3f2f1b52b07bd71868373a6aa7ef6ce38fa8e810e14deea1b9f6a2c7542bc81439c79868ef99b908934433154693432eade89ab1e8e65da955e5b0566cd245f960c,0x7e86b68747509d258fe53590fd6a9c24dab926e315d853c60d5776aceebbad4ec24e5c419f1cedab1dbd738abea3a0bf84a7b286c7d9831cb09f2070e30e5ee3aa6564221d0a4bfd15ccd45aada19ac1a318f68b5656af58f26f76d2afb2d724a469f8e7,0x7a667883a714951b4f5d2d90915a83a38aa7a5eb15a050b5e65556ac70b48cfabdae5b418f5c4da0ddbb3b6abd438cbd7fd76c83d7ae7f1270051a1087064a226259235a1cde4964fb4b4c5a4f9c0a889fc8f5c74a963351d1edd6b9eeaec7e4a47a4512,0x1044de916cf20ea58a0aa7d2312554b4b559450256bcaaa0c5ab36c59f97a9b118cd9b8b341bae365b77ae71b7f276273096f6711aff0ee38613e486249ecbbc734db493bfa0c97ca4a9bc835434235bb49f0eceaa96dd6b8a2a28a913e,0x25d214282a3b1f54a4be59450b4abbea9cc50b36a59d1791af18bd6b8433c3a7b613179670c7dd7556b052f370dcfc4de2ee0ba3fe1d1cca44604c5c82bb9da94da1b9917b4d53bd557442febee9bece6ac1fa29add69,0x261a1e286a451754e4c75985153abb0aa4c46b3e8d9a1775ac98a53b79336b9db5c2b77c6f77c57425f00af0309af94c625202a36a14d9c8e44c4b1470379a49219e9967734593534df3dce6ae28c6bea9d5da2ab2995,0xb18a00baea9c6585d641989778fb50b0db76334257316a677b6f24ef76e6d00af02ae115f0223a02d7c6a42548e44a3195d8d99a4921673cb2c5457352d69ce7aaae28c5ba0bb75c0,0xb0aa06ba0aa24d82962595975ccb48307b6db2e1d7156947606e146f2ae34fbeecc96069e6a191f994c4fc0fc744352b9238a496c8ee5f34f2513e12e4c68ae6b29ce7d59a0cbc1ec,0x180d61d9397548b3f304364b2a976f96837446d036ee8dfcf7ee967dfd1de60fdf151c373fc45cc22a78e98739338bf532c71dd359272ae78a5a28ae6c96a0dc0e18,0x6b263b6fd68926e5ad6cef0e0865ea1cc5fcddfcec113d64373fca189d8278e8874472311452c51dc9665e47278a5a149eec5a43,0xe16d3eeacdd845e01c3df31d74bbf8bc2c1e3e91b8667f58b28423b1ad0d72451708653236e65e4a119efca66f,0x1d51bb9e7dcec7bdfbac4053d31382a7c38758112f12905d1c10f86e3fe26652e398e9f0cf29a,0x7e377c82e7c91f090fcf1290684e2ce1323fe268b9d1d3ec6,0x100cf550a4ff03619a02e2ca16079d2d8af1,0x1b3dd71d,0x1b4e2349,0x195e6f74,0x196ebba0,0x177f07cb,0x158f53f7,0x139fa022,0x11afec4e,0xfc0387a]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ff:LensData:=⟨7100000,4944000,6883,1816658,26820960,21970989⟩
theorem n2Fg(tab:Layers (unitR 11168834))(hs:n2Ff.Supply tab)
  (hb:n2Ff.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4708571,245,[0x10fce85160ef30a70a2227c22ee35824e55984fdc6c46b0ec70b3b95b118a1b618f72bb2b64bbbb6ee780676a81777ccf14d01716d039a651e2ae55a2ef4cf3ca64fb4ade9a889eca959fad365151966b535a6f3acb6f6aceb5a44b7080,0x2cc22f30e275b26e85a276262775068de114cedafa6020fa7aa2c615614c55924fac2c0aacac66b2f8daa9829b518e31ba43573b836ce57ec74d810774cb11efe116102b964c624e5462d73ce749b4f64ab67a719d3a8d9f1cf6274ed65b5259eed2c5ef3accb4a45667ca,0x1110bf13b0ec4f2c522731327bae6d859476a6316d04cdc5158eeaea5ca0c27ba2e5f5584be5924fdbebf8abac64b317da7d805b458df0b9eb523b5b6b617de742809770c30fefc714f01d8e4822125162b31cddc92ceeca563a5a9c0a7a9e2c75f54bf63150196e66bfaed6c772a4615f15,0x1078b49388e9cf2b321430f276ae6b65707606296d008d81144edaea53a03a78a2b5d5474ad58b4f7babd4a98c54b237da357c1b218befb94b493b0366df7ca72e7fc765bf0d4f9f1310057e4221be4d227b0cd14874e549ce1a3f9a7a649cfc35b94895fd4d386de2b86e62c130a46c5660,0xfa8aa92c0de472921f92f425fa266852e72a5f75cf54ce50cce6ada3a1ed268a1cdd50e4795684d6beb56a26c08add7d9216c1a79826fb6fb26b99b525f77b6e47cd739bf02cf010cafa57e2c206a3f61aefca245a4c8481e19dc949a27995c34eb3c357b45986c329ead4eb0b0a47e69ad,0x2331932961fa7e5a247066653b24dccb54f50ce68a0a1bc23a1ed554af41950d47ab2a9e968b56a27657b95519216c6cb462f9b72326d972469177a6eab6f80e5302af016e171f162be06adc79430ca1c5a5d98d8f79dc949bb44f3254e93c376b028b2c329eaea2907cfb,0x2511bb2b42236a5d24aa69857704e04bb8f8cd4e4a0c9c323d1f4cf4af41d50f47fa6a8a968b46a294d7695298dd6a6ab37aefb6531ed570367475d6d0aef2ce10fdeec55e0a5e6e201fd2bc5dc17488c42d994d8c09a1916b33bf2a546334d669be792b028daca2a29049,0x5fa4e66c05b2e4e40c04fc8d9a0a0e9ca23f1fc474a942150a4849aa6a95cb28a21357194e989166a7b28ae5b57315516db6567376b4a2ecadc0f80e7b4dfd1daa135f1a9c3ebfcc6ac29d590588295d8dbab31d2153c72c55686a64a9be7a6ba2b4a397,0xcf0ac8e78c6199e49a02161d2bd4573ce4b8432869c68b6a8897f1d5c13a174152a4afdaba32daeb4b6876006e56619ae24d18ededd73de71c5dfe5dd67c133d0c413ff518b082c90a887a327316b3252214e70a4fa86a6629a0c6b6e5,0xd40b44ec4cd959e91aa21a9dcb54553d74b743b7a9ae8b4a7297b0557d3717014fe1af02b1b20ae3456615e56c16468edc4ccce82d8f25d8db9df05d1e5bf1bb4420be3cd8637e88c08469b1c70d127d18b3e59e3a270a5127a0d8ca33,0x1ed9b421f1e6af4533e04b64456a9a08b0a64978e55213556a54e5eadfaa63102d84163b5c469c62686d64c80e24d4515ca1adde21c623bd2396c01bc74781a7a98788099312103f1db0fd2e42a25659e3ce5a0eadd81,0x41039d4724014e90682a9ca8f2bd3e921d5713adaab927faea2b1b95e957764b5da76cc0bdcd84ca2fdb49995ccdb1e0ba4b6bbd4b9cc37bf74e81f7af8b06af8912904b162b20ee42a26a39efcf0cf,0x41a3b147b4163e90283c9c69049d3b92195413a96aada79adeaabb15c755f6295c36ac68b98d2cc60e5a6d8e5bf5a71db83b503b43813d77470c7d476e7efbeef3080fb50612df962ae11a19f0f041d,0x129910d42129d0a89a552baa87a757a5175dc57b5abc2afec88bc6c5925799aa99299b58326b89358b77176b577871872efce38fbeefcedfa9e0e12df95e9d21176a,0x2812552b1a869f55e5065c056a4ab74ac4c38b8ca585d6fd9e588d6b39b0db6ab3fb16cf6787316db66e58da8f1ae6ed5e21cc5fa5e4db9d332ab8,0x51c4ca57d52d32ae6a40ba8b087d7295dd8ad76d1b102e7341319276776256d968956d9ccf8e62dc0bdc95b4de1dcd989b453e06,0x15f54c577964cbae72c13182f29d6205d368163642ce2c48da6d1095b0d9d9c95b65499575154,0x5d95976395fa2ec34bbccf6c806d981879b09a04f996964a2,0x177b77f0,0x158d8b3e,0x139f9e8c,0xfb1b1da]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Ft:LensData:=⟨7100000,4944000,6883,2673222,26155599,18565143⟩
theorem n2Fu(tab:Layers (unitR 11168834))(hs:n2Ft.Supply tab)
  (hb:n2Ft.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4944000,258,[0x27a1d32bf21cd264e4fe6cc589acf48cb1034daf6a3b9eba57a096d52247c5554b3d6b96a4cbf4ab5ad9d1741a817ff5b8eb3cba2b52e97c57227eb74ad30d0f95116fdfa643e1b64c22434cdbc8a4eac9ae9a5e9bca7b9dad360b4c7641501a6eb2c2af1ac974a45667ca,0x2761ce2c7224ca63a4f66d05999cf24c89038dbb4a399e7259a09e951c4785584b9d2b8aa42bfaabb9d9a1729a7180b3b88336b9fb50e57b77157e3744cb0baf7910afd1963fa18a48e22b2cd1c81ce349465a489a8a689cbcb5d949b6154db96e46bc6eb6c3f2a4615f15,0xd908390b8ba612601b72bf21dc66124cc6c258994ed4c3901cd9b3a301dd2562066750a4655504b1ceb64a1ebe6aab959556dda457e31b7db2d399b4b637a17017d5738c308ef4f0ecfb58639a13244a1ef0cc5475cd948be1a2d98fa529b7c359f4655e54af86dc6b52e46bdf0a46c5660,0xce07c1018b0d923f1a12a4208ba5ce48a69455584e34bb0fb4d3f0a191c92481f9e34d143752d496caae89acb9aa65958595e59b574f1b5930db83b39637536b87a670cc2fe8eb1088f578624dfe63861270c96c4c4bcc735f9cc932a1597ebf4d33a35634357ec1e9bad32adafa47e932c,0xde8919118c64725c1c22c122aa25f24c26ba58d54e58bf8fe0d8aca191cda489fedb4cc43752a497baacc9a2b84a617d8015ad969722eb4c302b7832fdb73169d7876f6b6f90e6d03af196e17df362ca08adc7b4324a345bdb98c8fb9db94cb74433234dd3c16eaf289ac1e9ceda490cff8,0x1fb1602601c8765323fe5fc4cf14cdca78e6cc1269ea19e21b1d0d14713d94d143caaa188ecad69af5d69d4458155c6bb212d634eb05556dc6477356a3aaeeadc2f9ae7756039dea191f4eac53409c7dc355593e8ab991900ab3ab28744d32d569b276aaee8b2aa2a30cc4,0x56e44e63651cecd28af0eb8c8619ee9a7a201da4946f3e24d14469aa028e8ac29af3d6614197dd59e7b14aceb432fe4f6b962e71568c9ee92d7cf48e373df65d3a0c9eaa7c343ef46041c4f8f786d94d8c59f30b1f73b52a74686262a9b277e8a2b54991,0xbd4998d64b3199c497d1f69b03d41c38e47f3f38695e842a2290b155052d168945e3ae72a3316ad44765f5d36be63392de2cc8e9cd8925e05bd9f79d524c093c3436bf1c98a28178fc8729726314f3152032e7024da86263e5a0c7865d,0x1cb9891fd9bcb542039c48340172950848a14912f54c12b5649441fadc29ab0cacc3f63f5bd69f61f82d8ec88e4cd4b0dd39b31eb1cb21bea3a9c18bd94585b7d98b78378b1c30c12791791659a39a7025063a0d9c329,0x4233aa48640f5a942850a0891ac547d299605429aace2922ff2c3b761a5a167a60472d2ec3edeed00edc4da71dcdbf5ebc838c3f7bbcbd80c79586a7f57f1110231cb0e0fe42a23659a3ae0a0ebfff5,0x8b27be9768888d3451754d13094aa7a6b2d8a9d2d5c75546295b862c8ab98d4cc5ecdaf5929c79ab1ab9d3613cd392377b273f8117a07305ef6f11b02ee62ae0d242624dd9efe3cc2,0x29ca652cda97235a653d6085a14ec32b56cf6c1cada19879ba1a056b7cb45bad3772f7666fe7c776062fb2ed7072f9ace12df7a2ae0fda9f10798e,0x55f4f65c055936b98ac6c5cb8e7d8d1745a598d11b5131cb81b4e2770f6a777170a52efae28fbceeeadfa9e0a129f9169d22b65a,0x180d6ad995838cb33304363b359d6c366b7256ce42e4cd90f0ee568de21cadfa5e3529d34f327,0xd92ce2e54da865c99b39e1dcc4d9b472ff3,0x1b596cbf,0x196ba98b,0x177de658,0x15902324,0x13a25ff0,0xfb49cbd]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2EV:LensData:=⟨7100000,4944000,6883,1086948,29241008,20952282⟩
theorem n2EW(tab:Layers (unitR 11168834))(hs:n2EV.Supply tab)
  (hb:n2EV.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4473142,232,[0x1db98e9f61aac345a3bc48b3f0929fa8bea56921356814097294c28b212d2b34ae7d36df64770366eaaf00dc8f46e115e089e16109e9ecc61c13c70c235995f8c897b8e6b74032c94373016ea8a816aee882eda2d53dad55fdd244b7080,0x2fe25e33f2a6767426047bc68b0d124e99204f924a75a2728fa43cb58d4f05bd5249ec5cb24cb4b8545b3d8cdbdd97e9bb7b69bca37e55813773835799ab1650311a30755e5462de5ba35accf7cab5054b9d9a8e9f4aa6a0fb36595256875576ef3ecc6f92d22da45667ca,0x2f12523402a77e7345ec7c668b0d0f4e7d204fa23a6fa2128f2434b5804e45ba5239ac4cb0acb6b8135b198adbdd9827bb2b653c8b7e5180376a82c797a314101118d0634e50a29659632eacefca3cff4b555a7b9e4a97a03ab62d4ff66353b5eedec6ef3ecdaba4615f15,0x2d823933529c8e6f85bc7a667725094e051d8f664a63a15289a3dcb5694cc5af51896c1cadcc9eb6935ab9851ba59526ba6b59bc1b77cf7ef7528217889f118fe917304d3e4a224654a2fe8ce4496cf74abd1a629cda859f3a75f94cf6375154ee6ac06edac829a46c5660,0x2a921031427e8e68c55c75e63534fa0d2d13ced66a419f6a74a2acd5234885874ef9ab7aa50c3eb1b3d959709ad98967b7a32dba935e4f78c6f97e7757a3052f23102fdb462fe0ba45a21e8caac624d548dd39f095aa429afa75093eb5a948f4ec7aa26db2b6a9a47fd881,0x5b448068a55f04df0b78f9cd322a0c9c0a411f6c74b641e51d48892aae976b7aa47257c957195970e5b48afbb7a32e4b72b69678c6f996f88e61046f2336189f262fe0a26c7cc33caac624f9968fe9ef95a9f45b3375093e93eb228cac76a267a2935aa3,0x5c84a86a0588e4df0ba0fa0d5dfa0a1c0a3f9f7414a741951048586a7c958b4ca2d1575150d8f16b22b35aecb68320c76fb67075f6d68ef20e00fe6ecb26095e56219fe64c59c15489c464b9478b89a5919973b529946d3572e9b277eb1e8f26a2a6dcc4,0x5e64d26c05b2c4e04be0fb4d99ba079c323d9fa3b49c4145074817aa52942b26a1afd6d94b987d6660b212ddb55312c36ce6477356b086eb2da6f7ee7715f95d7e125f162c37bf5469c27c78f987495c8d88f3071fd3c92c3268326229b27aa4a2ba5ee6,0x1d619420c9cbb143a3b14a641f6a99087ea6695ae55553357014e9daeeaad323ae33d66a5e26d364d7edeccdeebcdb305e09bedfa5d920c043c3c37bf7c389380d8f98748723d1313071ff166a648e8326222a0cde107,0x1d899920f1d0a94343b54a14245e96e872a4894ecd4e92f16994a9badba9fb11ad63963a5bc6a462976d78c7ee4cd54f5cf9b05e9dcb1fbdfba1c143d6bf8417c48a982e8318508d25315d0650a31e6a64ba1a0e16329,0x3d635d4433cc468b47b698c894a53611795113357aada6e2e3aa5335d85606445cd6acb6bbad8cc94ddb61981d0db31cbad36ebe23a4bb7d775f8407ca7b0b0fb918308cf636a17650a31df9ef4e54a,0x8927b496c8928d3051354b92f14a9a2632d0a9a2d5ac5396195a75ec48b62d22c3ecda5d8a5c0da5dab87b4e3bd384b77817147ec78072ff0f0d0c6fe4e61bdff63661a1d9f08676c,0x12a91054612c50a89a57ac028f255805175ed58652bdab0acb4be6b59557c9b099817b6132d397b643172a6c879673566f2ee5f006f38d6011e721be021b9f1be98e,0x5284c459553342b20a5abfab36957e165599580d4b302feb66b35ab6c86657346d35ae60d9af38e74c5e5dcd600de8989d2f6baf,0xab2a00b8cade756d957588d7310b09addb40314a56706186dd6864ed9aceae74dc6adca9b49e5dd0169d42edd1,0x2daab13112e89b60d5ba67a6293ecc8c24da4d008daf19a5ca5b6129b566ff2,0xbf8b5ecd2c3a65939805aed9bce9969f214,0x197d7435,0x1790f657,0x15a47878,0x13b7fa9a,0xfcb7cbc]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def n2Fv:LensData:=⟨7100000,4961000,7240,925001,29335236,21466862⟩
theorem n2Fw(tab:Layers (unitR 11168834))(hs:n2Fv.Supply tab)
  (hb:n2Fv.PreSupply tab):False:=
 Rebuild.Quick.reject (g:=⟨4377352,227,[0x244bb2e8,0x1136ffd1a30735e4f22825b635abcee4a05054b959a7c9e1aa6a0fb2245c04a4,0x1a457c1bb59528b9834b3c2b79517d473582278aa30e2fb317304f4e44e1da5562fa9cd9c8c4f84ad55a4e9b8a869f5ab5dd4a764151756e32bceeeec96aa46c5660,0x4f645e5764e2a6b2c9f6c28af94d8c566dab186a9b65b1b3a1b59537646d07da749a6ff8ed30defbf4e26600642a1d69c9844f4cf487d59c7935a329a4ab4b939958b46f56bde986d76b2eaa483adb2,0xa44914b4ca213d6e549d8ed6b27b2aadf36ab20cf6f065a76e6da9ef14deb00cee746091e3e27a0328c5ec14c9ac51d19568c29cb93aa33dd2b74c33a146a167cebda99a9a29b0504,0x9f68dab049ed2d6394018516225b102c9b5230d4d6b26257356aa9ae7cd6ef7ee7535f3dd0e139f166c2fbea46ec2a4d8ef86496b8e29f2fd1e93f12e13e83660ea167fa7a2b25c57,0x2d428fb182d4c963b5ad6c263692d90c80e9ad8f25d55b35f65d4e5bf3bad434befcb8727ec8f486f971fd0ef2fb1f32e63a40e83260e6a0c9b3a9,0x2baa7baffac1455f957a6816058ecf8bfce06d0f1dbf9a05e15c263bc0b81c033c5c980378688780c9310901121111b2642e22663a43a4a0e10afc,0xc0eb12d22c290da15831c39a5e2b81b453c5b8a4578570880d7918b006f171130271e21602242e23e39ef8624e,0x18ad6f5ad99260b4f31839435e417116a379b72e86f08e2d01af430dff1e2621204e29f0fb9a1,0x69162871c6b47edfed2cf12e4505dc9c11ff1e3e09d2710f3,0x1b99a21dc5c55e9d3e6846,0x1b55bf98,0x196d16eb,0x19846e3d,0x179bc590,0x13b31ce2,0xfca7435]⟩) tab hs hb (by unfold Good;decide+kernel)
  Kq
end
end Iris71.JointStep.LensData
