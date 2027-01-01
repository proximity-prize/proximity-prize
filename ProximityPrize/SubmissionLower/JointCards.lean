import ProximityPrize.SubmissionLower.JointSegment
import ProximityPrize.SubmissionLower.FlowTileSum
import ProximityPrize.SubmissionLower.GateMass7112
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
namespace Iris71.JointStep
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
  rw[←h 0 (by decide),←h 1 (by decide),←h 2 (by decide),←h 3 (by decide),←h 4 (by decide)]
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
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Iris71.JointStep.Band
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
end Iris71.JointStep.Band
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Iris71.JointStep.Band
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}{p u:ℚ}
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
end Iris71.JointStep.Band
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1200000
namespace Iris71.JointStep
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
end Iris71.JointStep
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep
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
end Iris71.JointStep
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Iris71.JointStep.Band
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
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep
open Finset
variable{m:ℚ}{tab:Layers m}{x y a b c d:ℚ}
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
end Iris71.JointStep
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep.LensData
variable{p:LensData}{t₀ t₁ m c d:ℕ}{u:ℚ}{L:ℕ→ℚ}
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
end Iris71.JointStep.LensData
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace Iris71.JointStep.LensData
variable{p:LensData}{m:ℚ}{tab:Layers m}{u:ℚ}
 {t t₀ t₁ c d:ℕ}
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
end Iris71.JointStep.LensData
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace Iris71.JointStep
open Iris71.Certificate
def preGood(s δ lo t w r w4:ℕ):Bool:=
 let S:=100000000
 decide (0<lo∧r≤w∧w^3≤S*r^2∧w≤S∧r<S ∧
  w4≤S∧w4^4≤S^3*r∧clockPre S S δ 170000 lo 200 t w r ∧
  clockPost S s δ 170000 lo 200 s w4)
end Iris71.JointStep
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
namespace Iris71.JointStep.LensData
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
end Iris71.JointStep.LensData
end
