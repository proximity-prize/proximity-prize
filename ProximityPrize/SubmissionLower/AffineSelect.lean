import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.AffineQuick
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 38000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace aaa.aap.Affine
open aaf aaq
abbrev Scheme:=(ℕ×ℕ×Bool)×Bool
variable{σ:Scheme}{b u₁:ℕ}
def abb(σ:Scheme):=if σ.2 then 1 else if 30≤σ.1.1 then 1 else 2
def aas(σ:Scheme)(b u:ℕ):=if σ.1.1<20 then aaq.aaP b u else 264939999999999998
def budget(σ:Scheme)(b u:ℕ):=
 if 30≤σ.1.1 then (if σ.1.1=31 then aaq.aaP b u else 264939999999999998)
 else aas σ b u-170000000000000
def abg(r:ℕ)(m:Bool):=if r=4∧m=true then 4 else if r=2∧m=false then 2 else 3
def aaO(χ r:ℕ)(m:Bool)(b:ℕ):=if r=4∧m=true then max 4 (3*b-5) else max 3 (if r=2∧χ=24∧b=13 then (if m=true then 20 else 33) else if r=2∧(χ=14∨χ=15∨χ=24)∧b=12 then (if m=true then 18 else 30) else if r=2∧m=true then 2*b-5 else if r=3∧12≤b then 3*b-10 else if r=3∧9≤b then 3*b-9 else 3*b-5)
def height(σ:Scheme)(u:ℕ):=if σ.2 then abg σ.1.2.1 σ.1.2.2 else vertical u
def aaT(σ:Scheme)(b u:ℕ):=if σ.2 then aaO σ.1.1 σ.1.2.1 σ.1.2.2 b else horizontal b u
def aaF(n:ℕ):=87932+(41*n+39)/40
theorem aaG(n:ℕ)(_hn:n≤782):
  7732000000*(43200+n)≤aaF n^2*43200:=by
 have hh:41*n≤40*((41*n+39)/40):=by omega
 unfold aaF
 nlinarith only[hh,Nat.zero_le n,sq_nonneg ((41*n+39)/40)]
theorem aaH(n:ℕ):0<aaF n:=by
 unfold aaF
 omega
def abh(σ:Scheme)(b u:ℕ):=if σ.2 then aaF (b*aaT σ b u) else rate b u
def cost(σ:Scheme)(b u a w:ℕ):ℚ:=
 let s:=aaT σ b u
 let t:=height σ u
 (abh σ b u:ℚ)^2*aae.mixed s t b u a w
def aaL(σ:Scheme)(b u a w:ℕ):ℕ:=
 let s:=aaT σ b u
 let t:=height σ u
 abh σ b u^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def aav(σ:Scheme)(b u a w:ℕ):ℕ:=(aaL σ b u a w+35999999)/36000000
def aaw(σ:Scheme)(b u:ℕ):=aav σ b u (b-1) (u-2)
theorem aaM(ht:height σ u₁≤aaT σ b u₁)(a w:ℕ):
  (aaL σ b u₁ a w:ℚ)=36*cost σ b u₁ a w:=by
 have he:11*u₁*w*height σ u₁ ≤
   (6*u₁*a+6*w*b)*height σ u₁+12*u₁*w*aaT σ b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold aaL cost
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
theorem aa4(hp:core b u₁)(a w:ℕ):
  cost σ b u₁ a w≤1000000*(aav σ b u₁ a w:ℚ):=by
 have ht:height σ u₁≤aaT σ b u₁:=by
  unfold height aaT
  split
  · unfold abg aaO;split_ifs<;>omega
  exact(aay hp).2.2.2.2.2.1.le
 have he:=aaM ht a w
 have hh:(aaL σ b u₁ a w:ℚ)≤36000000*(aav σ b u₁ a w:ℚ):=by
  exact_mod_cast (show aaL σ b u₁ a w≤36000000*aav σ b u₁ a w by unfold aav;omega)
 linarith only[he,hh]
def both(σ:Scheme)(b u a w l:ℕ):=2*l*aav σ b u a w
def aaE(σ:Scheme)(b u l:ℕ):=l*aaw σ b u
end aaa.aap.Affine
end
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
def fuel(σ:Scheme)(b u:ℕ):=budget σ b u/1000000-(aaq.fee b u b u+719999999)/720000000-18
def aaA(c m n t x y z r:ℕ):=
 decide (890*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem aaB(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:aaA c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/890):=by
 simp only[aaA,decide_eq_true_eq] at h
 have he:890*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure aai(σ:Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (fuel σ b u) (890*(both σ b u a w l+aaE σ b u l)) (aaE σ b u l)
  (890*both σ b u a w l*47205) y (y-890*k) y (y/890)
 aau:Cut (fuel σ b u) (890*(both σ b u a w l+aaE σ b u l)) (aaE σ b u l)
  (890*both σ b u a w l*aaN u) y (y-890*k) e (y/890)
theorem aai.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:aai σ b u a w l e x y)(h₁:aai σ b u a w l e x' y'):
  aai σ b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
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
end aaa.aap.Affine
end
end
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{μ τ κ y:ℚ}
def aaX(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=aaE σ b u l
 decide (890*k<y∧y≤890*l) &&
  aaA (fuel σ b u) (890*(m+n)) n (890*m*47205) y (y-890*k) y y &&
  aaA (fuel σ b u) (890*(m+n)) n (890*m*aaN u) y (y-890*k) e y
theorem aaZ(he:0<e)(h:aaX σ b u a w l e k j=true):
  aai σ b u a w l e k j:=by
 simp only[aaX,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=aaB ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def aal(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (890*(m+n)) n (890*m*47205) y (y-890*k) y (y/890))
  (hd:Cut c (890*(m+n)) n (890*m*t) y (y-890*k) e (y/890)):
  aal c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890):=by
 unfold Cut at hc hd
 have hpay:(((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold aal
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/890-k=(y-890*k)/890:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem aai.slope(he:0<e)(h:aai σ b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aal (fuel σ b u) (both σ b u a w l) (aaE σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end aaa.aap.Affine
end
end
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open aaq
variable{μ τ:ℚ}
theorem aal.abe(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:aal (fuel σ b u) (both σ b u a w l) (aaE σ b u l) k μ τ):
  aaf.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((fuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(aaE σ b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(aaE σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+aaE σ b u l)/(τ*τ)+(aaE σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+aaE σ b u l)/(τ*τ)+(aaE σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aan(σ:Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*abb σ*(k+1)∧y<r+1∧aai σ b u a w l e k y
end aaa.aap.Affine
end
end
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem aai.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:aai σ b u a w l e i x)(h₁:aai σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aai σ b u a w l e s z:=by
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
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aai.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
end aaa.aap.Affine
end
end TiltOffer
section TiltTurn
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
def aar(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*890*t/((38*y+78*890*x)*z)+(890/2:ℚ)*t/(y*z))<c
theorem aar.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:aar c m n t x y z R)(h₁:aar c m n t x' y' z' R'):
  aar c m n t (aax θ x x') (aax θ y y') (aax θ z z') (aax θ R R'):=by
 have hT:aax θ (38*y+78*890*x) (38*y'+78*890*x') =
   38*aax θ y y'+78*890*aax θ x x':=by unfold aax;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[aax.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*890*x by positivity)
  (show 0<38*y'+78*890*x' by positivity) hz hz' (show(0:ℚ)≤20*890*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(890/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,aax.add,aax.add,aax.add] at hs
 exact hs.trans_lt (aax.lt h h' h₀ h₁)
theorem abf(hi:0< i)(he:0<e)(hj:890*i<j)
  (h:aaA c (890*(m+n)) n (39*890*t*j) j (j-890*i) ((38*j+40*890*i)*e) j=true):
  aar c m n t i (j-890*i) e (j/890):=by
 have hs:=aaB ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*890*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(890:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold aar
 rw[show((890:ℚ)*(m+n))/(j*(j/890))=((m:ℚ)+n)/((j/890)*(j/890)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-890*i)+78*890*i=38*j+40*890*i by ring]
 field_simp
<;>ring
structure aaj(σ:Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (fuel σ b u) (890*(both σ b u a w l+aaE σ b u l)) (aaE σ b u l)
  (39*890*both σ b u a w l*47205) y (y-890*k) (38*y+40*890*k) (y/890)
 aau:aar (fuel σ b u) (both σ b u a w l) (aaE σ b u l)
  (both σ b u a w l*aaN u) k (y-890*k) e (y/890)
theorem aaj.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:aaj σ b u a w l e x y)(h₁:aaj σ b u a w l e x' y'):
  aaj σ b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
 constructor
 · exact aax.pos h h' hx hx'
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hZ:aax θ (38*y+40*890*x) (38*y'+40*890*x')=
     38*aax θ y y'+40*890*aax θ x x':=by unfold aax;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*890*x by positivity) (show 0<38*y'+40*890*x' by positivity) (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hZ,hY,hD] at hr
 · have hr:=aar.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
def aaY(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=aaE σ b u l
 decide (0<k∧890*k<y∧y≤890*l) &&
  aaA (fuel σ b u) (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) y &&
  aaA (fuel σ b u) (890*(m+n)) n (39*890*(m*aaN u)*y) y (y-890*k) ((38*y+40*890*k)*e) y
theorem aa0(he:0<e)(h:aaY σ b u a w l e k j=true):
  aaj σ b u a w l e k j:=by
 simp only[aaY,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*890*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,abf hk he ha h₁⟩
def aam(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.aa7 μ τ k*(τ-k))<c
theorem aa9 (hk : (0:ℚ)<k) (hp : 890*k<y) (he : 0<e)
    (hc : Cut c (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) (y/890))
    (hd : aar c m n (m*t) (k:ℚ) (y-890*k) e (y/890)) :
    aam c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890) := by
  unfold Cut at hc
  have hpay : (((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold aar at hd
  unfold aam
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/890-k=(y-890*k)/890 := by ring
  have hsmall : (890:ℚ)/max 47205 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47205:ℚ) ≤ max 47205 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-890*k)+78*890*k=38*y+40*890*k by ring] at hd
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
theorem aaj.slope(he:0<e)(h:aaj σ b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aam (fuel σ b u) (both σ b u a w l) (aaE σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,aa9 h.step h.above he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open aaq
variable{μ τ:ℚ}
theorem aam.abe(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:aam (fuel σ b u) (both σ b u a w l) (aaE σ b u l) k μ τ):
  aaf.aa6 l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((fuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.aa7 μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.aa8 μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(aaE σ b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(aaE σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+aaE σ b u l)/(τ*τ)+(aaE σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+aaE σ b u l)/(τ*τ)+(aaE σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aao(σ:Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*abb σ*(k+1)∧y<r+1∧aaj σ b u a w l e k y
end aaa.aap.Affine
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem aaj.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:aaj σ b u a w l e i x)(h₁:aaj σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aaj σ b u a w l e s z:=by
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
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aaj.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
end aaa.aap.Affine
end
end TiltTurn
section TiltCard
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
def aa3(σ:Scheme)(b u a w l e i x j y:ℕ):=
 (aaX σ b u a w l e i x && aaX σ b u a w l e j y) ||
 (aaY σ b u a w l e i x && aaY σ b u a w l e j y)
def aaz(σ:Scheme)(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*abb σ)≤ i) &&
   (aaX σ b u a w l e i x || aaY σ b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 σ b u a w l e i x j y &&
   aaz σ b u a w l e j y xs
theorem aaV(he:0<e)(hk:k≤u*w/(6*abb σ))
  (h:aaz σ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai σ b u a w l e s z∨aaj σ b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[aaz,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aaz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed(σ:Scheme)(b u a w l e q t r:ℕ):=
 aan σ b u a w l e q t r∨aao σ b u a w l e q t r
theorem aat(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:aaz σ b u a w l e i x xs=true):
  Mixed σ b u a w l e q t (march (q*t/(6*abb σ)) i x xs):=by
 obtain⟨s,z,hs,hz,hh⟩:=aaV he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*abb σ:=by unfold abb;split_ifs<;>decide
 have hx:q*t<6*abb σ*(s+1):=by
  rw[Nat.mul_comm (6*abb σ)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def aa1(σ:Scheme)(b u a w l e i x:ℕ)(xs:List Node):=
 decide (aaI u≤fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && aaz σ b u a w l e i x xs
end aaa.aap.Affine
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
variable{σ:Scheme}
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(σ:Scheme) (b u a w l e:ℕ):Prop where
 floor:aaI u≤fuel σ b u
 small:b*a<2130706433
 aaR:a≤l
 bound:l<18000000
 positive:0<e
 aaS:w≤a
 residual:w-u≤a-b
theorem aa2(h:aa1 σ b u a w l e i x xs=true):
  Basics σ b u a w l e∧aaz σ b u a w l e i x xs=true:=by
 rw[aa1,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure aad(σ:Scheme) (b u a w z p r l e c:ℕ):Prop extends Basics σ b u a w l e where
 rule:r=2∨r=3
 abd:aak b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),aag.aaQ a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed σ b u a w l e u t (f t)
def abi(d:ℕ)(xs:List Node):=xs.map fun v=>(⟨d*v.step,v.level⟩:Node)
theorem aaU(hs:aaz σ b u a w l e i x xs=true):
  x≤ march t (d*i) x (abi d xs):=by
 induction xs generalizing i x with
 | nil=>simp[abi,march]
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aaz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  change x≤ march t (d*i) x (⟨d*j,y⟩ :: abi d xs)
  rw[march]
  split
  · exact Nat.le_add_right ..
  exact hs.1.1.2.trans (ih hs.2)
theorem aba(hd:0<d)(hs:aaz σ b u a w l e i x xs=true):
  march (t/d) i x xs≤ march t (d*i) x (abi d xs):=by
 induction xs generalizing i x with
 | nil=>simp[abi,march]
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aaz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain⟨⟨⟨hi,hx⟩,_⟩,hh⟩:=hs
  change march (t/d) i x (⟨j,y⟩ :: xs)≤ march t (d*i) x (⟨d*j,y⟩ :: abi d xs)
  rw[march,march]
  by_cases hj:t≤d*j
  · have hq:t/d≤j:=(Nat.div_le_div_right hj).trans (by rw[Nat.mul_div_cancel_left _ hd])
    rw[if_pos hj,if_pos hq]
    apply Nat.add_le_add_left
    rw[←Nat.mul_sub,Nat.le_div_iff_mul_le (Nat.mul_pos hd (by omega))]
    have ha:=Nat.div_mul_le_self ((t/d-i)*(y-x)) (j-i)
    have hb:(t/d-i)*d≤t-d*i:=by
     rw[Nat.sub_mul,Nat.mul_comm i d]
     exact Nat.sub_le_sub_right (Nat.div_mul_le_self t d) _
    calc
     _=((t/d-i)*(y-x)/(j-i)*(j-i))*d:=by ring
     _≤((t/d-i)*(y-x))*d:=Nat.mul_le_mul_right _ ha
     _=(t/d-i)*d*(y-x):=by ring
     _≤_:=Nat.mul_le_mul_right _ hb
  rw[if_neg hj]
  split
  next ht=>
   apply le_trans _ (aaU hh)
   have he:=Nat.sub_le_sub_right ht i
   have hq:(t/d-i)*(y-x)/(j-i)≤y-x:=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ he)).trans (by rw[Nat.mul_div_cancel_left _ (by omega)])
   omega
  exact ih hh
end aaa.aap.Affine
end
end TiltCard
end
section
noncomputable section
namespace aaa.jX6
section
set_option backward.isDefEq.respectTransparency false
open aaa.bgm
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwf(a w z r:ℕ):=(adI.entries a w z).filter (fun x=>aab.bep x<r)
def fwg(E:Type)[Field E](a w z r:ℕ):=
 restrictSupport E (↑(fwf a w z r):Set Shape)
theorem afB:x∈fwf a w z r↔x.degree≤a∧ord x≤w∧x 3≤z∧aab.bep x<r:=by
 rw[fwf,mem_filter,entry,ad8]
 omega
theorem afD:F∈fwg E a w z r↔ ∀x∈F.support,x∈fwf a w z r:=
 mem_restrictSupport_iff E
theorem fwl(a w z:ℕ):Monotone (fwg E a w z):=by
 intro r s hrs F hF
 refine afD.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,ht⟩:=afB.mp (afD.mp hF x hx)
 exact afB.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩
theorem fwj(hn:F≠0):F∈fwg E a w z r↔
  F.totalDegree≤a∧idx F≤w∧bgp F≤z∧bet F<r:=by
 rw[afD]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ben y)
   refine⟨Finset.sup_le fun x hx=>(afB.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afB.mp (h x hx)).2.1,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(aem x).le.trans (afB.mp (h x hx)).2.2.1
   rw[bet,weightedTotalDegree,hg]
   exact(afB.mp (h x hx)).2.2.2
 rintro ⟨ha,hw,hz,hr⟩ x hx
 exact afB.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (aem x).symm.le.trans ((agZ tag F _ hx).trans hz),
  (agZ ben F _ hx).trans_lt hr⟩
instance fwi:Module.Finite E (fwg E a w z r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem fwo(E:Type)[Field E](a w z r:ℕ):
  finrank E (fwg E a w z r)=(fwf a w z r).card:=by
 rw[fwg,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end
section
set_option backward.isDefEq.respectTransparency false
open aaa.bgm
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwb(H:MvPolynomial Coord E)(a w z r:ℕ):=
 fwg E (a-H.totalDegree) (w-idx H) (z-1) (r-bet H)
def fwh(φ:MvPolynomial Coord E →ₐ[E] L)(a w z r:ℕ):=
 (fwg E a w z r).map φ.toLinearMap
instance fwp:Module.Finite E (fwh φ a w z r):=by
 unfold fwh
 infer_instance
theorem fwm(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=1)(hz:1≤z):
  H*F∈fwg E a w z r↔F∈fwb H a w z r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[fwj (mul_ne_zero hh he),fwb,fwj he,totalDegree_mul_of_isDomain hh he,
  idx,bet,bgp,aia _ hh he,aia _ hh he,aia _ hh he]
 simp only[idx,bet,bgp] at ht hu ⊢
 omega
theorem fwk(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=1)(hz:1≤z)
  (r:ℕ):fwg E a w z r⊓LinearMap.ker φ.toLinearMap =
   (fwb H a w z r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈fwg E a w z r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(fwm hh hb hu ht hz).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(fwm hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩
theorem fwn(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgp H=1)(hz:1≤z)
  (r:ℕ):finrank E (fwh φ a w z r)+(fwf (a-H.totalDegree) (w-idx H) (z-1) (r-bet H)).card =
   (fwf a w z r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (fwg E a w z r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,fwk hp hh hb hu ht hz,ahM _ hx,
  fwb,fwo,fwo] at hg
 exact hg
end
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwc(a w z q t:ℕ):=(adI.entries a w z).filter (fun x=>aab.bep x+q=t)
theorem fwe(a w z q t:ℕ):
  (fwf a w z (t+1-q)).card=(fwf a w z (t-q)).card+(fwc a w z q t).card:=by
 have he:fwf a w z (t+1-q)=fwf a w z (t-q) ∪ fwc a w z q t:=by
  ext x
  by_cases hx:x∈adI.entries a w z<;>simp[fwc,fwf,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem fwq(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  Monotone (fwh φ a w z):=
 fun _ _ hrs=>Submodule.map_mono (fwl a w z hrs)
theorem fwr(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  fwh φ a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((fwj he).mp hF).2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def aaQ(a w z b u q t:ℕ):=(fwc a w z 0 t).card-(fwc (a-b) (w-u) (z-1) q t).card
theorem bil(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgp H=1)(hz:1≤z)(t:ℕ):
  finrank E (fwh φ a w z (t+1))=finrank E (fwh φ a w z t)+
   aaQ a w z H.totalDegree (idx H) (bet H) t ∧
  (fwc (a-H.totalDegree) (w-idx H) (z-1) (bet H) t).card≤(fwc a w z 0 t).card:=by
 have hm:=Submodule.finrank_mono (fwq φ a w z (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=fwn hp hh hb hu ht hz t
 have h₂:=fwn hp hh hb hu ht hz (t+1)
 have he:=fwe a w z 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[fwe,he] at h₂
 unfold aaQ
 omega
def afr(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z t:ℕ):=
 aab.ahN l (fwh φ a w z t)
theorem biv(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):
  Monotone (afr φ l a w z):=fun _ _ ht=>afg le_rfl (fwq φ a w z ht)
theorem biw(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):afr φ l a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afr,fwr] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance bis:Module.Finite E (afr φ l a w z t):=ahP
theorem biu(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgp H=1)(hz:1≤z)(l t:ℕ):
  finrank E (afr φ l a w z (t+1))=finrank E (afr φ l a w z t)+
   (l+1)*aaQ a w z H.totalDegree (idx H) (bet H) t:=by
 rw[afr,afr,ahO,ahO,(bil hp hh hb hu ht hz t).1,mul_add]
end
end
section
open aaa.bgm aaa.aab aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E L:Type} [Field k][Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {P:ahJ k}{a w z l t:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem bir(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈fwa k l a w z):
  aab.project k φ P∈afr φ l a w z (w+1):=by
 obtain⟨hd,hf⟩:=fv8.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afD.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,hz⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact afB.mpr ⟨ha,hw,hz,by rw[ber];rw[ad8] at hw;omega⟩
theorem bix(φ:MvPolynomial Coord E →ₐ[E] L):
  afr φ l a w z t≤bem φ l a w t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine bes.mpr fun x hx=> ?_
 obtain⟨hd,hw,_,ht⟩:=afB.mp (afD.mp hF _ hx)
 exact beo.mpr ⟨hd,hw,ht⟩
end
end aaa.jX6
end
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.m0U
open aaa.beu
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
open adI Biv abk.Geometry.anM
def tails(w z t:ℕ):=(aru w).filter (fun x=>x.2.2.1≤z∧x.2.1+2*x.2.2.1=t)
theorem a5f(a w z q t:ℕ):
  (jX6.fwc a w z q t).card =
   if q≤t then ∑x∈tails w z (t-q),(a+1-atb x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if x 3≤z∧aab.bep x+q=t then 1 else 0
   have he:(jX6.fwc a w z q t).card= ∑x∈adI.entries a w w,f x:=by
    have hf:jX6.fwc a w z q t =
      (adI.entries a w w).filter (fun x=>x 3≤z∧aab.bep x+q=t):=by
     ext x
     simp only[jX6.fwc,mem_filter,entry,ad8]
     constructor<;>intro h<;>omega
    rw[hf,card_filter]
   rw[he,tails,sum_filter]
   refine aG8 a w _ _ fun b c d s _=> ?_
   simp_rw [f,aab.ber]
   change ∑_∈range (a+1-(b+c+d)),(if d≤z∧c+2*d+q=t then 1 else 0) =
    (if d≤z∧c+2*d=t-q then a+1-(b+c+d) else 0)
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem a4V{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
def bound(z t:ℕ):=min (t/2) z
theorem m0V(z t:ℕ):bound z t≤z:=min_le_right _ _
theorem m0W(z t:ℕ):2*bound z t≤t:=by
 unfold bound
 omega
theorem le_bound{d z t:ℕ}(h₀:d≤z)(h₁:2*d≤t):d≤bound z t:=by
 unfold bound
 omega
def length(w z t:ℕ):=min (bound z t+1) (w+bound z t+1-2*t)
def rem(w z t:ℕ):=w+bound z t-2*t
def cut(z t:ℕ):=t-bound z t
def bex(w z t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t-2*(bound z t-x.1),bound z t-x.1,rem w z t-x.1-x.2)
theorem a5g:(b,c,d,s)∈tails w z t↔b+2*c+3*d+s=w∧d≤z∧c+2*d=t:=by
 rw[tails,mem_filter,art]
theorem beA(a w t:ℕ):
  ∑x∈tails w z t,(a+1-atb x) =
   ∑i∈range (length w z t), ∑j∈range (rem w z t-i+1),(a+1-(j+cut z t+i)):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>bex w z t x) (fun y _=>⟨bound z t-y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length,rem] at hij
   rw[bex,a5g]
   simp only[rem] at *
   have h₀:=m0V z t
   have h₁:=m0W z t
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[mem_sigma,mem_range,length,rem]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change (⟨bound z t-(bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show bound z t-(bound z t-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[bex,rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change a+1-(j+cut z t+i)=a+1-(j+(t-2*(bound z t-i))+(bound z t-i))
   unfold cut
   have h₁:=m0W z t
   omega
def bew(z h n:ℤ):=
 6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol(a w z t:ℕ):=
 (bew (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) (length w z t)/12).toNat
theorem families(ha:w≤a)(hn:n≤length w z t):
  12*((∑i∈range n,∑j∈range (rem w z t-i+1),(a+1-(j+cut z t+i)):ℕ):ℤ) =
   bew (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) n:=by
 induction n with
 | zero=>simp[bew]
 | succ n ih=>
  have hn':=hn
  unfold length at hn'
  have hm:rem w z t+cut z t≤a:=by have hb:=m0W z t;unfold rem cut;omega
  have hr:n≤rem w z t:=by unfold rem;omega
  have hf:2*∑j∈range (rem w z t-n+1),(a+1-(j+cut z t+n)) =
    (rem w z t-n+1)*(2*(a-cut z t)+2-rem w z t-n):=by
   refine a4V fun j hj=> ?_
   omega
  have hg:=congrArg (fun y:ℕ=>(y:ℤ)) hf
  simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
   Nat.cast_sub hr,Nat.cast_sub (by omega:n≤2*(a-cut z t)+2-rem w z t),
   Nat.cast_sub (by omega:rem w z t≤2*(a-cut z t)+2)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold bew
  linear_combination 6*hg
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w z t,(a+1-atb x)=vol a w z t:=by
 rw[beA,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]
def count(a w z b u q t:ℕ):=
 vol a w z t-(if q≤t then vol (a-b) (w-u) (z-1) (t-q) else 0)
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  jX6.aaQ a w z b u q t=count a w z b u q t:=by
 rw[jX6.aaQ,a5f,a5f,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
def plain(a w z t:ℕ):=
 let y:=rem w z t
 let n:=length w z t
 let h:=2*(a-cut z t)+2
 n*(6*(y+1)*(h-y)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem j90(ha:w≤a)(t:ℕ):plain a w z t=vol a w z t:=by
 let y:=rem w z t
 let n:=length w z t
 let h:=2*(a-cut z t)+2
 have hz:y≤h:=by unfold h y rem cut bound;omega
 let L:=6*(y+1)*(h-y)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut z t:ℕ)+2-(y:ℤ)= ↑(h-y):=by unfold h at *;omega
 have he:bew y (↑(h-y:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold bew L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(bew y (2*(a-cut z t:ℕ)+2-(y:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 omega
def simple(a w z b u q t:ℕ):=
 plain a w z t-(if q≤t then plain (a-b) (w-u) (z-1) (t-q) else 0)
theorem jYD(ha:w≤a)(ht:w-u≤a-b)(q:ℕ):
  simple a w z b u q=count a w z b u q:=by
 funext t
 simp only[simple,count,j90 ha,j90 ht]
end aaa.m0U
end
end
noncomputable section
namespace aaa.adH
variable{ξ χ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem jYh(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=1)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 1 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   jX6.aaQ a w z H.totalDegree (Raw.index H) (bet (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈bem φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤1∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hr (t:ℕ):=jX6.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((bgm.bhY H).trans hZ) hM.ajs.cap l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inr hp₀) hs bgw
  (jX6.biw φ l a w z) (jX6.biv φ l a w z)
  (fun _=>jX6.bis) (fun t _=>hr t)
  (fun P hP=>jX6.bir φ (afg le_rfl (fun _ h=>(aag.bio.mp (bio.mp (bgv h)).1).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,jX6.bix φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.adH
end
noncomputable section
namespace aaa.aap.Affine.jX6
open aaa.aap.Affine
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z zc χ:ℕ}{xs:List Node}
def aQ9(χ:ℕ):Scheme:=((if χ%2=1 then 31 else 30,0,false),false)
theorem h3u(i x:ℕ)(xs:List Node)(a w z b u:ℕ):
  fRG (m0U.simple a w z b u 3) w 5 9 0 i x xs =
  fRG (m0U.simple a w z b u 3) (min w ((w+z)/2)) 5 9 0 i x xs:=by
 rw[fRH _ (by decide) (Nat.zero_le _),fRH _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+m0U.bound z t+1-2*t=0:=by have hb:=m0U.m0V z t;omega
 have hz:m0U.plain a w z t=0:=by
  simp only[m0U.plain,m0U.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[m0U.simple,hz,Nat.zero_sub,zero_mul]
def f1C(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (aaX (aQ9 χ) b u a 0 l e i x || aaY (aQ9 χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 (aQ9 χ) b u a 0 l e i x j y &&
   f1C χ b u a w l e j y xs
theorem jYo(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:f1C χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai (aQ9 χ) b u a 0 l e s z∨aaj (aQ9 χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[f1C,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[f1C,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def bmx(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(aai (aQ9 χ) b u a w l e k y∨aaj (aQ9 χ) b u a w l e k y)
def jYp(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (aaI u≤fuel (aQ9 χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧bmw b u a w z) && f1C χ b u z w l e i x xs
theorem jYq(h:jYp χ b u a w l e z i x xs=true):
  Basics (aQ9 χ) b u a w l e∧bmw b u a w z∧f1C χ b u z w l e i x xs=true:=by
 rw[jYp,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure jYd(χ b u a w zc l e c:ℕ):Prop extends Basics (aQ9 χ) b u a w l e where
 abd:∃z:ℕ,bmw b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),aaa.jX6.aaQ a w zc b u 3 t*r t)≤c ∧
   ∀t≤w,bmx χ b u z 0 l e t (r t)
theorem jYn(h:jYp χ b 6 a w l e z i x xs=true)
  (hs:fRG (m0U.simple a w zc b 6 3) (min w ((w+zc)/2)) 5 9 0 i x xs≤c):
  jYd χ b 6 a w zc l e c:=by
 obtain⟨ha,hp,hc⟩:=jYq h
 refine⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←h3u,m0U.jYD ha.aaS ha.residual,
    fRH _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [m0U.count_eq ha.aaS ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=jYo ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end aaa.aap.Affine.jX6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.nux
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
/-- For the sloped rows the lower bound also uses the top coefficient. -/
def aNg(b _s M:ℕ):ℕ:=
 if b≤7 then
  let v:=M-(if M≤7 then 1 else 2)
  v*178276+(v-(b-2))*83868+2*131071
 else if M≤7 then (M-1)*178276+2*131071
 else if M=8∧b≤10 then 1441783
 else 0
def threshold(b u a w L₀ L₁:ℕ):ℕ:=
 if a-b+(w-u)≤L₀-L₁ then 0 else L₁
def Balance[Fintype ι](b s L:ℕ)(μ:ι→ℕ):=
 ∀M,aNg b s M≤(∑i,(M-μ i))+L
structure hPh(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 aOt:L₁≤L₀
 high:∃n,m≤n∧aag.biy (a-b) (w-u) (z-t₀) (q₀-r₀) n
 aKP:∃M v r,262144*r≤v*(aNg b (threshold b u a w L₀ L₁) M-L) ∧
  ∀j≤b+u,
  aav a w z q₀ L₀ (m-e*j)+v*(M-j)≤δ+r +
   aav (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-(e+1)*j)
variable[Fintype ι]{δ L:ℕ}
theorem hPr[CharP k 2130706433](h:hPh H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L)(bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) L μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ L₀ d n)
  (W:=bmL pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 obtain⟨M,v,r,cap,fee⟩:=h.aKP
 obtain⟨u,hu,hb⟩:=h.high
 have hf (i:ι):finrank k ((atj k a w z q₀ L₀ d n).map (f i)) +
   v*(M-μ i)≤δ+r:=by
  have hh':=bmJ (H:=H) hh
   h.size h.width h.cap h.joint h.aOt (hp i) hb (show m-e*μ i-μ i≤u by omega)
   (atj k a w z q₀ L₀ d n) bgv
  have hl:=fee (μ i) (aHV hH (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 have bound:=cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (bal M)))
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end aaa.adH.nux
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.nux
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
section
variable[Fintype ι][CharP k 2130706433]
theorem hPl(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:hPh H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H))
  (bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) (altitude (131071+D.natDegree) H) μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=bjf hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=bjf hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=hPr hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint hM.aOt ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (bjx a w z q₀ L₀) (bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 ajs:hPh b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L
 aaR:a≤l
 root:a≤L₀
 adu:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem hPo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:∀s≤aTw H,Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   aag.aaQ a w z q₀ r₀ H.totalDegree (Raw.index H) (aag.afz r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈aag.afr φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have hs':threshold H.totalDegree (Raw.index H) a w L₀ L₁≤aTw H:=by
  unfold threshold
  split
  · exact Nat.zero_le _
  · omega
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs (bal _ hs') hM.whole hM.extra
 have hr (t:ℕ):=aag.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((aag.bhY H).trans hZ) hM.ajs.cap ((aag.bhX H).trans hQ) hM.ajs.joint l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inl hQ) hs bgw
  (aag.biw φ l a w z q₀ r₀) (aag.biv φ l a w z q₀ r₀)
  (fun _=>aag.bis) (fun t _=>hr t)
  (fun P hP=>aag.bir φ (afg le_rfl (fun _ h=>(bio.mp (bgv h)).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end
end aaa.adH.nux
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.nux
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable{M B C J:ℕ}
def uES(b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J:ℕ):=
 decide (262144*C≤B*(aNg b (threshold b u a w L₀ L₁) M-J)) &&
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 biL (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   aaq.check (fun j=>decide (B*(M-j)≤δ+C) &&
    bhb b u a w z p t₀ r₀ (m-e*j) j (δ+C-B*(M-j))) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   bhd a w z p y m && bhd (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   aaq.check (fun j=>decide (B*(M-j)≤δ+C) &&
    bhq b u a w z p t₀ r₀ y v (m-e*j) j (δ+C-B*(M-j))) (b+u+1))
theorem uET{L:ℕ}(h:uES b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J=true)
  (hl:L≤J):hPh b u a w z p L₀ t₀ r₀ L₁ m e δ L:=by
 unfold uES at h
 rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
 obtain⟨⟨⟨he,ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨ha,hw,hz,hp,hL,biM ht,M,B,C,he.trans
  (Nat.mul_le_mul_left B (Nat.sub_le_sub_left hl _)),fun j hj=> ?_⟩
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 split at h
 next h₀=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  rw[bha h₀,bha h.1]
  have hv:=aaq.checked h.2 (Nat.lt_succ_of_le hj)
  rw[Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh:=bhc hv.2
  omega
 next h₀=>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩:=h
  have he:=aaq.checked h (Nat.lt_succ_of_le hj)
  rw[Bool.and_eq_true,decide_eq_true_eq] at he
  have hh:=bhr (δ:=δ+C-B*(M-j)) (j:=j) hy ((bhk h₁).lower (Nat.sub_le m (e*j)))
   ((bhk h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
   he.2
  rw[Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
  omega
end aaa.adH.nux
end
end
section
noncomputable section
namespace aaa.adH.nux
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open aab
variable {k i' h' k':ℕ}
theorem a5o (ha:allowed 131071 j m e) (hl:L≤j) (hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem a5t (hh:h≤890) (hline:aTy p q 0 h 890) (hi:i=131071*b∨131961*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131961))]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
def bkb (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 biq l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<bip l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem bkb.linear (hp:0<p+q)
  (hj:aTy p q i j k) (hh:aTy p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (aTy.fixed p q (131071*adH.degree a w z q₀ L₀))).add (hh.right (adH.depth a w z q₀ L₀))).add
  (aTy.fixed p q (262144*δ))).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (adH.bjx a w z q₀ L₀))
 have hs:=(((((ht.right (adH.count a w z q₀ L₀)).add (hj.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (aTy.fixed p q (131071*adH.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (adH.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (adH.bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem bkb.a5y (hs:allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i) (hj:max i (131961*b)≤j)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890)
  (h₂:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890)
  (hh:h≤890) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5o hs (hh₀.trans hr) hh
 have hy:=a5o hs le_rfl hh
 have hA:=bkb.linear hp (a5t hh hq hi) hq
  (a5o hs (hl.trans hr) (by decide)) hx
  (a5o hs hj le_rfl) h₀ h₁
 have hB:=bkb.linear hp (aTy.fixed p q j) hq
  (a5o hs le_rfl (by decide)) hy
  (a5o hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact bkb.linear hp hr' (aTy.fixed r s h) hx (a5o hs hr hh) hy hA hB
def bkd (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 decide ((l+1)*(n*bjC (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*bjE a w z q₀ L₀+h*bjG a w z q₀ L₀+262144*δ+c)
  +h*bjI a w z q₀ L₀ <
  (l+1)*(n*bjC a w z q₀ L₀+L*bjC (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*bjE (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*bjG (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*bjI (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem bke (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold bkb
 dsimp only[biq,bip]
 rw[←bjD h₁ ha,←bjD h₂ ht,←bjF h₁ ha,
  ←bjF h₂ ht,←bjH h₁ ha,←bjH h₂ ht,
  ←bjJ h₁ ha,←bjJ h₂ ht]
 exact of_decide_eq_true hc
end aaa.adH.nux
end
noncomputable section
namespace aaa.adH.nux
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open aab
variable {g g₀ g₁:ℕ}
def ready (a w z p L:ℕ):=
 biN a w z p && bhd a w z p (a+w-L) 0
theorem bkj (hh:ready a w z p L=true):
  Model a w z p∧Fit a w z p (a+w-L):=by
 rw[ready,Bool.and_eq_true] at hh
 exact⟨biO hh.1,(bhk hh.2).toFit⟩
end aaa.adH.nux
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.nux
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open aab
variable {g g₀ g₁:ℕ}
structure atH where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 gXi:ℕ
def atH.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:atH):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890 &&
  nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890 &&
  uES b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.gXi j
def bka (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem atH.sound (x:atH) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤890) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  bka b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,Y₀,M,V,C⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨a+w-Y₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,nux.a5o ha hr hh,
  uET hm hr,hL,hL₀,hL₁,hw,
  nux.bkb.a5y ha hi hj (nux.bke hM hN hF hG h₀)
   (nux.bke hM hN hF hG h₁) (nux.bke hM hN hF hG h₂)
   (nux.bke hM hN hF hG h₃) hh hl hr hd⟩
end aaa.adH.nux
end
noncomputable section
namespace aaa.adH.nux
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤890→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  bka b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List atH→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem agree {xs:List atH}
  (hx:pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def bkc (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178276+1) 0 u
theorem bhZ (hm:bkc b u a w z q₀ t₀ r₀ l d c)
  (hh:h≤890) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178276) (H:ahI k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ,aTw H≤L₁∧(aTw H=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
   allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=aTr H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (aTw H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[bka,Nat.add_sub_of_le hs] at hx
end aaa.adH.nux
end
end
section
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
def budget(b u:ℕ):=aaq.aaP b u-if 9≤b∧b≤14∧u=6 then 170000000000000 else 0
def fuel(b u:ℕ):=budget b u/1000000-(aaq.fee b u b u+719999999)/720000000-18
def aaA(c m n t x y z r:ℕ):=
 decide (890*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
theorem aaB(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:aaA c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/890):=by
 simp only[aaA,decide_eq_true_eq] at h
 have he:890*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure aai(b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (fuel b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (890*both b u a w l*47205) y (y-890*k) y (y/890)
 aau:Cut (fuel b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (890*both b u a w l*aaN u) y (y-890*k) e (y/890)
theorem aai.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:aai b u a w l e x y)(h₁:aai b u a w l e x' y'):
  aai b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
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
end aaa.aap.Tilt
end
end
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{μ τ κ y:ℚ}
def aaX(b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (890*k<y∧y≤890*l) &&
  aaA (fuel b u) (890*(m+n)) n (890*m*47205) y (y-890*k) y y &&
  aaA (fuel b u) (890*(m+n)) n (890*m*aaN u) y (y-890*k) e y
theorem aaZ(he:0<e)(h:aaX b u a w l e k j=true):
  aai b u a w l e k j:=by
 simp only[aaX,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=aaB ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def aal(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (890*(m+n)) n (890*m*47205) y (y-890*k) y (y/890))
  (hd:Cut c (890*(m+n)) n (890*m*t) y (y-890*k) e (y/890)):
  aal c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890):=by
 unfold Cut at hc hd
 have hpay:(((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold aal
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/890-k=(y-890*k)/890:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-890*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem aai.slope(he:0<e)(h:aai b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aal (fuel b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end aaa.aap.Tilt
end
end
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open aaq
variable{μ τ:ℚ}
theorem aal.abe(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:aal (fuel b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.shared l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((fuel b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aan(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧aai b u a w l e k y
end aaa.aap.Tilt
end
end
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem aai.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:aai b u a w l e i x)(h₁:aai b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aai b u a w l e s z:=by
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
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aai.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
end aaa.aap.Tilt
end
end TiltOffer
section TiltTurn
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
def aar(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*890*t/((38*y+78*890*x)*z)+(890/2:ℚ)*t/(y*z))<c
theorem aar.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:aar c m n t x y z R)(h₁:aar c m n t x' y' z' R'):
  aar c m n t (aax θ x x') (aax θ y y') (aax θ z z') (aax θ R R'):=by
 have hT:aax θ (38*y+78*890*x) (38*y'+78*890*x') =
   38*aax θ y y'+78*890*aax θ x x':=by unfold aax;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[aax.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*890*x by positivity)
  (show 0<38*y'+78*890*x' by positivity) hz hz' (show(0:ℚ)≤20*890*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(890/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,aax.add,aax.add,aax.add] at hs
 exact hs.trans_lt (aax.lt h h' h₀ h₁)
theorem abf(hi:0< i)(he:0<e)(hj:890*i<j)
  (h:aaA c (890*(m+n)) n (39*890*t*j) j (j-890*i) ((38*j+40*890*i)*e) j=true):
  aar c m n t i (j-890*i) e (j/890):=by
 have hs:=aaB ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*890*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(890:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold aar
 rw[show((890:ℚ)*(m+n))/(j*(j/890))=((m:ℚ)+n)/((j/890)*(j/890)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-890*i)+78*890*i=38*j+40*890*i by ring]
 field_simp
<;>ring
structure aaj(b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:890*k<y
 cap:y≤890*l
 aaK:Cut (fuel b u) (890*(both b u a w l+aaE b u l)) (aaE b u l)
  (39*890*both b u a w l*47205) y (y-890*k) (38*y+40*890*k) (y/890)
 aau:aar (fuel b u) (both b u a w l) (aaE b u l)
  (both b u a w l*aaN u) k (y-890*k) e (y/890)
theorem aaj.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:aaj b u a w l e x y)(h₁:aaj b u a w l e x' y'):
  aaj b u a w l e (aax θ x x') (aax θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:aax θ (y/890) (y'/890)=aax θ y y'/890:=by unfold aax;ring
 have hD:aax θ (y-890*x) (y'-890*x')=aax θ y y'-890*aax θ x x':=by unfold aax;ring
 constructor
 · exact aax.pos h h' hx hx'
 · have hd:=aax.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(aax.mono h h' h₀.cap h₁.cap).trans_eq (aax.self ..)
 · have hZ:aax θ (38*y+40*890*x) (38*y'+40*890*x')=
     38*aax θ y y'+40*890*aax θ x x':=by unfold aax;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*890*x by positivity) (show 0<38*y'+40*890*x' by positivity) (by positivity) (by positivity) h₀.aaK h₁.aaK
   rwa[hZ,hY,hD] at hr
 · have hr:=aar.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.aau h₁.aau
   rwa[hY,hD,aax.self] at hr
def aaY(b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=aaE b u l
 decide (0<k∧890*k<y∧y≤890*l) &&
  aaA (fuel b u) (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) y &&
  aaA (fuel b u) (890*(m+n)) n (39*890*(m*aaN u)*y) y (y-890*k) ((38*y+40*890*k)*e) y
theorem aa0(he:0<e)(h:aaY b u a w l e k j=true):
  aaj b u a w l e k j:=by
 simp only[aaY,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=aaB ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*890*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,abf hk he ha h₁⟩
def aam(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.aa7 μ τ k*(τ-k))<c
theorem aa9 (hk : (0:ℚ)<k) (hp : 890*k<y) (he : 0<e)
    (hc : Cut c (890*(m+n)) n (39*890*m*47205) y (y-890*k) (38*y+40*890*k) (y/890))
    (hd : aar c m n (m*t) (k:ℚ) (y-890*k) e (y/890)) :
    aam c m n k (890/max 47205 ((t:ℚ)*y/e)) (y/890) := by
  unfold Cut at hc
  have hpay : (((890*(m+n):ℕ):ℚ))/(y*(y/890))=((m:ℚ)+n)/((y/890)*(y/890)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold aar at hd
  unfold aam
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/890-k=(y-890*k)/890 := by ring
  have hsmall : (890:ℚ)/max 47205 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47205:ℚ) ≤ max 47205 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-890*k)+78*890*k=38*y+40*890*k by ring] at hd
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
theorem aaj.slope(he:0<e)(h:aaj b u a w l e k y):
  ∃κ μ τ:ℚ,47205≤κ∧0<μ∧k<τ∧τ≤l∧890=κ*μ ∧
   κ*(μ*τ)=y∧aaN u*(μ*τ)≤e ∧
   aam (fuel b u) (both b u a w l) (aaE b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47205 ((aaN u:ℚ)*y/e)
 have hk:47205≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,890/κ,y/890,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,aa9 h.step h.above he h.aaK h.aau⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(aaN u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open aaq
variable{μ τ:ℚ}
theorem aam.abe(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:aam (fuel b u) (both b u a w l) (aaE b u l) k μ τ):
  aaf.aa6 l k μ τ (agx b u a w) (agx b u (b-1) (u-2)) ≤
   1000000*((fuel b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.aa7 μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.aa8 μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*agx b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*agx b u (b-1) (u-2)≤1000000*x*(aaE b u l:ℚ):=by
  unfold aaE aaw
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (aa4 hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (aaE b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(aaE b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+aaE b u l)/(τ*τ)+(aaE b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def aao(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧aaj b u a w l e k y
end aaa.aap.Tilt
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem aaj.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:aaj b u a w l e i x)(h₁:aaj b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   aaj b u a w l e s z:=by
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
 refine⟨k,aax θ x y,le_rfl,?_,hI ▸ aaj.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (aa5 _ _ hp) _
end aaa.aap.Tilt
end
end TiltTurn
section TiltCard
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
def aa3(b u a w l e i x j y:ℕ):=
 (aaX b u a w l e i x && aaX b u a w l e j y) ||
 (aaY b u a w l e i x && aaY b u a w l e j y)
def aaz(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (aaX b u a w l e i x || aaY b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 b u a w l e i x j y &&
   aaz b u a w l e j y xs
theorem aaV(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:aaz b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai b u a w l e s z∨aaj b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[aaz,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aaz,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed(b u a w l e q t r:ℕ):=
 aan b u a w l e q t r∨aao b u a w l e q t r
theorem aat(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:aaz b u a w l e i x xs=true):
  Mixed b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=aaV he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def aa1(b u a w l e i x:ℕ)(xs:List Node):=
 decide (aaI u≤fuel b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && aaz b u a w l e i x xs
end aaa.aap.Tilt
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Tilt
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(b u a w l e:ℕ):Prop where
 floor:aaI u≤fuel b u
 small:b*a<2130706433
 aaR:a≤l
 bound:l<18000000
 positive:0<e
 aaS:w≤a
 residual:w-u≤a-b
theorem aa2(h:aa1 b u a w l e i x xs=true):
  Basics b u a w l e∧aaz b u a w l e i x xs=true:=by
 rw[aa1,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure aad(b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 abd:aak b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),aag.aaQ a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
theorem nd2(h:aa1 b 6 a w l e i x xs=true)
  (hf₁:fRD a w z p=true)(hf₂:fRD (a-b) (w-6) (z-2) (p-r)=true)
  (hr:r=2∨r=3)(hs:(nd3 b a w z p r cuts).full w 0 i x xs=some c):
  aad b 6 a w z p r l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 exact⟨ha,hr,fun ho=>⟨bdr 6 6 i x xs,nd1 (fRE hf₁) hr (fRE hf₂) hs ho,
  fun t ht=>aat ha.positive le_rfl ht hc⟩⟩
end aaa.aap.Tilt
end
end TiltCard
end
section
noncomputable section
namespace aaa.adH.Tilt
set_option backward.isDefEq.respectTransparency false
open aaa.adH.nux
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{K₀:Type} [Field K₀]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI K₀}{x y:Shape}{α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open aab
variable{k i' h' k':ℕ}
theorem uFd(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤890):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem uFe(hh:h≤890)(hline:aTy p q 0 h 890)(hi:i=131071*b∨131961*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (131961*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131961))]
   exact((aTy.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131961 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact aTy.fixed ..
variable{R δ₀ δ₁:ℕ}
theorem agu(hp:0<p+q)
  (hj:aTy p q i j k)(hh:aTy p q i' h' k')
  (hm:aTy p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (aTy.fixed p q (131071*adH.degree a w z q₀ L₀))).add (hh.right (adH.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (adH.bjx a w z q₀ L₀))
 have hs:=(((((ht.right (adH.count a w z q₀ L₀)).add (hj.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (aTy.fixed p q (131071*adH.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (adH.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (adH.bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem uFa(hs:allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i)(hj:max i (131961*b)≤j)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+890*R) c i 0)(h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890)
  (h₂:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+890*R) c j 0)(h₃:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890)
  (hh:h≤890)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(890-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hx₀:aTy p q (δ+890*R) (δ+(890-h)*R) δ:=by
  have hw:=((aTy.fixed p q 890).sub hq (by decide) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (aTy.fixed p q δ).add hw
 have hh₀:=(max_le hl hd)
 have hx:=uFd hs (hh₀.trans hr) hh
 have hy:=uFd hs le_rfl hh
 have hA:=agu hp (uFe hh hq hi) hq hx₀
  (uFd hs (hl.trans hr) (by decide)) hx
  (uFd hs hj le_rfl) h₀ h₁
 have hB:=agu hp (aTy.fixed p q j) hq hx₀
  (uFd hs le_rfl (by decide)) hy
  (uFd hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact agu hp hr' (aTy.fixed r s h) (aTy.fixed ..) hx (uFd hs hr hh) hy hA hB
end aaa.adH.Tilt
end
end
section
section TiltCoverage
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open aab
variable {g g₀ g₁:ℕ}
structure atH where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 gXi:ℕ
 ap9:ℕ
 rate:ℕ
 cost:ℕ
def atH.check (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i:ℕ) (x:atH):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d+5*x.rate≤e∧(x.rate=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20)))∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+890*x.cost) c i 0 && nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890 &&
  nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+890*x.cost) c j 0 && nux.bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890 &&
  uES b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.gXi j x.ap9 x.rate χ x.cost
def bka (b u a w z q₀ t₀ r₀ l d c χ g L h:ℕ):=
 ∃L₀ L₁ m e δ ξ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
  allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem atH.sound (x:atH) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i=true)
  (hh:h≤890) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  bka b u a w z q₀ t₀ r₀ l d c χ g L h:=by
 rcases x with ⟨m,e,j,δ,Y₀,M,V,C,B,R,Z₁⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨a+w-Y₀,b+g₁,m,e,δ+(890-h)*Z₁,R,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,hopt,uFd ha hr hh,
  uET hm hr hh,hL,hL₀,hL₁,hw,
  by exact(uFa (δ:=δ) (R:=Z₁) ha hi hj (nux.bke hM hN hF hG h₀)
   (nux.bke hM hN hF hG h₁) (nux.bke hM hN hF hG h₂)
   (nux.bke hM hN hF hG h₃) hh hl hr hd)⟩
end aaa.adH.Tilt
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁:ℕ):=
 ∀h L g,h≤890→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  bka b u a w z q₀ t₀ r₀ l d c χ g L h
def pack (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j:ℕ):ℕ→ List atH→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j (x.top+1) xs
theorem agree {xs:List atH}
  (hx:pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c χ j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c χ i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def bkc (b u a w z q₀ t₀ r₀ l d c χ:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178276+1) 0 u
theorem bhZ (hm:bkc b u a w z q₀ t₀ r₀ l d c χ)
  (hh:h≤890) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178276) (H:ahI k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ ξ,aTw H≤L₁∧(aTw H=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
   allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=aTr H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (aTw H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[bka,Nat.add_sub_of_le hs] at hx
def uFc (χ i:ℕ):=if (χ=14∨χ=16) then 3 else 0
theorem uFb (hm:Coverage b u a w z q₀ t₀ r₀ l d c χ L (L+1) (uFc χ (L+1)) u)
  (hh:h≤890) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178276) (H:ahI k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u) (h14:(χ=14∨χ=16)→ b+3≤aTw H):
  ∃L₀ L₁ m e δ ξ,aTw H≤L₁∧(aTw H=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
   allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=aTr H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (aTw H-b) hh hd le_rfl
  (Nat.lt_succ_self L) (by unfold uFc;split<;>omega) (by omega)
 rwa[bka,Nat.add_sub_of_le hs] at hx
end aaa.adH.Tilt
end
end
end TiltCoverage
section TiltPlans
namespace aaa.adH.Tilt
def bhV (b u r:ℕ):= ∃a w z p l d c,aap.Tilt.aad b u a w z p r l d c ∧
 bkc b u a w z p 2 r l d c 0 ∧
 (b=11→ bkc b u a w z p 2 r l d c 1)
end aaa.adH.Tilt
end TiltPlans
namespace aaa.aap
def Affine.Span (b u r χ i j:ℕ):= ∃a w z p l d c,
  (∀q cut:Bool,Affine.aad ((χ,r,if q=true∧r=2 then cut else false),q) b u a w z p r l d c)∧adH.Tilt.Coverage b u a w z p 2 r l d c χ i j (adH.Tilt.uFc χ j) u
def Affine.aj0 (b u r χ i j:ℕ):=
 ∀L,i≤L→ L<j→ Affine.Span b u r χ L (L+1)
def Affine.a5l (b u r χ:ℕ):=
 Affine.aj0 b u r χ (131071*b) ((b+u)*178276+1)
theorem Affine.Span.aEe {b u r χ i j:ℕ} (h:Affine.Span b u r χ i j):
  Affine.aj0 b u r χ i j:=by
 obtain⟨a,w,z,p,l,d,c,hs,hf⟩:=h
 intro L hlo hhi
 refine⟨a,w,z,p,l,d,c,hs,?_⟩
 intro h M g hh hd hl hr hg hx
 apply hf h M g hh hd (by omega) (by omega) _ hx
 unfold adH.Tilt.uFc at hg ⊢
 split_ifs at *<;>omega
theorem Affine.aj0.join {b u r χ i j k:ℕ}
  (h:Affine.aj0 b u r χ i j) (h':Affine.aj0 b u r χ j k):
  Affine.aj0 b u r χ i k:=by
 intro L hlo hhi
 rcases lt_or_ge L j with ht|ht
 · exact h L hlo ht
 exact h' L ht hhi
end aaa.aap
end
section
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.Biv Finset abk.Geometry.anM
open scoped Classical
variable{a w z p q t y:ℕ}
def nTB(c d:ℕ):=c+2*d
theorem uIf(hp:w≤p)(hq:q≤t):
  nT3 w z p nTB q t=m0U.tails w z (t-q):=by
 ext x
 obtain⟨i,c,d,s⟩:=x
 rw[nT4,m0U.a5g]
 unfold nTB
 constructor<;>intro h<;>omega
theorem uIc(w z t y:ℕ):
  ∑x∈m0U.tails w z t,fuR y x =
   ∑i∈range (m0U.length w z t),omitted (m0U.rem w z t-i) (y-t):=by
 simp_rw [←nTO]
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>m0U.bex w z t x) (fun y _=>⟨m0U.bound z t-y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,m0U.length,m0U.rem] at hij
   rw[m0U.bex,m0U.a5g]
   unfold m0U.rem
   dsimp only
   have hz:=m0U.m0V z t
   have ht:=m0U.m0W z t
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[m0U.a5g] at h
   simp only[mem_sigma,mem_range,m0U.length,m0U.rem]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=m0U.le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,m0U.length] at hij
   change (⟨m0U.bound z t-(m0U.bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show m0U.bound z t-(m0U.bound z t-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[m0U.a5g] at h
   simp only[m0U.bex,m0U.rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=m0U.le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,m0U.length] at hij
   unfold fuR m0U.bex
   dsimp only
   have ht:=m0U.m0W z t
   omega
def uIa(w z q t y:ℕ):=
 if q≤t then
  let m:=m0U.rem w z (t-q)
  let n:=m0U.length w z (t-q)
  nTD (m+1-n) (m+1) (y-(t-q))
 else 0
theorem uIb(hp:w≤p):
  ∑x∈nT3 w z p nTB q t,fuR y x=uIa w z q t y:=by
 unfold uIa
 split
 · rename_i hq
   rw[uIf hp hq,uIc]
   let m:=m0U.rem w z (t-q)
   let n:=m0U.length w z (t-q)
   let yy:=y-(t-q)
   change ∑i∈range n,omitted (m-i) yy=nTD (m+1-n) (m+1) yy
   have hn:n≤m+1:=by unfold n m m0U.length m0U.rem;omega
   rw[←nTH (m+1-n) (m+1) yy (by omega),sum_Ico_eq_sum_range]
   rw[show m+1-(m+1-n)=n by omega]
   rw[←sum_range_reflect (fun i=>omitted (m-i) yy) n]
   refine sum_congr rfl fun i hi=> ?_
   rw[show m-(n-1-i)=m+1-n+i by have:=mem_range.mp hi;omega]
 · rename_i hq
   apply sum_eq_zero
   rintro ⟨j,c,d,s⟩ hx
   rw[nT4] at hx
   omega
theorem uId(ha:w≤a)(hy:y≤a-w)(hp:w≤p):
  (row ⟨a,w,z,p,a+w-y⟩ aab.ben q t).card =
   (if q≤t then m0U.vol a w z (t-q) else 0)-uIa w z q t y:=by
 have hmark (i j c d:ℕ):Finsupp.weight aab.ben (vec i j c d)=nTB c d:=by
  change aab.bep (vec i j c d)=_
  rw[aab.ber]
  rfl
 rw[nT2 ha hy hmark,uIb hp]
 have hb:m5p a w z p aab.ben q t=jX6.fwc a w z q t:=by
  ext x
  rw[m5p,jX6.fwc,mem_filter,mem_filter,bgQ.inside,entry]
  constructor
  · rintro ⟨⟨ha,hw,hz,_⟩,ht⟩
    exact⟨⟨ha,hw,hz⟩,ht⟩
  · rintro ⟨⟨ha,hw,hz⟩,ht⟩
    refine⟨⟨ha,hw,hz,?_⟩,ht⟩
    rw[ad8] at hw
    omega
 rw[hb,m0U.a5f]
 split
 · rw[m0U.volume ha]
 · rfl
end aaa.hNr
end
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.aab Finset Module MvPolynomial abk.Geometry abk.agR
open aeP Raw aae
open aaa.aap
open scoped Classical
local notation "Coord" => Fin 4
variable{a w z p l d c b g Ycap t i x χ:ℕ}{xs:List Node}
def uH7(a w z b g Ycap t:ℕ):=
 (m0U.plain a w z t-uIa w z 0 t Ycap)-
  ((if 3≤t then m0U.plain (a-b) (w-6) (z-1) (t-3) else 0)-
   uIa (w-6) (z-1) 3 t (Ycap+g-6))
theorem nTN(a w z p L:ℕ)(ω:Coord→ℕ)(q t:ℕ):
  row ⟨a,w,z,p,L⟩ ω q t=row ⟨a,w,z,p,min L (a+w)⟩ ω q t:=by
 ext x
 simp only[row,hM8.cells,adH.tiles,mem_filter]
 constructor
 · rintro ⟨⟨hx,hL⟩,hr⟩
   refine⟨⟨hx,le_min hL ?_⟩,hr⟩
   obtain⟨ha,hw,_,_⟩:=bgQ.inside.mp hx
   rw[adH.aei,ad8] at *
   omega
 · rintro ⟨⟨hx,hL⟩,hr⟩
   exact⟨⟨hx,hL.trans (min_le_left ..)⟩,hr⟩
theorem uH8{E:Type} [Field E]{H:MvPolynomial Coord E}
  (ha:w≤a)(hY:Ycap≤a-w)(hb:b≤a)(hw:6≤w)
  (hr:w-6≤a-b)(hY':Ycap+g-6≤(a-b)-(w-6))(hg:g≤6)
  (hdg:H.totalDegree=b)(k5r:idx H=6)(hZ:bgm.bgp H=1)
  (hP:adH.aeA H≤6)(hS:adH.aTw H=b+g)(hT:bet H=3):
  increment ⟨a,w,z,w,a+w-Ycap⟩ (hM8.residual ⟨a,w,z,w,a+w-Ycap⟩ H)
   aab.ben (bet H) t=uH7 a w z b g Ycap t:=by
 have hmin:min (a+w-Ycap-(b+g)) ((a-b)+(w-6))=(a-b)+(w-6)-(Ycap+g-6):=by omega
 unfold increment uH7 hM8.residual
 simp only[hdg,k5r,hZ,hS,hT]
 rw[nTN (a-b) (w-6) (z-1) (w-adH.aeA H) (a+w-Ycap-(b+g)),hmin]
 rw[uId ha hY le_rfl,uId hr hY' (Nat.sub_le_sub_left hP _)]
 simp only[if_pos (Nat.zero_le _),Nat.sub_zero,m0U.j90 ha,m0U.j90 hr]
theorem uH9(i x:ℕ)(xs:List Node)(a w z b g Ycap:ℕ):
  fRG (uH7 a w z b g Ycap) w 5 9 0 i x xs =
  fRG (uH7 a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs:=by
 rw[fRH _ (by decide) (Nat.zero_le _),fRH _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+m0U.bound z t+1-2*t=0:=by have hb:=m0U.m0V z t;omega
 have hz:m0U.plain a w z t=0:=by
  simp only[m0U.plain,m0U.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 simp only[uH7,hz,Nat.zero_sub,zero_mul]
structure uH2(χ b a w z Ycap g l e c:ℕ) extends Affine.Basics (Affine.jX6.aQ9 χ) b 6 a w l e where
 h4G:b≤a
 nT7:6≤w
 nTt:Ycap≤a-w
 nTs:Ycap+g-6≤(a-b)-(w-6)
 abd:∃P:ℕ,bmw b 6 a w P∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),uH7 a w z b g Ycap t*r t)≤c ∧
  ∀t≤w,Affine.jX6.bmx χ b 6 P 0 l e t (r t)
theorem uH6(h:Affine.jX6.jYp χ b 6 a w l d p i x xs=true)
  (hb:b≤a)(hw:6≤w)(hy:Ycap≤a-w)(hr:Ycap+g-6≤(a-b)-(w-6))
  (hc:fRG (uH7 a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c):
  uH2 χ b a w z Ycap g l d c:=by
 obtain⟨ha,hp,hx⟩:=Affine.jX6.jYq h
 refine⟨ha,hb,hw,hy,hr,p,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←uH9,fRH _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
   exact hc
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=Affine.jX6.jYo ha.positive hk hx
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end aaa.hNr
end
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{χ:ℕ}
variable{L₀ L₁ t₀ δ Ycap₀₀ Ycap₀₁ X₀:ℕ}
open aab
variable{g g₀ g₁ Ycap:ℕ}
def uH4(b u a w z q₀ t₀ r₀ l d c χ Ycap g L h:ℕ):=
 ∃L₀ m e δ ξ,L₀≤a+w-Ycap∧d+5*ξ≤e ∧
  (ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
  allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ (b+g) m e δ c
def uH3(b u a w z q₀ t₀ r₀ l d c χ Ycap i j g:ℕ):=
 ∀h L,h≤890→(131071+h)*b≤L→i≤L→ L<j →
  uH4 b u a w z q₀ t₀ r₀ l d c χ Ycap g L h
theorem atH.uIe(x:atH)(htrim:Ycap≤x.trim)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c χ g g i=true)
  (hh:h≤890)(hl:i≤L)(hr:L≤x.top)(hd:(131071+h)*b≤L):
  uH4 b u a w z q₀ t₀ r₀ l d c χ Ycap g L h:=by
 rcases x with ⟨m,e,j,δ,Ycap₀,M,V,C,B,R,Z₁⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨a+w-Ycap₀,m,e,δ+(890-h)*Z₁,R,Nat.sub_le_sub_left htrim _,he,hopt,uFd ha hr hh,
  uET hm hr hh,hL,hL₀,hL₁,hw,
  by exact(uFa (δ:=δ) (R:=Z₁) ha hi hj (nux.bke hM hN hF hG h₀)
   (nux.bke hM hN hF hG h₁) (nux.bke hM hN hF hG h₂)
   (nux.bke hM hN hF hG h₃) hh hl hr hd)⟩
variable{i':ℕ}
theorem uH5{xs:List atH}
  (hx:pack b u a w z q₀ t₀ r₀ l d c χ g g j i xs=true)
  (hy:xs.all (fun x=>decide (Ycap≤x.trim))=true):
  uH3 b u a w z q₀ t₀ r₀ l d c χ Ycap i j g:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L hh hd hl hr
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  rw[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hy
  intro h L hh hd hl hr
  by_cases he:L≤x.top
  · exact x.uIe hy.1 hx.1 hh hl he hd
  exact ih hx.2 hy.2 h L hh hd (by omega) hr
theorem uH3.join
  (h₀:uH3 b u a w z q₀ t₀ r₀ l d c χ Ycap i j g)
  (h₁:uH3 b u a w z q₀ t₀ r₀ l d c χ Ycap j i' g):
  uH3 b u a w z q₀ t₀ r₀ l d c χ Ycap i i' g:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with hj | hj
 · exact h₀ h L hh hd hl hj
 · exact h₁ h L hh hd hj hr
end aaa.adH.Tilt
end
end
section
noncomputable section
namespace aaa.hNr
open adI Biv Finset abk.Geometry.anM abk.Geometry MvPolynomial
open scoped Classical
variable{a w z p q t y:ℕ}
def nTV(w z p t:ℕ):=(m0U.tails w z t).filter (fun x=>x.2.1+x.2.2.1≤p)
def nTR(w z p t:ℕ):=
 min (m0U.length w z t) (p+m0U.bound z t+1-t)
theorem nTW{b c d s:ℕ}:
  (b,c,d,s)∈nTV w z p t↔b+2*c+3*d+s=w∧d≤z∧c+2*d=t∧c+d≤p:=by
 rw[nTV,mem_filter,m0U.a5g]
 simp only[and_assoc]
theorem nT5(hq:q≤t):
  nT3 w z p nTB q t=nTV w z p (t-q):=by
 ext x
 obtain⟨i,c,d,s⟩:=x
 rw[nT4,nTW]
 unfold nTB
 constructor<;>intro h<;>omega
theorem nT6(f:Cell→ℕ):
  ∑x∈nTV w z p t,f x =
   ∑i∈range (nTR w z p t),
    ∑j∈range (m0U.rem w z t-i+1),f (m0U.bex w z t ⟨i,j⟩):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>m0U.bex w z t x)
  (fun y _=>⟨m0U.bound z t-y.2.2.1,y.1⟩) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,nTR,m0U.length,m0U.rem] at hij
   rw[m0U.bex,nTW]
   unfold m0U.rem
   dsimp only
   have hz:=m0U.m0V z t
   have ht:=m0U.m0W z t
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[nTW] at h
   simp only[mem_sigma,mem_range,nTR,m0U.length,m0U.rem]
   obtain⟨h₀,h₁,h₂,hp⟩:=h
   have h₃:=m0U.le_bound h₁ (by omega:2*d≤t)
   omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,nTR,m0U.length] at hij
   change (⟨m0U.bound z t-(m0U.bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show m0U.bound z t-(m0U.bound z t-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[nTW] at h
   simp only[m0U.bex,m0U.rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂,_⟩:=h
   have h₃:=m0U.le_bound h₁ (by omega:2*d≤t)
   omega
 · intros
   rfl
def nTS(w z p q t y:ℕ):=
 if q≤t then
  let m:=m0U.rem w z (t-q)
  let n:=nTR w z p (t-q)
  nTD (m+1-n) (m+1) (y-(t-q))
 else 0
theorem nTX:
  ∑x∈nT3 w z p nTB q t,fuR y x=nTS w z p q t y:=by
 unfold nTS
 split
 · rename_i hq
   rw[nT5 hq,nT6]
   let m:=m0U.rem w z (t-q)
   let n:=nTR w z p (t-q)
   let yy:=y-(t-q)
   have hn:n≤m+1:=by unfold n m nTR m0U.length m0U.rem;omega
   have hn':n≤m0U.length w z (t-q):=min_le_left ..
   have hinner (i:ℕ) (hi:i∈range n):
     (∑j∈range (m-i+1),
      fuR y (m0U.bex w z (t-q) ⟨i,j⟩))= omitted (m-i) yy:=by
    have hi':=mem_range.mp hi
    rw[←nTO]
    refine sum_congr rfl fun j hj=> ?_
    unfold fuR m0U.bex
    dsimp only
    have ht:=m0U.m0W z (t-q)
    change y-((t-q-2*(m0U.bound z (t-q)-i))+2*(m0U.bound z (t-q)-i)+(m-i-j))=_
    unfold yy
    omega
   change (∑i∈range n,∑j∈range (m-i+1),
    fuR y (m0U.bex w z (t-q) ⟨i,j⟩))=_
   rw[sum_congr rfl hinner,←nTH (m+1-n) (m+1) yy (by omega),
    sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
    ←sum_range_reflect (fun i=>omitted (m-i) yy) n]
   refine sum_congr rfl fun i hi=> ?_
   rw[show m-(n-1-i)=m+1-n+i by have:=mem_range.mp hi;omega]
 · rename_i hq
   apply sum_eq_zero
   rintro ⟨j,c,d,s⟩ hx
   rw[nT4] at hx
   omega
def nTT(a w z p t:ℕ):=
 let m:=m0U.rem w z t
 let n:=nTR w z p t
 let h:=2*(a-m0U.cut z t)+2
 n*(6*(m+1)*(h-m)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem nTZ(ha:w≤a):
  ∑x∈nTV w z p t,(a+1-atb x)=nTT a w z p t:=by
 rw[nT6]
 have hm (i:ℕ) (hi:i∈range (nTR w z p t)):
   (∑j∈range (m0U.rem w z t-i+1),
    (a+1-atb (m0U.bex w z t ⟨i,j⟩))) =
   ∑j∈range (m0U.rem w z t-i+1),(a+1-(j+m0U.cut z t+i)):=by
  refine sum_congr rfl fun j hj=> ?_
  have hb:=m0U.m0W z t
  have hp:=(mem_range.mp hi).trans_le (min_le_left .. : nTR w z p t≤m0U.length w z t)
  unfold atb m0U.bex m0U.cut
  dsimp only
  unfold m0U.length at hp
  omega
 rw[sum_congr rfl hm]
 let m:=m0U.rem w z t
 let n:=nTR w z p t
 let h:=2*(a-m0U.cut z t)+2
 have hbound:n≤m0U.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=m0U.m0W z t
  unfold h m m0U.rem m0U.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-m0U.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:m0U.bew m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold m0U.bew L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=m0U.families ha hbound
 rw[hh,he] at hEq
 let B:= ∑i∈range n,∑j∈range (m-i+1),(a+1-(j+m0U.cut z t+i))
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hpos:(0:ℤ)≤12*B:=by positivity
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,hpos])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change B=n*(L-R)/12
 rw[Nat.mul_sub,←hout]
 omega
theorem m5q(ha:w≤a):
  (m5p a w z p aab.ben q t).card =
   if q≤t then nTT a w z p (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq,←nTZ ha]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧aab.bep x+q=t then 1 else 0
   have he:m5p a w z p aab.ben q t =
     (adI.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧aab.bep x+q=t):=by
    ext x
    simp only[m5p,mem_filter,bgQ.inside,entry,ad8]
    change (x.degree≤a∧x 1+2*(x 2)+3*(x 3)≤w∧x 3≤z∧x 2+x 3≤p) ∧
     aab.bep x+q=t↔_
    constructor<;>intro h<;>omega
   rw[he,card_filter]
   simp only[nTV,m0U.tails,←Finset.filter_filter,sum_filter]
   change ∑x∈adI.entries a w w,f x=_
   refine aG8 a w _ _ fun b c d s _=> ?_
   simp_rw [f,aab.ber]
   change ∑_∈range (a+1-(b+c+d)),(if d≤z∧c+d≤p∧c+2*d+q=t then 1 else 0)=_
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega),and_left_comm,and_assoc,and_comm]
   by_cases hz:d≤z<;>by_cases hc:c+2*d=t-q<;>by_cases hp:c+d≤p<;>simp[hz,hc,hp,atb]
 · rw[ite_eq_right hq,card_eq_zero]
   refine eq_empty_of_forall_notMem fun x hx=>hq ?_
   unfold m5p at hx
   exact(mem_filter.mp hx).2 ▸ Nat.le_add_left _ _
theorem nT1(ha:w≤a)(hy:y≤a-w):
  (row ⟨a,w,z,p,a+w-y⟩ aab.ben q t).card =
   (if q≤t then nTT a w z p (t-q) else 0)-nTS w z p q t y:=by
 have hmark (i j c d:ℕ):Finsupp.weight aab.ben (vec i j c d)=nTB c d:=by
  change aab.bep (vec i j c d)=_
  rw[aab.ber]
  rfl
 rw[nT2 ha hy hmark,nTX,m5q ha]
def nTU(a w z p b r g Ycap t:ℕ):=
 (nTT a w z p t-nTS w z p 0 t Ycap)-
  ((if 3≤t then nTT (a-b) (w-6) (z-1) (p-r) (t-3) else 0)-
   nTS (w-6) (z-1) (p-r) 3 t (Ycap+g-6))
theorem nTY{E:Type} [Field E]{H:MvPolynomial (Fin 4) E}
  {b r g Ycap:ℕ}
  (ha:w≤a)(hY:Ycap≤a-w)(hb:b≤a)(hw:6≤w)
  (hr:w-6≤a-b)(hY':Ycap+g-6≤(a-b)-(w-6))(hg:g≤6)
  (hdg:H.totalDegree=b)(k5r:aae.idx H=6)(hZ:bgm.bgp H=1)
  (hP:adH.aeA H=r)(hS:adH.aTw H=b+g)(hT:aab.bet H=3):
  increment ⟨a,w,z,p,a+w-Ycap⟩ (hM8.residual ⟨a,w,z,p,a+w-Ycap⟩ H)
   aab.ben (aab.bet H) t=nTU a w z p b r g Ycap t:=by
 have hmin:min (a+w-Ycap-(b+g)) ((a-b)+(w-6))=(a-b)+(w-6)-(Ycap+g-6):=by omega
 unfold increment nTU hM8.residual
 simp only[hdg,k5r,hZ,hP,hS,hT]
 rw[nTN (a-b) (w-6) (z-1) (p-r) (a+w-Ycap-(b+g)),hmin]
 rw[nT1 ha hY,nT1 hr hY']
 simp only[if_pos (Nat.zero_le _),Nat.sub_zero]
open aap
theorem nTu(i x:ℕ)(xs:List Node)(a w z p b r g Ycap:ℕ):
  fRG (nTU a w z p b r g Ycap) w 5 9 0 i x xs =
  fRG (nTU a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs:=by
 rw[fRH _ Dp (Nat.zero_le _),fRH _ Dp (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+m0U.bound z t+1-2*t=0:=by have hz:=m0U.m0V z t;omega
 have hz:nTT a w z p t=0:=by
  simp only[nTT,nTR,m0U.length,h₀,Nat.min_zero,Nat.zero_min,
   Nat.zero_mul,Nat.zero_div]
 simp only[nTU,hz,Nat.zero_sub,zero_mul]
structure nTq(χ b a w z p r Ycap g l d c:ℕ)
  : Prop extends Affine.Basics (Affine.jX6.aQ9 χ) b 6 a w l d where
 h4G:b≤a
 nT7:6≤w
 nTt:Ycap≤a-w
 nTs:Ycap+g-6≤(a-b)-(w-6)
 abd:∃P,bmw b 6 a w P∧ ∃cost:ℕ→ℕ,
  (∑t∈range (w+1),nTU a w z p b r g Ycap t*cost t)≤c ∧
  ∀t≤w,Affine.jX6.bmx χ b 6 P 0 l d t (cost t)
theorem nTQ{χ b r Ycap g l d c P i x:ℕ}{xs:List Node}
  (h:Affine.jX6.jYp χ b 6 a w l d P i x xs=true)
  (hb:b≤a)(hw:6≤w)(hy:Ycap≤a-w)(hr:Ycap+g-6≤(a-b)-(w-6))
  (hc:fRG (nTU a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c):
  nTq χ b a w z p r Ycap g l d c:=by
 obtain⟨ha,hp,hx⟩:=Affine.jX6.jYq h
 refine⟨ha,hb,hw,hy,hr,P,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←nTu,fRH _ Dp (Nat.zero_le _),←range_eq_Ico] at hc
   exact hc
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=Affine.jX6.jYo ha.positive hk hx
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
theorem nTq.nT8{χ b a w z p r g g' l d c:ℕ}
  (h:nTq χ b a w z p r 0 g l d c)(hg:g≤6)(hg':g'≤6):
  nTq χ b a w z p r 0 g' l d c:=by
 obtain⟨P,hP,cost,hprice,hunit⟩:=h.abd
 have he (t:ℕ):nTU a w z p b r g' 0 t=nTU a w z p b r g 0 t:=by
  simp[nTU,Nat.sub_eq_zero_of_le hg,Nat.sub_eq_zero_of_le hg']
 refine⟨h.toBasics,h.h4G,h.nT7,h.nTt,?_,P,hP,cost,?_,hunit⟩
 · simp[Nat.sub_eq_zero_of_le hg']
 · simpa only[he] using hprice
end aaa.hNr
end
noncomputable section
namespace aaa.aap.hM9
section
open Finset
open aaa.hNr
open scoped Classical
section
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def table(a w z p t:ℕ):=
 ∑i∈range (nTR w z p t),∑j∈range (m0U.rem w z t-i+1),
  (a+1-(j+m0U.cut z t+i))
theorem nT0(ha:w≤a):nTT a w z p t=table a w z p t:=by
 let m:=m0U.rem w z t
 let n:=nTR w z p t
 let h:=2*(a-m0U.cut z t)+2
 have hbound:n≤ m0U.length w z t:=min_le_left ..
 have hz:m≤h:=by
  have hb:=m0U.m0W z t
  unfold h m m0U.rem m0U.cut
  omega
 let L:=6*(m+1)*(h-m)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-m0U.cut z t:ℕ)+2-(m:ℤ)= ↑(h-m):=by unfold h at *;omega
 have he:m0U.bew m (↑(h-m:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold m0U.bew L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 have hEq:=m0U.families ha hbound
 rw[hh,he] at hEq
 let B:=table a w z p t
 change 12*(B:ℤ)=(↑(n*L):ℤ)-↑(n*R) at hEq
 have hnon:n*R≤n*L:=by
  exact_mod_cast (show(↑(n*R):ℤ)≤↑(n*L) by linarith only[hEq,show(0:ℤ)≤12*B by positivity])
 rw[←Int.ofNat_sub hnon] at hEq
 have hout:12*B=n*L-n*R:=by exact_mod_cast hEq
 change n*(L-R)/12=B
 rw[Nat.mul_sub,←hout]
 omega
def nPV(a w z p q t:ℕ):=if q≤t then nTT a w z p (t-q) else 0
theorem shrink(ha:w≤a)(hb:b≤a)(hw:6≤w)(hres:w-6≤a-b)
  (hb₀:3≤b)(hz:1≤z)(hp:2≤r)(hr:r≤p):
  nPV (a-b) (w-6) (z-1) (p-r) 3 t≤nPV a w z p 0 t:=by
 by_cases ht:3≤t
 · simp only[nPV,if_pos ht,if_pos (Nat.zero_le _),Nat.sub_zero,nT0 ha,nT0 hres]
   have hbound:m0U.bound (z-1) (t-3)+1≤ m0U.bound z t ∧
     m0U.bound z t≤ m0U.bound (z-1) (t-3)+2:=by
    unfold m0U.bound;omega
   have hlen:nTR (w-6) (z-1) (p-r) (t-3)≤nTR w z p t:=by
    unfold nTR m0U.length;omega
   have hm:m0U.rem (w-6) (z-1) (t-3)≤ m0U.rem w z t:=by
    unfold m0U.rem;omega
   unfold table
   refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun i _=> ?_
   refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _=>Nat.zero_le _)) ?_
   refine sum_le_sum fun j _=> ?_
   unfold m0U.cut
   omega
 · simp[nPV,ht]
def whole(a w z p q t:ℕ):ℤ:=12*(nPV a w z p q t:ℤ)
def gate(w z p q i j:ℕ):Bool:=
 decide (j≤q∨q+(w+z)/2< i ∨
  (q≤ i∧j≤q+(w+z)/2+1 ∧
   (j≤q+2*z+1∨q+2*z< i) ∧
   (j≤q+p+1∨(q+p< i∧j≤q+(w-p)+1)∨q+(w-p)< i)))
theorem nTz{f g t:ℕ→ℕ}
  (hf:bhA n f)(hg:bhA n g)(ht:bhA n t):
  Cubic n (fun k=>m0U.bew (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*(a+1)*c+3*(a+1+c)+1
 let B:=6*((a+1)*d+b*c)+3*(b+d)
 let C:=6*b*d
 let U:= -3*(a+1+c)-3
 let V:= -3*(b+d)
 refine⟨A*e+U*e^2+2*e^3,
  A*x+B*e+2*e*x*U+V*e^2+6*e^2*x,
  B*x+C*e+U*x^2+2*e*x*V+6*e*x^2,C*x+V*x^2+2*x^3,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 unfold m0U.bew A B C U V
 ring
theorem phase(ha:w≤a)(hz:3*z≤w)(hp:2*p≤w)(he:w≤2*p+z)
  (hc:gate w z p q i j=true):Series (whole a w z p q) 2 i j:=by
 intro r hr
 let n:=many (j-i) 2 r
 let T:=fun k=>i+r+2*k-q
 have hT (k) (hk:k<n):i≤ i+r+2*k∧i+r+2*k<j:=by
  have hstep:=(adG (by decide:0<2) hr).mp hk
  omega
 rw[gate,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj,hf,hl⟩
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[whole,nPV,show ¬q≤ i+r+2*k by omega]
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   have he:nTR w z p (T k)=0:=by
    unfold nTR m0U.length m0U.bound T
    omega
   simp only[whole,nPV,if_pos (show q≤ i+r+2*k by omega),nTT]
   change 12*((nTR w z p (T k)*_/12:ℕ):ℤ)=0
   rw[he];simp
 have hu (k) (hk:k<n):
   2*T k≤w+m0U.bound z (T k)∧T k≤p+m0U.bound z (T k) ∧
   T k≤a∧m0U.bound z (T k)≤T k:=by
  have:=hT k hk
  unfold m0U.bound T
  omega
 have hlin:bhA n (fun k=>m0U.bound z (T k)):=by
  rcases hf with h|h
  · refine⟨↑((i+r-q)/2:ℕ),1,fun k hk=> ?_⟩
    have:=hT k hk
    unfold m0U.bound T
    try dsimp only
    omega
  · refine⟨z,0,fun k hk=> ?_⟩
    have:=hT k hk
    unfold m0U.bound T
    try dsimp only
    omega
 obtain⟨c,d,hlin⟩:=hlin
 have hrem:bhA n (fun k=>m0U.rem w z (T k)):=by
  refine⟨(w:ℤ)+c-2*(i+r-(q:ℤ)),d-4,fun k hk=> ?_⟩
  have:=hu k hk
  unfold m0U.rem
  rw[Nat.cast_sub this.1,Nat.cast_add,hlin k hk]
  unfold T
  rw[Nat.cast_mul,Nat.cast_sub (by omega:q≤ i+r+2*k)]
  push_cast
  ring
 have hht:bhA n (fun k=>2*(a-m0U.cut z (T k))+2-m0U.rem w z (T k)):=by
  refine⟨2*(a:ℤ)+2-w+c,d,fun k hk=> ?_⟩
  have hv:=hu k hk
  have eq:2*(a-m0U.cut z (T k))+2-m0U.rem w z (T k) =
    2*a+2-w+m0U.bound z (T k):=by
   unfold m0U.cut m0U.rem
   omega
  dsimp only
  rw[eq,Nat.cast_add,hlin k hk,Nat.cast_sub (by omega:w≤2*a+2)]
  push_cast
  ring
 have hn:bhA n (fun k=>nTR w z p (T k)):=by
  rcases hl with h|⟨h,h'⟩|h
  · refine⟨c+1,d,fun k hk=> ?_⟩
    have hv:=hT k hk
    have eq:nTR w z p (T k)=m0U.bound z (T k)+1:=by
     unfold nTR m0U.length T
     omega
    dsimp only
    rw[eq,Nat.cast_add,hlin k hk]
    push_cast
    ring
  · refine⟨p+c+1-(i+r-(q:ℤ)),d-2,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:nTR w z p (T k)=p+m0U.bound z (T k)+1-T k:=by
     unfold nTR m0U.length
     have hw:p<T k∧T k≤w-p:=by unfold T;omega
     omega
    dsimp only
    rw[eq,Nat.cast_sub (by omega:T k≤p+m0U.bound z (T k)+1),Nat.cast_add,Nat.cast_add,hlin k hk]
    unfold T
    rw[Nat.cast_sub (by omega:q≤ i+r+2*k)]
    push_cast
    ring
  · obtain⟨u,v,hrem'⟩:=hrem
    refine⟨u+1,v,fun k hk=> ?_⟩
    have hv:=hT k hk
    have hu':=hu k hk
    have eq:nTR w z p (T k)=m0U.rem w z (T k)+1:=by
     have hw:w-p<T k:=by unfold T;omega
     unfold nTR m0U.length m0U.rem
     omega
    dsimp only
    rw[eq,Nat.cast_add,hrem' k hk]
    push_cast
    ring
 refine(nTz hrem hht hn).congr ?_
 intro k hk
 have hv:=hu k hk
 have hh:=hT k hk
 have hlen:nTR w z p (T k)≤ m0U.length w z (T k):=min_le_left ..
 have he:=m0U.families ha hlen
 simp only[whole,nPV,if_pos (show q≤ i+r+2*k by omega),nT0 ha,table]
 change 12*((table a w z p (T k)):ℤ)=_
 refine he.trans ?_
 congr 1
 unfold m0U.rem m0U.cut
 omega
end
section
variable{a b c d e h i j k l m n p q r s t u v w x y z g:ℕ}
def edges(w z p q:ℕ):=[q,q+p+1,q+(w-p)+1,q+2*z+1,q+(w+z)/2+1]
def nTr(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::nTr x ys
def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>nTr x (sorted xs)
def aXv(a w z p b r:ℕ):bl7 where
 eval:=fun t=>whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t
 abb:=2
 valid:=fun i j=>gate w z p 0 i j && gate (w-6) (z-1) (p-r) 3 i j
 breaks:=sorted (edges w z p 0 ++ edges (w-6) (z-1) (p-r) 3)
def a7W(a w z p b r g:ℕ):=decide
  (w≤a∧b≤a∧6≤w∧w-6≤a-b∧3≤b∧1≤z∧2≤r∧r≤p∧g≤6 ∧
   3*z≤w∧2*p≤w∧w≤2*p+z∧3*(z-1)≤w-6∧2*(p-r)≤w-6∧w-6≤2*(p-r)+(z-1))
theorem sound(hl:a7W a w z p b r g=true):
  (aXv a w z p b r).Sound (fun t=>2*nTU a w z p b r g 0 t):=by
 rw[a7W,decide_eq_true_eq] at hl
 obtain⟨ha,hb,hw,hres,hb₀,hz,hp,hr,hg,h₁,h₂,h₃,h₄,h₅,h₆⟩:=hl
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   have hzero (w z p q t:ℕ):nTS w z p q t 0=0:=by
    simp[nTS,nTD,nTE]
   have le:=shrink (t:=t) ha hb hw hres hb₀ hz hp hr
   change whole a w z p 0 t-whole (a-b) (w-6) (z-1) (p-r) 3 t=_
   rw[nTU,hzero,Nat.zero_add,Nat.sub_eq_zero_of_le hg,hzero,Nat.sub_zero,Nat.sub_zero]
   have ht:nPV a w z p 0 t=nTT a w z p t:=by simp[nPV]
   rw[←ht]
   change _=6*((2*(nPV a w z p 0 t-nPV (a-b) (w-6) (z-1) (p-r) 3 t):ℕ):ℤ)
   rw[Nat.cast_mul,Nat.cast_sub le]
   unfold whole
   norm_num
   ring
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha h₁ h₂ h₃ hj.1).sub (phase hres h₄ h₅ h₆ hj.2)
def charge(P:bl7)(w s i x:ℕ):List Node→Option ℕ
 | []=>P.splitSum (w+1) x 0 1 s P.breaks
 | ⟨j,y⟩::xs=>
  if w<s then some 0 else
  let r:=max s (stop w 5 9 j)
  let d:=j-i
  let b:=y-x
  if i<j∧4*i≤3*s then
   bl7.add (P.splitSum r (4*((x:ℤ)*d-i*b)) (3*b) (4*d) s P.breaks)
    (charge P w r j y xs) else none
theorem aav{P:bl7}{f:ℕ→ℕ}{xs:List Node}
  (h:P.Sound (fun t=>2*f t))(hs:s≤w+1)
  (hc:charge P w s i x xs=some c):
  2*fRG f w 5 9 s i x xs≤c:=by
 induction xs generalizing s i x c with
 | nil=>
  rw[charge] at hc
  have hv:=bl7.bme h (by decide:0<1) hc (R:=fun _=>x) (by intros;simp)
  rw[sum_Ico_eq_sum_range] at hv
  rw[fRG,adI.loop_eq,mul_sum]
  simp_rw [←mul_assoc]
  exact hv
 | cons v xs ih=>
  obtain⟨j,y⟩:=v
  by_cases he:w<s
  · rw[fRH _ Dp hs]
    simp[show Ico s (w+1)=∅ by exact Ico_eq_empty_of_le (by omega)]
  rw[charge,if_neg he] at hc
  dsimp only at hc
  split at hc
  · rename_i ha
    obtain⟨m,n,hm,hn,rfl⟩:=bl7.add_some hc
    let r:=max s (stop w 5 9 j)
    have hu:r≤w+1:=max_le hs (min_le_left ..)
    rw[fRG,mul_add]
    refine add_le_add ?_ (ih hu hn)
    have H:0<4*(j-i):=by omega
    have bound:=bl7.bme h H hm
     (R:=fun k=>x+(9*k/12-i)*(y-x)/(j-i)) (by
      intro k hk
      rw[mem_Ico] at hk
      have h₀:i≤9*k/12:=by omega
      have h₁:4*(9*k/12-i)≤3*k-4*i:=by omega
      have h₂:=Nat.div_mul_le_self ((9*k/12-i)*(y-x)) (j-i)
      have h₃:4*((9*k/12-i)*(y-x)/(j-i))*(j-i)≤(3*k-4*i)*(y-x):=by
       rw[mul_assoc]
       exact(Nat.mul_le_mul_left 4 h₂).trans (by rw[←mul_assoc];exact Nat.mul_le_mul_right _ h₁)
      have h₄:=Int.ofNat_le.mpr h₃
      simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (show 4*i≤3*k by omega)] at h₄
      rw[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination h₄)
    rw[adI.loop_eq,mul_sum]
    rw[sum_Ico_eq_sum_range] at bound
    simp_rw [←mul_assoc]
    exact bound
  · contradiction
def biz(a w z p b r g i x c:ℕ)(xs:List Node):=
 a7W a w z p b r g &&
  ((charge (aXv a w z p b r) (min w ((w+z)/2)) 0 i x xs).any (fun n=>decide (n≤2*c)))
theorem amB{xs:List Node}(hc:biz a w z p b r g i x c xs=true):
  fRG (nTU a w z p b r g 0) (min w ((w+z)/2)) 5 9 0 i x xs≤c:=by
 rw[biz,Bool.and_eq_true] at hc
 obtain⟨h,he⟩:=hc
 cases hs:charge (aXv a w z p b r) (min w ((w+z)/2)) 0 i x xs with
 | none=>rw[hs] at he;contradiction
 | some n=>
  have hv:=aav (sound h) (Nat.zero_le _) hs
  rw[hs] at he
  have hn:n≤2*c:=of_decide_eq_true he
  omega
end
end
section
open aaa.hNr Finset
open scoped Classical
variable{a w t y z p q i j k r n:ℕ}
def nTP(w z t y i j:ℕ):ℕ:=
 y-t-(m0U.rem w z t-i-j)
def nTJ(a w z t y i j:ℕ):=
 a+1-(j+m0U.cut z t+i)-nTP w z t y i j
def nTK(a w z p t y:ℕ):=
 ∑i∈range (nTR w z p t),∑j∈range (m0U.rem w z t-i+1),
  nTJ a w z t y i j
theorem nTL(ha:w+y≤a)(ht:q≤t):
  nPV a w z p q t=nTK a w z p (t-q) y+nTS w z p q t y:=by
 let u:=t-q
 let n:=nTR w z p u
 let m:=m0U.rem w z u
 have hn:n≤ m+1:=by unfold n m nTR m0U.length m0U.rem;omega
 have hsum:(∑i∈range n,∑j∈range (m-i+1),nTP w z u y i j) =
   nTS w z p q t y:=by
  rw[nTS,if_pos ht]
  change (∑i∈range n,∑j∈range (m-i+1),(y-u-(m-i-j))) =
   nTD (m+1-n) (m+1) (y-u)
  simp_rw [nTO]
  rw[←nTH (m+1-n) (m+1) (y-u) (by omega),
   sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
   ←sum_range_reflect (fun i=>omitted (m-i) (y-u)) n]
  exact sum_congr rfl fun i hi=>by rw[show m-(n-1-i)=m+1-n+i by have:=mem_range.mp hi;omega]
 rw[nPV,if_pos ht,nT0 (by omega:w≤a),←hsum]
 change (∑i∈range n,∑j∈range (m-i+1),(a+1-(j+m0U.cut z u+i))) =
  (∑i∈range n,∑j∈range (m-i+1),nTJ a w z u y i j)+_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 have hi':=mem_range.mp hi
 have hj':=mem_range.mp hj
 have hb:=m0U.m0W z u
 unfold n nTR m0U.length at hi'
 unfold m m0U.rem at hj'
 unfold nTJ nTP m0U.cut
 omega
theorem nTM(ht:3≤t):
  nTK 1450138 581131 169013 262598 (t-3) 205514 ≤
   nTK 1450149 581137 169014 262600 t 205516:=by
 have hb:m0U.bound 169013 (t-3)+1≤ m0U.bound 169014 t ∧
   m0U.bound 169014 t≤ m0U.bound 169013 (t-3)+2:=by
  unfold m0U.bound;omega
 have hn:nTR 581131 169013 262598 (t-3)≤nTR 581137 169014 262600 t:=by
  unfold nTR m0U.length;omega
 have hm:m0U.rem 581131 169013 (t-3)≤ m0U.rem 581137 169014 t:=by
  unfold m0U.rem;omega
 unfold nTK
 refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _=>Nat.zero_le _)) ?_
 refine sum_le_sum fun i _=> ?_
 refine le_trans (sum_le_sum_of_subset_of_nonneg
  (range_mono (Nat.succ_le_succ (Nat.sub_le_sub_right hm i))) (fun _ _ _=>Nat.zero_le _)) ?_
 refine sum_le_sum fun j _=> ?_
 unfold nTJ nTP m0U.cut
 omega
def nTG(w z p q y t:ℕ):ℤ:=12*(nTS w z p q t y:ℤ)
theorem nTI(hy:2*y≤w)(hp:y≤p)(hz:y≤2*z)
  (ht:q≤t)(hu:t<q+y):
  nTG w z p q y t=6*((↑((t-q)/2:ℕ):ℤ)+1)*↑(y-(t-q):ℕ)*(↑(y-(t-q):ℕ)+1):=by
 let m:=m0U.rem w z (t-q)
 let u:=y-(t-q)
 let n:=(t-q)/2+1
 have hn:nTR w z p (t-q)=n:=by
  unfold nTR m0U.length m0U.bound n;omega
 have hm:u+n≤m+1:=by unfold n u m m0U.rem m0U.bound;omega
 have he:nTE (m+1) u=nTE (m+1-n) u+3*n*u*(u+1):=by
  unfold nTE
  rw[min_eq_right (by omega:u≤m+1),min_eq_right (by omega:u≤m+1-n)]
  dsimp only
  rw[show m+1-u=(m+1-n-u)+n by omega]
  ring
 rw[nTG,nTS,if_pos ht]
 change 12*(nTD (m+1-nTR w z p (t-q)) (m+1) u:ℤ)=_
 rw[hn,nTD,he,Nat.add_sub_cancel_left]
 have h:6∣3*n*u*(u+1):=by
  rcases Nat.even_or_odd u with ⟨k,hk⟩|⟨k,hk⟩<;>rw[hk]
  · exact⟨n*k*(k+k+1),by ring⟩
  · exact⟨n*(2*k+1)*(k+1),by ring⟩
 have hh:12*(3*n*u*(u+1)/6)=6*n*u*(u+1):=by
  calc
   _=2*(6*(3*n*u*(u+1)/6)):=by ring
   _=_:=by rw[Nat.mul_div_cancel' h];ring
 have hZ:=congrArg (fun x:ℕ=>(x:ℤ)) hh
 simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hZ
 unfold n at hZ
 rw[Nat.cast_add,Nat.cast_one] at hZ
 exact hZ
def nTC(q y i j:ℕ):=decide (j≤q∨q+y≤ i∨(q≤ i∧j≤q+y))
theorem nTF(hy:2*y≤w)(hp:y≤p)(hz:y≤2*z)
  (hc:nTC q y i j=true):Series (nTG w z p q y) 2 i j:=by
 intro r hr
 let n:=many (j-i) 2 r
 have hT (k) (hk:k<n):i≤ i+r+2*k∧i+r+2*k<j:=by
  have:=(adG (by decide:0<2) hr).mp hk
  omega
 rw[nTC,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[nTG,nTS,if_neg (show ¬q≤ i+r+2*k by omega)]
 · apply Cubic.zero
   intro k hk
   have:=hT k hk
   simp[nTG,nTS,if_pos (show q≤ i+r+2*k by omega),
    show y-(i+r+2*k-q)=0 by omega,nTD,nTE]
 let A:ℤ:= ↑((i+r-q)/2:ℕ)+1
 let B:ℤ:=(y:ℤ)+q-i-r
 refine⟨6*A*B*(B+1),6*(B*(B+1)-2*A*(2*B+1)),6*(4*A-2*(2*B+1)),24,fun k hk=> ?_⟩
 have:=hT k hk
 dsimp only
 rw[nTI hy hp hz (by omega:q≤ i+r+2*k) (by omega)]
 have ha:(↑((i+r+2*k-q)/2:ℕ):ℤ)+1=A+k:=by unfold A;omega
 have hb:(↑(y-(i+r+2*k-q):ℕ):ℤ)=B-2*k:=by unfold B;omega
 rw[ha,hb]
 ring
def kept(a w z p q y t:ℕ):=whole a w z p q t-nTG w z p q y t
def nTx:bl7 where
 eval:=fun t=>kept 1450149 581137 169014 262600 0 205516 t -
  kept 1450138 581131 169013 262598 3 205514 t
 abb:=2
 valid:=fun i j=>gate 581137 169014 262600 0 i j && gate 581131 169013 262598 3 i j &&
  nTC 0 205516 i j && nTC 3 205514 i j
 breaks:=sorted (edges 581137 169014 262600 0 ++ edges 581131 169013 262598 3 ++ [205516,205517])
theorem nTA(ha:w+y≤a)(ht:q≤t):
  kept a w z p q y t=12*(nTK a w z p (t-q) y:ℤ):=by
 rw[kept,whole,nTG,nTL ha ht,Nat.cast_add]
 ring
abbrev gV5:=nTU 1450149 581137 169014 262600 11 2 4 205516
theorem nTy:nTx.Sound (fun t=>2*gV5 t):=by
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   change kept 1450149 581137 169014 262600 0 205516 t -
    kept 1450138 581131 169013 262598 3 205514 t=6*((2*gV5 t:ℕ):ℤ)
   rw[nTA (by decide:581137+205516≤1450149) (Nat.zero_le t)]
   have hu:=nTL (z:=169014) (p:=262600) (by decide:581137+205516≤1450149) (Nat.zero_le t)
   rw[nPV,if_pos (Nat.zero_le t),Nat.sub_zero] at hu
   unfold gV5 nTU
   rw[hu,Nat.add_sub_cancel]
   by_cases ht:3≤t
   · have hv:=nTL (z:=169013) (p:=262598) (by decide:581131+205514≤1450138) ht
     rw[nPV,if_pos ht] at hv
     rw[nTA (by decide:581131+205514≤1450138) ht]
     change 12*(nTK 1450149 581137 169014 262600 t 205516:ℤ)-_ =
      6*((2*(nTK 1450149 581137 169014 262600 t 205516-
       ((if 3≤t then nTT 1450138 581131 169013 262598 (t-3) else 0)-
       nTS 581131 169013 262598 3 t 205514)):ℕ):ℤ)
     rw[if_pos ht,hv,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_sub (nTM ht)]
     push_cast
     ring
   · simp[kept,whole,nPV,nTG,nTS,ht]
     ring
 intro i j hj
 change (_ && _ && _ && _)=true at hj
 simp only[Bool.and_eq_true] at hj
 exact((phase (by decide:581137≤1450149) Dp Dp Dp hj.1.1.1).sub
  (nTF (by decide:2*205516≤581137) Dp Dp hj.1.2)).sub
  ((phase (by decide:581131≤1450138) Dp Dp Dp hj.1.1.2).sub
  (nTF (by decide:2*205514≤581131) Dp Dp hj.2))
def nTw(i x c:ℕ)(xs:List Node):=
 (charge nTx 375075 0 i x xs).any fun n=>decide (n≤2*c)
theorem nTv{i x c:ℕ}{xs:List Node}(hc:nTw i x c xs=true):
  fRG gV5 375075 5 9 0 i x xs≤c:=by
 unfold nTw at hc
 cases hs:charge nTx 375075 0 i x xs with
 | none=>rw[hs] at hc;contradiction
 | some n=>
  have hv:=aav nTy (Nat.zero_le _) hs
  rw[hs] at hc
  have hn:n≤2*c:=of_decide_eq_true hc
  omega
end
end aaa.aap.hM9
end
end
section
section OrdinaryGrid
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset adI Biv abk.Geometry.anM
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def nNu(a w q t:ℕ):ℤ:=
 if q≤t then
  let z:=t-q
  ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
 else 0
theorem nNv(ha:w≤a)(q t:ℕ):
  nNu a w q t=6*((aab.row a w q t).card:ℤ):=by
 rw[a5f,nNu]
 split
 · rw[tail_sum]
   have he (t:ℕ):
     2*(∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+arP t i))) =
      (w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
    rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),←mul_sum,a4Q,
     mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
   dsimp only
   rw[←he]
   push_cast
   ring
 simp
def nNr(w q i j:ℕ):=decide (j≤q∨q+w< i∨(q≤ i∧j≤q+w+1))
theorem nNs(ha:w≤a)(hc:nNr w q i j=true):
  Series (nNu a w q) 6 i j:=by
 intro r hr
 have aL8 (k:ℕ) (hk:k< many (j-i) 6 r):i+r+6*k<j:=by
  have:=(adG (by decide:0<6) hr).mp hk
  omega
 rw[nNr,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp[nNu,show ¬ q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[nNu,show q≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
 let z:=i+r-q
 let A:ℤ:= ↑(w+1-z)
 let B:ℤ:= ↑(num z)
 let C:ℤ:= ↑(2*a+1+z%2+num z-w)
 refine⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
 intro k hk
 have ht:=aL8 k hk
 have hz:i+r+6*k-q=z+6*k:=by unfold z;omega
 have hm:num (z+6*k)=num z+k:=by unfold num;omega
 have hw:(↑(w+1-(z+6*k)):ℤ)=A-6*k:=by unfold A z;omega
 have ht':(↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k:=by
  rw[hm]
  unfold C
  omega
 simp only[nNu,ite_eq_left (by omega:q≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
 rw[hm,Nat.cast_add]
 unfold B
 ring
theorem nNz(hb:b≤a)(hu:u≤w)(hq:q≤u)
  (h:∃c d:ℕ,2*c+3*d=q∧c+d≤b)(t:ℕ):
  (aab.row (a-b) (w-u) q t).card≤(aab.row a w 0 t).card:=by
 obtain⟨c,d,he,hd⟩:=h
 let y:Shape:=Finsupp.single 2 c+Finsupp.single 3 d
 refine card_le_card_of_injOn (fun x=>x+y) ?_ (fun x _ x' _ he=>add_right_cancel he)
 intro x hx
 change x∈aab.row (a-b) (w-u) q t at hx
 rw[aab.row,mem_filter,entry,ad8,adW,aab.aen] at hx
 change x+y∈aab.row a w 0 t
 rw[aab.row,mem_filter,entry,ad8,adW,aab.aen]
 simp only[y,Finsupp.add_apply,Finsupp.single_apply]
 norm_num at *
 omega
def f1D(a w b u q:ℕ):bl7 where
 eval:=fun t=>nNu a w 0 t-nNu (a-b) (w-u) q t
 abb:=6
 valid:=fun i j=>nNr w 0 i j && nNr (w-u) q i j
 breaks:=[q,w-u+q+1]
theorem f0l(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:q≤u)(h:∃c d:ℕ,2*c+3*d=q∧c+d≤b):
  (f1D a w b u q).Sound (aab.increment a w b u q):=by
 refine⟨by exact Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[f1D,nNv ha,nNv ht,aab.increment,
    Nat.cast_sub (nNz hb hu hq h t),mul_sub]
 intro i j hh
 simp only[f1D,Bool.and_eq_true] at hh ⊢
 exact(nNs ha hh.1).sub (nNs ht hh.2)
end aaa.aap
end
end OrdinaryGrid
section ScaledMarch
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
namespace bl7
variable{P:bl7}{g:ℕ→ℕ}{xs:List Node}
def aOe(P:bl7)(s t q d i x j y:ℕ):=
 let a:=min t (max s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 add (P.bma s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)
theorem threshold(hq:0<q)(hd:0<d):
  (i*d+q-1)/q≤k↔i≤q*k/d:=by
 rw[Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
  Nat.succ_mul,Nat.mul_comm k q]
 omega
theorem nNx(h:P.Sound g)(hs:s≤t)(hi:i<j)(hq:0<q)(hd:0<d)
  (hh:P.aOe s t q d i x j y=some c):
  (∑k∈Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s ((i*d+q-1)/q))
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (bme h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
 · refine le_trans (le_of_eq ?_) (bmb h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   have hh:¬i≤q*k/d:=by
    rw[←threshold hq hd]
    try dsimp only[a] at hk
    omega
   simp[show q*k/d-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤q*k/d:=by rw[←threshold hq hd];dsimp only[a] at hk;omega
 have hb:(↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(q*k/d-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
 have hc:(↑(q*k/d):ℤ)*d≤ ↑q*k:=by exact_mod_cast Nat.div_mul_le_self (q*k) d
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add,Nat.cast_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
 have h₂:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
 linear_combination h₁+h₂
def aDU(P:bl7)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>P.bma s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (stop w u q j)
  if i<j then add (P.aOe s r q (6*radius u) i x j y) (P.aDU w u q r j y xs) else none
theorem nNy(h:P.Sound g)(hs:s≤w+1)(hq:0<q)
  (hh:P.aDU w u q s i x xs=some c):
  (∑k∈Ico s (w+1),g k*bdr u q i x xs k)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[bdr,march]
  exact bmb h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[aDU] at hh
  split at hh
  · rename_i hi
    let r:=max s (stop w u q j)
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    have hd:0<6*radius u:=by unfold radius;split<;>decide
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (nNx h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      have ht':=(a5w (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only[r] at hk;omega)
      rw[bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    have ht':=mt (a5w (j:=j) (u:=u) hq hk.2).mpr (by dsimp only[r] at hk;omega)
    rw[bdr,march,ite_eq_right ht',bdr]
  contradiction
end bl7
end aaa.aap
end
end ScaledMarch
section OrdinaryBank
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{xs:List Node}
def nNt(a w b u q i x c:ℕ)(xs:List Node):=
 match (f1D a w b u q).aDU w u q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)
theorem nNw(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:0<q)(hq':q≤u)(he:∃c d:ℕ,2*c+3*d=q∧c+d≤b)
  (hok:nNt a w b u q i x c xs=true):
  fRG (count a w b u q) w u q 0 i x xs≤c:=by
 unfold nNt at hok
 split at hok
 · contradiction
 rename_i z hz
 rw[decide_eq_true_eq] at hok
 rw[fRH _ hq (Nat.zero_le _)]
 have hs:=bl7.nNy (f0l ha ht hb hu hq' he) (Nat.zero_le _) hq hz
 simp_rw [count_eq ha ht] at hs
 exact hs.trans hok
theorem fW8(hp:aa1 b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→nNt a w b u q i x c xs=true):
  Card b u a w l e c:=by
 have hp':=hp
 simp only[aa1,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine card hp ?_
 intro q hq hk
 refine nNw ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
end aaa.aap
end
end OrdinaryBank
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hNr.mW9
open adI Biv Finset abk.Geometry.anM abk.Geometry MvPolynomial aap
open scoped Classical
variable{a b w z p q t y i j n g l:ℕ}
def nQS(i:ℤ):=i*(i+1)*(i+2)
theorem nT9(v:ℕ):
  nQS (v:ℤ)-nQS (↑(v-1:ℕ):ℤ)=3*(v:ℤ)*(v+1):=by
 cases v<;>simp only[nQS,Nat.succ_sub_one]<;>push_cast<;>ring
theorem nUc(m v:ℕ)(hv:v≤ m+1):
  6*(↑(∑s∈range (m+1),(v-s)):ℤ)=nQS v-nQS (↑(v-1:ℕ):ℤ):=by
 rw[nT9]
 have h:=nUd m v
 rw[min_eq_right hv] at h
 have hs:=sum_range_reflect (fun i=>v-i) (m+1)
 simp only[Nat.add_sub_cancel] at hs
 rw[hs,show 2*v+1-v=v+1 by omega] at h
 have hh:=congrArg (Nat.cast:ℕ→ℤ) h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
 linear_combination 3*hh
theorem aAq(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑d∈range n,∑s∈range (m-d+1),(v-d-s)):ℤ) =
  nQS v-nQS (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,nUc _ _ (by omega),Nat.sub_sub]
  ring
def axis(c d:ℕ):=c+d
theorem adt(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:2*(t-q)≤w):
  6*(↑(∑x∈nT3 w z p axis q t,fuR y x):ℤ) =
   nQS (↑(y-(t-q):ℕ):ℤ)-nQS (↑(y-2*(t-q)-1:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈nT3 w z p axis q t,fuR y x) =
   ∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s):=by
  by_cases hm:r≤w-2*r
  · symm
    rw[sum_sigma']
    refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
     (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      rw[nT4]
      simp only[axis]
      unfold r at *
      omega
    · rintro ⟨b,c,d,s⟩ hx
      rw[nT4] at hx
      unfold axis at hx
      simp only[mem_sigma,mem_range,r]
      omega
    · rintro ⟨d,s⟩ _
      rfl
    · rintro ⟨b,c,d,s⟩ hx
      rw[nT4] at hx
      unfold axis at hx
      simp only[Prod.mk.injEq,true_and,and_true,r]
      omega
    · rintro ⟨d,s⟩ hx
      simp only[mem_sigma,mem_range] at hx
      dsimp only[fuR]
      omega
  let nn:=w-2*r+1
  have hx:(∑d∈range (r+1),∑s∈range (w-2*r-d+1),(y-r-d-s)) =
    ∑d∈range nn,∑s∈range (w-2*r-d+1),(y-r-d-s):=by
   symm
   apply sum_subset (range_mono (by unfold nn;omega))
   intro d hd hn
   simp only[mem_range,nn] at hd hn
   exact sum_eq_zero fun s _=>by omega
  rw[hx]
  symm
  rw[sum_sigma']
  refine sum_bij' (fun x _=>(w-2*r-x.1-x.2,r-x.1,x.1,x.2))
   (fun x _=>⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    rw[nT4]
    simp only[axis]
    unfold r at *
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw[nT4] at hx
    unfold axis at hx
    simp only[mem_sigma,mem_range,nn,r]
    omega
  · rintro ⟨d,s⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ hx
    rw[nT4] at hx
    unfold axis at hx
    simp only[Prod.mk.injEq,true_and,and_true,r]
    omega
  · rintro ⟨d,s⟩ hx
    simp only[mem_sigma,mem_range,nn] at hx
    dsimp only[fuR]
    omega
 rw[hs,aAq _ _ _ (by unfold r;omega),show y-r-(r+1)=y-2*(t-q)-1 by unfold r;omega]
def clear(a w y q t:ℕ):ℤ:=
 let r:=t-q
 if q≤t∧2*r≤w then
  aag.bew (w-2*r:ℕ) (a-r:ℕ) (min (w-2*r) r+1:ℕ) -
  nQS (↑(y-r:ℕ):ℤ)+nQS (↑(y-2*r-1:ℕ):ℤ) else 0
theorem kuq(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  clear a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ aag.tag q t).card:ℤ):=by
 have hmark (i j c d:ℕ):Finsupp.weight aag.tag (vec i j c d)=axis c d:=by
  rw[aag.aem]
  rfl
 have hb:m5p a w z p aag.tag q t=aag.fwc a w z p 2 (2*q) (2*t):=by
  ext x
  simp only[m5p,aag.fwc,mem_filter,aag.fR0,ite_true,aag.aem]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨h,by omega⟩
 have hl: ∑x∈nT3 w z p axis q t,fuR y x≤(m5p a w z p aag.tag q t).card:=by
  rw[←nUb ha hy hmark]
  exact card_le_card (filter_subset ..)
 rw[nT2 ha hy hmark,Nat.cast_sub hl,mul_sub]
 dsimp only[clear]
 split
 next hc=>
  have ce3:6*((m5p a w z p aag.tag q t).card:ℤ) =
    aag.bew (w-2*(t-q):ℕ) (a-(t-q):ℕ) (min (w-2*(t-q)) (t-q)+1:ℕ):=by
   rw[hb,aag.volume_eq ha (Or.inl rfl)]
   change bhD a w z p 2 (2*q) (2*t)=_
   rw[bhO ha (by omega) (by omega) (by omega) (by omega)]
   unfold aag.bhC
   rw[show 2*t-2*q=2*(t-q) by omega,show 2*(t-q)/2=t-q by omega,
    min_eq_right (by omega:t-q≤z)]
  rw[ce3,adt hz hp hY hc.1 hc.2]
  ring
 next hc=>
  have he:m5p a w z p aag.tag q t=∅ := by
   apply eq_empty_of_forall_notMem
   intro x hx
   simp only[m5p,mem_filter,bgQ.inside,ad8,aag.aem] at hx
   omega
  rw[he,card_empty] at hl ⊢
  rw[Nat.eq_zero_of_le_zero hl]
  simp
def aay(w y q i j:ℕ):=
 decide (j≤q∨2*(i-q)>w∨(q≤ i∧2*j≤2*q+w+2 ∧
   (3*j≤3*q+w+3∨w+3*q≤3*i) ∧
   (j≤q+y∨q+y≤ i)∧(2*j≤2*q+y+1∨y+2*q≤2*i+1)))
theorem nUa{f:ℕ→ℕ}(hf:bhA n f):
  Cubic n (fun k=>nQS (f k:ℤ)):=by
 have h:=hf.fits
 exact((h.mul (h.add (fixed 1))).mul (h.add (fixed 2))).cubic
theorem aAd(ha:w≤a)(hc:aay w y q i j=true):Series (clear a w y q) 1 i j:=by
 intro r hr
 obtain rfl:r=0:=by omega
 let n:=many (j-i) 1 0
 have aL8 (k:ℕ) (hk:k<n):i+k<j:=by
  have:=(adG (by decide:0<1) (by decide:0<1)).mp hk
  omega
 rw[aay,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨h₁,h₂,h₃,h₄,h₅⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp[clear,show ¬q≤ i+k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[clear,show ¬2*(i+k-q)≤w by omega]
 let f:=fun k=>i+k-q
 have hA:bhA n (fun k=>w-2*f k):=by
  refine⟨↑(w-2*(i-q)),-2,fun k hk=> ?_⟩
  have:=aL8 k hk
  dsimp only[f]
  omega
 have hB:bhA n (fun k=>a-f k):=by
  refine⟨↑(a-(i-q)),-1,fun k hk=> ?_⟩
  have:=aL8 k hk
  dsimp only[f]
  omega
 have hC:bhA n (fun k=>min (w-2*f k) (f k)+1):=by
  rcases h₃ with h₃|h₃
  · refine⟨↑(i-q+1),1,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
  · refine⟨↑(w-2*(i-q)+1),-2,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
 have hD:bhA n (fun k=>y-f k):=by
  rcases h₄ with h₄|h₄
  · refine⟨↑(y-(i-q)),-1,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have hE:bhA n (fun k=>y-2*f k-1):=by
  rcases h₅ with h₅|h₅
  · refine⟨↑(y-2*(i-q)-1),-2,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine((hA.integrate hB hC).sub ((nUa hD).sub (nUa hE))).congr fun k hk=> ?_
 have:=aL8 k hk
 simp only[clear,f,Nat.add_zero,one_mul,if_pos (by omega:q≤ i+k∧2*(i+k-q)≤w)]
 ring
def nTr(x:ℕ):List ℕ→ List ℕ
 | []=>[x]
 | y::ys=>if x≤y then x::y::ys else y::nTr x ys
def sorted:List ℕ→ List ℕ
 | []=>[]
 | x::xs=>nTr x (sorted xs)
def edges(w y q:ℕ):=[q,q+w/3+1,q+w/2+1,q+y,q+(y+1)/2]
def aXv(a w b y g:ℕ):bl7 where
 eval:=fun t=>clear a w y 0 t-clear (a-b) (w-6) (y+g-6) 2 t
 abb:=1
 valid:=fun i j=>aay w y 0 i j && aay (w-6) (y+g-6) 2 i j
 breaks:=sorted (edges w y 0 ++ edges (w-6) (y+g-6) 2)
theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hz':w-6≤z')(hp':w-6≤p')
  (h:∀t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ aag.tag 2 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ aag.tag 0 t).card):
  (aXv a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ aag.tag 2):=by
 refine⟨Nat.succ_pos 0,?_,?_⟩
 · intro t
   simp only[aXv,increment,Nat.cast_sub (h t),kuq ha hy hY hz hp,
    kuq ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(aAd ha hj.1).sub (aAd ha' hj.2)
end aaa.hNr.mW9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hNr
open adI adH aab MvPolynomial Finset Module aap
open aeP Raw aae abk.Geometry abk.agR
open scoped Classical
variable{a b w z p q r i j t l y g s L₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem mXj:
  afq φ l ⟨a,w,w,w,L₀⟩ aag.tag (t+1)≤aag.afr φ l a w w w 2 (2*t+1):=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aag.afD.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 apply aag.afB.mpr
 refine⟨ha,hw,(bgm.aem x).symm.le.trans hz,(aag.aem x).symm.le.trans hp,?_⟩
 rw[aag.aem] at ht
 rw[aag.fR0,if_pos rfl]
 omega
theorem mXg(x:Shape):Finsupp.weight aag.tag x≤ord x:=by
 rw[aag.aem,ad8]
 omega
namespace mW8
open aap.hM9
def hKM(a w z p:ℕ):=w≤a∧w≤2*min p (w/2)+min z (w/3)
instance:Decidable (hKM a w z p):=by unfold hKM;infer_instance
theorem raw(ha:w≤a)(hL:a+w≤L₀)(z p q t:ℕ):
  whole a w (min z (w/3)) (min p (w/2)) q t =
   12*((row ⟨a,w,z,p,L₀⟩ aab.ben q t).card:ℤ):=by
 have he:row ⟨a,w,z,p,L₀⟩ aab.ben q t =
   m5p a w (min z (w/3)) (min p (w/2)) aab.ben q t:=by
  ext x
  simp only[row,hM8.cells,adH.tiles,m5p,mem_filter,bgQ.inside,adH.aei,ad8]
  constructor
  · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
    exact⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
    exact⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
 rw[he,m5q ha]
 rfl
def aXv(a w z p b r:ℕ):bl7:=
 let Z₁:=min z (w/3)
 let P₁:=min p (w/2)
 let Z₂:=min (z-1) ((w-6)/3)
 let P₂:=min (p-r) ((w-6)/2)
 { eval:=fun t=>whole a w Z₁ P₁ 0 t-whole (a-b) (w-6) Z₂ P₂ 3 t
   abb:=2
   valid:=fun i j=>gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
   breaks:=sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }
theorem sound(ha:hKM a w z p)(hb:hKM (a-b) (w-6) (z-1) (p-r))
  (hs:a-b+(w-6)≤L₀)
  (h:∀t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ aab.ben 3 t).card ≤
   (row ⟨a,w,z,p,a+w⟩ aab.ben 0 t).card):
  (aXv a w z p b r).Sound
   (fun t=>2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ aab.ben 3 t):=by
 refine⟨by change 0<2;decide,?_,?_⟩
 · intro t
   dsimp only[aXv]
   rw[raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
   norm_num
   ring
 intro i j hj
 dsimp only[aXv] at hj
 rw[Bool.and_eq_true] at hj
 exact(phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)
theorem direct(ha:hKM a w z p)(hb:hKM (a-b) (w-6) (z-1) (p-r))
  (hw:6≤w)(hd:b≤a)(hg:g≤6)(hp:principal φ H)(hh:H≠0)
  (hf:hM8.hNa ⟨a,w,z,p,a+w⟩ H)
  (hdg:H.totalDegree=b)(k5r:idx H=6)(hZ:bgm.bgp H=1)
  (hP:adH.aeA H=r)(hS:adH.aTw H=b+g)(hT:aab.bet H=3):
  (aXv a w z p b r).Sound (fun t=>2*increment ⟨a,w,z,p,a+w⟩
   (hM8.residual ⟨a,w,z,p,a+w⟩ H) aab.ben (aab.bet H) t):=by
 have hm:=hNl (ω:=aab.ben) hp hh hf
 change ∀t,(row _ _ (aab.bet H) t).card≤_ at hm
 simp only[hM8.residual,hdg,k5r,hZ,hP,hS,hT] at hm ⊢
 exact sound ha hb (by omega) hm
end mW8
namespace mW9
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-6≤a-b)(hy':y+g-6≤a-b-(w-6))(hY':2*(y+g-6)≤w-6)
  (hw:6≤w)(hd:b≤a)(hg:6≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:hM8.hNa ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(k5r:idx H=6)(hZ:bgm.bgp H=1)
  (hP:adH.aeA H=2)(hS:adH.aTw H=b+g):
  (aXv a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (hM8.residual ⟨a,w,w,w,a+w-y⟩ H) aag.tag (adH.aeA H)):=by
 have hm:=hNl (ω:=aag.tag) hp hh hf
 change ∀t,(row _ _ (adH.aeA H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-6)-(y+g-6):=by omega
 simp only[hM8.residual,hdg,k5r,hZ,hP,hS,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm
end mW9
end aaa.hNr
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open afP
section
structure afZ(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 9
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem afZ.agB(h:afZ P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P₀ h.agl.prime
 have hD:φ (agF d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
variable{F₀ G₀:MvPolynomial Coord E}
open Plane
theorem agL(d:Derivation ℤ E E)(F G P:MvPolynomial Coord E):
  (aek d F G).differential d P=F*dr d 1 (after 3) P+G*pderiv 3 P:=by
 simp only[aek,aeH.differential,aeJ,one_mul,mul_add,mul_sum]
 have he (i:Coord):(if i=3 then G else F*after 3 i)*pderiv i P =
   F*(after 3 i*pderiv i P)+if i=3 then G*pderiv 3 P else 0:=by
  by_cases h:i=3
  · subst i;simp[after]
  simp[h,mul_assoc]
 simp only[he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
 ring
theorem Plane.adJ.normal(h:adJ d R F₀ G₀ s v₀):Normal d (aek d F₀ G₀):=by
 rw[Normal,agL]
 change _+G₀*pderiv 3 F₀=_
 rw[h.lower.silent Dp,mul_zero,add_zero]
 rfl
theorem Plane.adJ.invariant(h:adJ d R F₀ G₀ s v₀):
  Tangent ((aek d F₀ G₀).differential d) (Ideal.span {R}):=by
 apply Tangent.principal
 rw[agL,Ideal.mem_span_singleton]
 simpa only[add_comm,mul_comm] using h.adO
theorem Plane.adJ.parallel(h:adJ d R F₀ G₀ s v₀):
  Parallel d (Ideal.span {R}) (aek d F₀ G₀) (agF d R):=by
 intro P
 have he:(agF d R).differential d P =
   pderiv 3 R*Implicit.delta d (after 3) R 3 P:=by
  simp only[agF,Implicit.agt,Implicit.delta,aeH.differential,aeJ,mul_sum,mul_add,mul_assoc]
 rw[he,Implicit.agb,agL,Ideal.mem_span_singleton]
 apply dvd_trans h.adO
 refine⟨pderiv 3 R*pderiv 3 P,?_⟩
 change pderiv 3 R*pderiv 3 R*_-F₀*_=_
 ring
theorem Plane.adJ.afs(h:adJ d R F₀ G₀ s v₀){x:Coord→E}
  (ha:Aligned d x 3)(he:eval x R=0)(hn:eval x (pderiv 3 R)≠0)
  (hu:eval x (pderiv 3 (pderiv 3 R))≠0):(aek d F₀ G₀).Regular d x:=by
 have hv:eval x G₀=eval x F₀*d (x 3):=by
  have hh:=(ha.agj he hn).acz 3
  change eval x (pderiv 3 R*Implicit.W d (after 3) R 3 3) =
   eval x (pderiv 3 R*pderiv 3 R)*d (x 3) at hh
  rw[eval_mul,eval_mul,mul_assoc] at hh
  replace hh:=mul_left_cancel₀ hn hh
  rw[Implicit.W,if_pos rfl,show(after 3 3:MvPolynomial Coord E)=0 by simp[after],
   mul_zero,zero_sub,map_neg] at hh
  have hc:=h.adO
  obtain⟨P,hP⟩:=hc
  have hy:=congrArg (eval x) hP
  rw[eval_add,eval_mul,eval_mul,eval_mul,he,zero_mul] at hy
  apply mul_left_cancel₀ hn
  linear_combination hy+eval x F₀*hh
 have hw (i:Coord):eval x ((aek d F₀ G₀).v i)=eval x (aek d F₀ G₀).D*d (x i):=by
  simp only[aek]
  split
  · subst i;exact hv
  rename_i hi
  have hh:=ha.trimmed i hi
  rw[agi] at hh
  rw[eval_mul,hh]
 refine⟨h.regular _ he hn hu,?_,hw⟩
 have hy:(aek d F₀ G₀).differential d (aek d F₀ G₀).D =
   (aek d F₀ G₀).D*(aek d F₀ G₀).R:=h.normal
 have hy':=congrArg (eval x) hy
 rw[aeH.differential,agc d _ _ x hw,eval_mul] at hy'
 exact mul_left_cancel₀ (h.regular _ he hn hu) hy'.symm
theorem agz(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem afZ.agy(h:afZ D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*9*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply agz _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
theorem afY.agy(h:afY D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*7*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply agz _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
variable{steps extra agx:ℕ}
/-- Price the tangent degree at this row's actual weight. -/
structure afU(r:aeQ) (d b s agx extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.agK+extra)≤agx^2
 agE:r.wt d+steps≤(r.x-18836)*(r.agK+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*(r.wt d*s)≤ steps*43200
theorem afU.ags(h:afU r b.d b₀ s agx extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.agK+extra:ℕ):ℚ)/l)≤(agx:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
theorem agD(hr:r.Valid b.d)(hb:b₀≤17)(hs:s≤3*b₀-5)
  (hw:7732000000*(43200+b₀*s)≤agx^2*43200):
  ∃extra steps,afU r b.d b₀ s agx extra steps ∧
   65000≤r.agK+extra:=by
 let t:=b₀*s
 let a:=r.agK*t/43200+1
 let e:=max a (65000-r.agK)
 let x:=r.x-18836
 have hx:0<x:=by have:=hr.aay;unfold x;omega
 have hstep:r.agK*t≤a*43200:=by unfold a;omega
 have hcut:a*43200≤r.agK*t+43200:=by unfold a;omega
 have hc:=hr.aay.2.2.2.2.1
 have hlim:=hr.af7.2.2.1
 have hsize:t≤782:=(Nat.mul_le_mul hb (by omega:s≤46)).trans Dp
 have ha:a≤1365:=by
  have:=Nat.mul_le_mul hr.af6 hsize
  unfold a
  omega
 have hu:(r.c+1)*(r.agK+a)*43200≤7732000000*(43200+t):=by
  have h₀:=Nat.mul_le_mul_left (r.c+1) hcut
  have h₁:=Nat.mul_le_mul_right (43200+t) hlim.le
  nlinarith only[h₀,h₁,hc]
 have hru:=hr.af7.1.le
 rw[Nat.mul_comm r.agK] at hru
 refine⟨e,x*a,⟨?_,?_,?_,mul_pos hx (Nat.succ_pos _),?_⟩,by unfold e;omega⟩
 · apply Nat.le_of_mul_le_mul_right _ (by decide:0<43200)
   by_cases hh:65000≤r.agK+a
   · rw[show e=a by unfold e;omega]
     exact hu.trans hw
   rw[show r.agK+e=65000 by unfold e;omega]
   calc
    _≤117765*65000*43200:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _≤7732000000*43200:=by decide
    _≤7732000000*(43200+b₀*s):=Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _≤agx^2*43200:=hw
 · change r.wt b.d+x*a≤x*(r.agK+e)
   rw[Nat.mul_add x r.agK e]
   have hxa:x*a≤x*e:=Nat.mul_le_mul_left x (by unfold e;exact le_max_left ..)
   exact Nat.add_le_add hru hxa
 · have hmx:x≤37236:=(Nat.sub_le ..).trans hr.aay.2.2.1
   exact lt_of_le_of_lt (Nat.mul_le_mul hmx ha) Dp
 calc
  _≤b₀*(x*r.agK*s):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru)
  _=x*(r.agK*t):=by unfold t;ring
  _≤x*(a*43200):=Nat.mul_le_mul_left _ hstep
  _=x*a*43200:=by ring
theorem afQ.agA[CharP E 2130706433]
  (spec:afU r b.d b₀ s agx extra steps)
  (hh':adJ d R F₀ G₀ s v₀)(hmax':b₀≤17)
  (h:afQ B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.agK+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j₀ T 3 n)
  (hm:∀z∈T,(aek d F₀ G₀).Regular d (j₀ z))
  (ad3:65000≤r.agK+extra)
  (hs:af0 B₀ l s v₀)(h₁:(aek d F₀ G₀).Small B₀.S s)
  (h₂:(aek d F₀ G₀).Small B₀.T v₀)
  (hv:2≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(aek d F₀ G₀).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((aek d F₀ G₀).differential d) D∧(aek d F₀ G₀).check d b ι u n r.x∈D:=by
 let M₀:=aek d F₀ G₀
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18836<r.x:=by omega
 have he:=spec.agE
 generalize hδ:(18836:ℕ)=δ₁ at hw he
 have hc:=aeH.aga h₁ h₂ hm
 have hQ:af1 (M₀.differential d) D steps Q:=h.agJ hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  hh'.invariant
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤43200
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤43200:=by exact_mod_cast hF'.trans hl
   have ht':af2 B₀ s v₀ F 64800:=by
    constructor
    · rw[hs.first]
      exact(abo.acJ hh).mono (by omega)
    rw[hs.second]
    exact(agO (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.agJ ht' (t:=1) Dp (by omega)
    (fun z hz=>afF.mpr (h.agI z hz _ hF)) hc.afs hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤r.wt b.d*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  exact acP ht'
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*43200:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
theorem afR.afm[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 7)(hq':adJ d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7732000000*(43200+b₀*s)≤agx^2*43200):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((agx:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(agF d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.af3 hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.agv.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(aek d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(aek d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.afs (h.aeW z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(aek d F₀ G₀).afe hquick h.init h.constant h.unit h.char h.ae6
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by omega) (by omega) ?_
  simpa only[aeH.flow,aek,eval_X] using h.values
 obtain⟨extra,steps,spec,ad3⟩:=agD (b₀:=b₀) hr hmax hmax' hw
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((aek d F₀ G₀).differential d) P):
   (aek d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (agH d R) rfl h.char b ι _ hb' (by omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.agA spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' ad3 hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.agv (by omega) hsep haux
 have hI:afZ D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.agN,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.agy hι hb.deriv hb.char hr (by omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
theorem afR.afl[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hb:afT k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:aeU k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:af0 B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 6)(hq':adJ d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7732000000*(43200+b₀*s)≤agx^2*43200):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((agx:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(agF d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.af3 hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.agv.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(aek d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(aek d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.aay.2.2.2.1
 have hx:=hr.aay.2.2.1
 have ht':=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.afs (h.aeW z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(aek d F₀ G₀).afe hquick h.init h.constant h.unit h.char h.ae6
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by omega) (by omega) ?_
  simpa only[aeH.flow,aek,eval_X] using h.values
 obtain⟨extra,steps,spec,ad3⟩:=agD (b₀:=b₀) hr hmax hmax' hw
 refine aeR.mono ?_ (spec.ags (l:=6))
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 have hreg (z:K) (hz:z∈U):(agF d R).Regular d (j₀ z):=
  (h.aeW z (hu hz)).agj (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:afQ B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.agK+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (agq hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.aay;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((aek d F₀ G₀).differential d) P):
   (aek d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (agF d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (agH d R) rfl h.char b ι _ hb' (by omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.agA spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' ad3 hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.agv (by omega) hsep haux
 have hI:afY D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.agN,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.agy hι hb.deriv hb.char hr (by omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (af8 hD' hR hq hf hI.singular (Or.inr rfl))
end
end aaa
end
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.Affine
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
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
variable{σ:Scheme}
open Plane
structure Path(σ:Scheme) (φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (d₀:Derivation ℤ E E)(H:MvPolynomial Coord E)(b:ℕ):Prop where
 ae5:aeO φ H d₀ δ
 mult:Plane.Multiplicity φ δ (abb σ)
 aeN:σ.2=true→ ∃R V,adJ d₀ H R V
  (aaO σ.1.1 σ.1.2.1 σ.1.2.2 b) (abg σ.1.2.1 σ.1.2.2)
 low:8≤b
 high:b≤17
theorem ae2(hh:aag.aeA H=2):
  (middle H^2-pderiv 3 (pderiv 3 H)*acM H).degreeOf 2≤2:=by
 have hw:abo aag.tag 2 H:=Finset.sup_le_iff.mp hh.le
 obtain⟨ha,hb,hc⟩:=acL hw Dp
 have he:abo aag.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*acM H):=by
  rw[sq]
  exact(hb.mul hb).sub (ha.mul hc)
 apply degreeOf_le_iff.mpr
 intro ν hν
 have hh:=he ν hν
 rw[aag.aem] at hh
 omega
theorem choice(χ:ℕ)(hχ:χ<30){r₂:ℕ}(htop:aag.aeA H=r₂)(hh:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  (hlow:r₂=2→(χ=14∨χ=15∨χ=24)→ b=12→abo adH.slope 15 H)
  (hlow13:r₂=2→χ=24→ b=13→abo adH.slope 16 H):
  ∃(q m:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,r₂,if q=true∧r₂=2 then m else false),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,false,δ,hd,by simpa[abb,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.ae9 hd hsep
 have hw:abo Fin.val 6 H:=Finset.sup_le_iff.mp hh.index.le
 by_cases hr:r₂=2
 · rw[hr] at htop ⊢
   by_cases ht₀:(χ=14∨χ=15∨χ=24)∧b=12
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.edge hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht₀.2 (hlow hr ht₀.1 ht₀.2) (ae2 htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht₀.2] at hq
       rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht₀.2] at hq
     rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
   by_cases ht13:χ=24∧b=13
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.adY hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht13.2 (hlow13 hr ht13.1 ht13.2) (ae2 htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht13.2] at hq
       rw[ht13.1,ht13.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht13.2] at hq
     rw[ht13.1,ht13.2]<;>exact hq
   obtain⟨R,V,s,t,hq,hw'⟩:=hflow.quick hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) (ae2 htop)
   rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     simpa[aaO,abg,ht₀,ht13,max_eq_right (by omega:3≤3*b-5)] using hq
   refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[aaO,abg,ht₀,ht13,max_eq_right (by omega:3≤2*b-5)] using hq
 by_cases hp3:r₂=3∧12≤b
 · obtain⟨R,V,hq⟩:=hflow.cubic hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp3.2 (htop.trans hp3.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[aaO,abg,hp3.1,hp3.2,max_eq_right (by omega:3≤3*b-10)] using hq
 by_cases hp9:r₂=3∧9≤b
 · obtain⟨R,V,hq⟩:=hflow.adQ hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp9.2 (htop.trans hp9.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[aaO,abg,hp9.1,hp9.2,show ¬12≤b by omega,max_eq_right (by omega:3≤3*b-9)] using hq
 obtain⟨R,V,hq⟩:=hflow.aeN hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp)
 refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,hq.lower,?_,?_,hq.regular,hq.adO⟩,hl,hu⟩
 · simpa[aaO,hr,hp3,hp9,max_eq_right (by omega:3≤3*b-5)] using hq.first
 simpa[abg,hr] using hq.second
theorem afj{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (aaO χ r₂ m b) (abg r₂ m))
  (ht:60000000000000000≤I₀.card)(hr:aeU k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:adJ g.d H R V (aaO χ r₂ m b) (abg r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.aeS H I₀ J (fun _=>1) (((aaF (b*aaO χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117765/(6:ℚ)):=by
 have hl₀:2≤abg r₂ m:=by unfold abg;split_ifs<;>omega
 have hs₀:abg r₂ m≤aaO χ r₂ m b:=by unfold abg aaO;split_ifs<;>omega
 have hu₀:aaO χ r₂ m b≤3*b-5:=by unfold aaO;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈afE (J z) 1:=fun z hz=>by
  rw[afF,aeval_eq_eval];exact h.afN z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.afc h.inside
 have h₂':=hj.afl g.properties g.afn ht h.prime hr h.afN he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (aaG _ ((Nat.mul_le_mul hu (show aaO χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=aaH (b*aaO χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.afs (hj.aeW z hz) (h.afN z hz) (he z hz) (he₂ z hz)
 have hc':=(aek g.d R V).afe hquick hj.init hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.afn.aay
 have hc:aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.afn (by omega) (by omega) ?_
  simpa only[aeH.flow,aek,eval_X] using hj.values
 have hn:g.rate.c≤117765:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem ae7(hx:aaI u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)+aeP.discard b u₁≤budget σ b u₁:=by
 have h:720*(1000000*(fuel σ b u₁+18))+aaq.fee b u₁ b u₁≤720*budget σ b u₁:=by
  unfold fuel at *
  unfold aaI at hx
  split at hx<;>omega
 have h':720*(1000000*((fuel σ b u₁:ℚ)+18))+(aaq.fee b u₁ b u₁:ℚ)≤720*(budget σ b u₁:ℚ):=by
  exact_mod_cast h
 rw[ae4] at h'
 unfold aeP.discard
 linarith only[h']
theorem ae0(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)<(aeZ H J I₀).card ∧
  60000000000000000≤(aeZ H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(aeZ H J I₀).card):=by
 have hs:=h.singular g.toSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (aeZ H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((fuel σ b u₁:ℚ)+18)<(aeZ H J I₀).card:=by
  have hv:(budget σ b u₁:ℚ)<I₀.card:=by exact_mod_cast hn
  linarith only[hs,hc,ae7 hx,hv]
 refine⟨ht,?_⟩
 have h₁:1000000*(fuel σ b u₁+18)<(aeZ H J I₀).card:=by exact_mod_cast ht
 unfold aaI at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
theorem regular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (h₆:u₁=6)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (aaT σ b u₁) (height σ u₁) ∧
   aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((abh σ b u₁:ℚ)^2) (117765/6):=by
 have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
 have ht:=(ae0 h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=aay hp
 have had:0<height σ u₁∧height σ u₁<aaT σ b u₁:=by
  unfold height aaT
  have:=hp₂.low
  unfold abg aaO
  split_ifs<;>omega
 obtain⟨B,hB⟩:=afH had.1 had.2
 have hT:B.aeS H (aeZ H J I₀) J (fun _=>1)
   (((abh σ b u₁:ℚ)^2)/(6:ℚ)^2) (117765/(6:ℚ)):=by
  unfold height aaT at hB
  unfold abh aaT
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.aeN ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact afj (χ:=σ.1.1) hh g hB ht.1 hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine afI hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₆]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=afa (A₀:=((abh σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem afi(hx:Tile B₁ (aaT σ b u₁) (height σ u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ ((abh σ b u₁:ℚ)^2) a w=cost σ b u₁ a w:=by
 unfold ticket aaa.aeP.charge cost
 rw[hx.x,hx.y]
 unfold aae.mixed
 push_cast
 ring
theorem aft{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*abb σ*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.ae5
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (abb σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*abb σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[afi hB,afi hB] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem afu{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*abb σ*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<aa6 l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.ae5
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (abb σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*abb σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[afi hB,afi hB] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem afp{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (page:aad σ b u₁ a w z₀ p₀ r₂ l e c)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (aft hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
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
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (afu hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
theorem aeY(χ:ℕ)(hχ:χ<30)(hW:aab.width H=7)(hh:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  :∃(q:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,4,true),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,δ,hd,by simpa[abb,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.ae9 hd hsep
 have hw:abo Fin.val 7 H:=Finset.sup_le_iff.mp hh.index.le
 obtain⟨R,V,hq⟩:=hflow.aec hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hW hl (hu.trans Dp)
 refine⟨true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
 simpa[aaO,abg,max_eq_right (by omega:4≤3*b-5)] using hq
theorem afk{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (aaO χ r₂ m b) (abg r₂ m))
  (ht:90000000000000000≤I₀.card)(hr:aeU k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:adJ g.d H R V (aaO χ r₂ m b) (abg r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.aeS H I₀ J (fun _=>1) (((aaF (b*aaO χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117765/(6:ℚ)):=by
 have hl₀:2≤abg r₂ m:=by unfold abg;split_ifs<;>omega
 have hs₀:abg r₂ m≤aaO χ r₂ m b:=by unfold abg aaO;split_ifs<;>omega
 have hu₀:aaO χ r₂ m b≤3*b-5:=by unfold aaO;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈afE (J z) 1:=fun z hz=>by
  rw[afF,aeval_eq_eval];exact h.afN z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.afc h.inside
 have h₂':=hj.afm g.properties g.afn ht h.prime hr h.afN he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (aaG _ ((Nat.mul_le_mul hu (show aaO χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=aaH (b*aaO χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.afs (hj.aeW z hz) (h.afN z hz) (he z hz) (he₂ z hz)
 have hc':=(aek g.d R V).afe hquick hj.init hj.constant hj.unit hj.char hj.ae6
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.afn.aay
 have hc:aeR (B₁.aeX E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.afn (by omega) (by omega) ?_
  simpa only[aeH.flow,aek,eval_X] using hj.values
 have hn:g.rate.c≤117765:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem afo(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (h₇:u₁=7)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (aaT σ b u₁) (height σ u₁) ∧
   aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((abh σ b u₁:ℚ)^2) (117765/6):=by
 have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
 have ht:=(ae0 h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=aay hp
 have had:0<height σ u₁∧height σ u₁<aaT σ b u₁:=by
  unfold height aaT
  have:=hp₂.low
  unfold abg aaO
  split_ifs<;>omega
 obtain⟨B,hB⟩:=afH had.1 had.2
 have hT:B.aeS H (aeZ H J I₀) J (fun _=>1)
   (((abh σ b u₁:ℚ)^2)/(6:ℚ)^2) (117765/(6:ℚ)):=by
  unfold height aaT at hB
  unfold abh aaT
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.aeN ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact afk (χ:=σ.1.1) hh g hB (ht.2.resolve_left Dp) hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine afI hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₇]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=afa (A₀:=((abh σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem afv(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hW:aab.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*abb σ*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.ae5
 obtain⟨B,v,hB,hSet⟩:=afo hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (abb σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':aab.width H*n<6*abb σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[afi hB,afi hB] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem afw(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:aaI u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hW:aab.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*abb σ*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<aa6 l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.ae5
 obtain⟨B,v,hB,hSet⟩:=afo hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (abb σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':aab.width H*n<6*abb σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[afi hB,afi hB] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
end aaa.aap.Affine
end
end
end
