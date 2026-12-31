import ProximityPrize.SubmissionLower.CroppedDifference
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

noncomputable section
namespace Aster71.Swell
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset Clipped Biv Banner Contact
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
def volumeC(a w z q t:ℕ):=
 (if q≤t then vol a w (t-q) else 0) -
  (if q+3*(z+1)≤t then vol (a-(z+1)) (w-3*(z+1)) (t-(q+3*(z+1))) else 0)


def countC(a w z b u q t:ℕ):=
 volumeC a w z 0 t-volumeC (a-b) (w-u) (z-2) q t

def totalC(a w z b u q i x:ℕ)(xs:List Node):=
 Contact.loop (fun t=>countC a w z b u q t*bdr u q i x xs t) (w+1)


def fitsTest(a w z:ℕ):=
 decide (w≤a∧3*(z+1)≤w∧poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w)

theorem fits_sound(h:fitsTest a w z=true):Clipped.Fits a w z:=by
 rw[fitsTest,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2⟩

structure PageC(b u a w z l e c:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:Clipped.Fits a w z
 residual:Clipped.Fits (a-b) (w-u) (z-2)
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Suitable b u a w l e u t (r t)


end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
section
open Finset Clipped Biv Banner Contact
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}

section


def hotC(a w z:ℕ):=
 let n:=a+2*w
 let v:=w-3*(z+1)
 decide (2*w≤a∧3*(z+1)≤w ∧
  costFast a w n=n*massFast a w-1*degFast a w ∧
  costFast (a-z-1) v n=n*massFast (a-z-1) v-1*degFast (a-z-1) v)

theorem hotC_sound(h:hotC a w z=true):BalancedC a w z (a+2*w):=by
 simp only[hotC,decide_eq_true_eq] at h
 obtain⟨ha,hw,h₁,h₂⟩:=h
 exact⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩

def meterTestC(b u a w z m e δ:ℕ):=
 decide (u=6∧b≤a∧u≤w∧2≤z∧m≤a-b+2*(w-u)) &&
  hotC (a-b) (w-u) (z-2) &&
  Tests.check (Trim.testStep a w z b u m e δ) (b+u+1)


end

section

def GoodC(b u a w z l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z b u n h δ c<creditC l a w z b u n L h

theorem GoodC.linear(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodC b u a w z l m e δ c i i')(h₁:GoodC b u a w z l m e δ c k k'):
  GoodC b u a w z l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (mass (a-b) (w-u) (z-2))).add
  (OnLine.fixed p q (131071*degC a w z))).add (hh.right (derC a w z))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (poleC a w z))
 have hs:=(((((ht.right (mass a w z)).add (hj.right (mass (a-b) (w-u) (z-2)))).add
  (OnLine.fixed p q (131071*degC (a-b) (w-u) (z-2)))).add
  (hh.right (derC (a-b) (w-u) (z-2)))).scale (l+1)).add (hh.right (poleC (a-b) (w-u) (z-2)))
 exact hr.below.strict hs hp h₀ h₁

theorem GoodC.trapezoid(hs:allowed 131071 j m e)
  (hi:i=131071*b∨132051*b≤ i)(hj:max i (132051*b)≤j)
  (h₀:GoodC b u a w z l m e δ c i 0)(h₁:GoodC b u a w z l m e δ c (max i (132051*b)) 980)
  (h₂:GoodC b u a w z l m e δ c j 0)(h₃:GoodC b u a w z l m e δ c j 980)
  (hh:h≤980)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodC b u a w z l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) hh
 have hy:=allowed_page hs le_rfl hh
 have hA:=GoodC.linear hp (page_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj le_rfl) h₀ h₁
 have hB:=GoodC.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodC.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB

def cornerC(b u a w z l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*massC (a-b) (w-u) (z-2)+131071*fullC a w z+h*partC a w z+262144*δ+c)
  +h*extraC a w z <
  (l+1)*(n*massC a w z+L*massC (a-b) (w-u) (z-2)+131071*fullC (a-b) (w-u) (z-2)+
   h*partC (a-b) (w-u) (z-2))+h*extraC (a-b) (w-u) (z-2))


end

section

def Block.passesC(b u a w z l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨132051*b≤ i)∧max i (132051*b)≤j ∧
  e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
  cornerC b u a w z l m e δ c i 0 && cornerC b u a w z l m e δ c (max i (132051*b)) 980 &&
  cornerC b u a w z l m e δ c j 0 && cornerC b u a w z l m e δ c j 980 &&
  meterTestC b u a w z m e δ

def FundsC(b u a w z l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧Funded b u L h l a w z m e δ c


def PlanC(b u:ℕ):= ∃a w z l d c,PageC b u a w z l d c ∧
 ∀h L,h≤980→(131071+h)*b≤L→ L≤(b+u)*178305→FundsC b u a w z l d c L h

def CoverageC(b u a w z l d c i j:ℕ):=
 ∀h L,h≤980→(131071+h)*b≤L→i≤L→ L<j→FundsC b u a w z l d c L h

def packC(b u a w z l d c j:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.passesC b u a w z l d c i && packC b u a w z l d c j (x.top+1) xs


theorem CoverageC.join(h₀:CoverageC b u a w z l d c i j)(h₁:CoverageC b u a w z l d c j k):
  CoverageC b u a w z l d c i k:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with he|he
 · exact h₀ h L hh hd hl he
 exact h₁ h L hh hd he hr


end
end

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



end
end
end Aster71.Swell
end
