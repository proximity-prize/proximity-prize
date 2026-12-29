import ProximityPrize.SubmissionBinaryLower.G5Long4831
import ProximityPrize.SubmissionBinaryLower.G5LongBill
import ProximityPrize.SubmissionBinaryLower.E8TierPrices77
import ProximityPrize.SubmissionBinaryLower.Bill77Join
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
open ubQ
structure Charges where
 D:ℤ
 chi:ℤ
 ht:ℤ
 ht4:ℤ
 n:ℤ
 tw:ℤ
 u:ℤ
 y0:ℤ
 zc:ℤ
def siteOf (k:TerminalSiteKind) (w:TerminalPointNumbers) (c:Charges):Site where
 C:=w.crossPolynomial
 D:=c.D
 E:=match k with | .exception => 1 | _ => 0
 G:=w.secondNumerator
 H:=k.threeCredit
 K:=w.determinantRoot
 L:=w.shiftedLoss
 R:=w.firstDirection
 yVal:=w.initialSource
 a:=w.leading
 aa:=w.firstDenominator
 b:=match k with | .one => 1 | _ => 0
 bb:=w.secondDenominator
 chi:=c.chi
 d:=w.secondCoefficient
 e:=k.isNode
 f:=w.finalSource
 g:=w.firstNumerator
 h:=w.middle
 ht:=c.ht
 ht4:=c.ht4
 i:=k.lowAllowance
 j:=w.firstCoefficient
 m:=w.effectivePole
 n:=c.n
 tw:=c.tw
 u:=c.u
 y0:=c.y0
 zc:=c.zc
structure LocalRows (s : Site) : Prop where
 h0:(s.i>=0)
 h1:(s.b>=0)
 h2:(s.H>=0)
 h3:(s.E>=0)
 h4:(((s.i+s.H)+s.E)<=s.e)
 h5:(s.e<=1)
 h6:(s.a>=0)
 h7:(s.h>=(-s.i))
 h8:(s.g>=0)
 h9:(s.G>=0)
 h10:(s.aa>=0)
 h11:(s.bb>=0)
 h12:(s.yVal>=0)
 h13:(s.yVal<=1)
 h14:(s.f>=0)
 h15:(s.f<=1)
 h16:((s.a+s.h)=((2*s.j)+s.yVal))
 h17:(s.j=((2*s.d)+s.f))
 h18:(s.m>=0)
 h19:(s.m<=(2*(s.j+(2*s.g))))
 h20:(((2*((s.m+1)/2))-(2*s.i))<=(2*s.K))
 h21:(s.L<=((if (((2*s.m)-(s.j+(2*s.g)))<=0) then 0 else ((2*s.m)-(s.j+(2*s.g))):ℤ)+(2*s.i)))
 h22:((((s.j+(2*s.g))-s.m) < ((s.m+1)/2))->(((((s.j+(2*s.g))-s.m)-s.i)-s.a)=(2*s.R)))
 h23:(((min ((s.m+1)/2) ((s.j+(2*s.g))-s.m))-s.i)<=(s.a+(2*s.R)))
 h24:((s.G=0)\/(s.bb=0))
 h25:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))
 h26:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h27:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h29:(s.C>=0)
 h30:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))
 h32:((((s.g-s.i)-s.R)-(((if (((((s.j+(2*s.g))-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+(2*s.g))-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+(2*s.C)))
 h33:(s.j>=(-s.i))
 h34:((s.d+(2*s.C))>=0)
 h35:(s.L=((2*(s.G-s.R))-(s.j+(2*s.C))))
 h36:(((s.K=(s.a+(2*s.R)))/\(s.K<=(((s.j+s.g)+s.C)-(s.G-s.R))))\/(((s.a+(2*s.R))=(((s.j+s.g)+s.C)-(s.G-s.R)))/\((s.a+(2*s.R))<=s.K))\/((s.K=(((s.j+s.g)+s.C)-(s.G-s.R)))/\(s.K<=(s.a+(2*s.R)))))
 h37:((-(max (s.a+(3*s.i)) (max (((4*s.m)+(4*s.i))-s.e) ((((2*s.m)+s.a)+(2*s.i))-s.h))))<=(s.f-(4*(s.G-s.R))))
 h38:((s.m > 0)->((min (3*(s.e-s.i)) (min (((s.h+s.e)+(2*(s.e-s.i)))-(2*s.m)) (((s.a+(3*s.e))+s.f)-(4*(s.G-s.R)))))<=((s.a+(4*(s.e-s.i)))-(4*s.m))))
 h39:((s.H=1)->((s.m+4)<=(2*(s.j+(2*s.g)))))
 h64:((s.e=1)->(((((11*s.i)+s.a)+s.f)+(4*((2*s.K)-(s.G-s.R))))>=(s.b+(18*s.H))))
 h65:(((s.G=0)/\(s.f=1))->((s.i+s.H)=0))
theorem localRows {k:TerminalSiteKind} {w:TerminalPointNumbers}
 (p:TerminalPointRows k w) (c:Charges):LocalRows (siteOf k w c):=by
 constructor <;> dsimp only [siteOf]
 ·cases k <;> decide
 ·cases k <;> decide
 ·cases k <;> decide
 ·cases k <;> decide
 ·cases k <;> decide
 ·cases k <;> decide
 ·exact p.leading_nonneg
 ·exact p.middle_lower
 ·exact p.first_numerator_nonneg
 ·exact p.second_numerator_nonneg
 ·exact p.first_denominator_nonneg
 ·exact p.second_denominator_nonneg
 ·rcases p.first_source_simple with h|h <;> omega
 ·rcases p.first_source_simple with h|h <;> omega
 ·rcases p.second_source_simple with h|h <;> omega
 ·rcases p.second_source_simple with h|h <;> omega
 ·exact p.first_factor
 ·exact p.second_factor
 ·exact p.effective_pole_nonneg
 ·rw [<- p.wronskian]
  exact p.effective_pole_cap
 ·have h:=p.determinant_lower
  unfold TerminalPointNumbers.halfPole at h
  rw [p.det_eq] at h
  exact h
 ·have h:=p.shift_cap
  rw [p.wronskian] at h
  rw [max_comm,max_def] at h
  exact h
 ·rw [<- p.wronskian]
  exact p.polar_exact
 ·rw [<- p.wronskian]
  exact p.polar_lower
 ·exact p.coprime_second
 ·intro h
  exact ⟨p.originY h,p.originY1 h⟩
 ·intro h
  have e:k=.three:=by cases k <;> simp_all only [TerminalSiteKind.threeCredit,zero_ne_one]
  exact ⟨p.three_leading e,p.three_middle e⟩
 ·intro h
  apply p.high_leading
  cases k <;> simp [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit] at h ⊢
 ·exact p.cross_polynomial_nonneg
 ·have a:=p.cross_low
  have b:=p.cross_upper_first
  have c:=p.cross_upper_second
  omega
 ·have h:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at h
  rw [p.wronskian,p.umD] at h
  rw [max_comm,max_def] at h
  exact h
 ·exact p.uiX
 ·rw [<- p.umD]
  exact p.cross_nonneg
 ·rw [p.loss,p.phi_eq]
  omega
 ·have a:=p.polar_triangle
  have b:=p.root_triangle
  have c:=p.shift_triangle
  have d:=p.w_eq
  have e:=p.phi_eq
  have f:=p.polar_eq
  omega
 ·have h:=p.quartic_limit
  omega
 ·intro m
  have h:=p.quartic_first m
  omega
 ·intro h
  have e:k=.three:=by cases k <;> simp_all only [TerminalSiteKind.threeCredit,zero_ne_one]
  rw [<- p.wronskian]
  exact p.three_effective_pole_cap e
 ·intro h
  have r:=p.S_eq
  rw [p.det_eq] at r
  cases k with
  | exterior => exact False.elim ((by decide:(0:ℤ) ≠ 1) h)
  | high | exception =>
   have t:=p.high_resultant h (by simp)
   simp [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit]
   omega
  | three =>
   have t:=p.three_resultant rfl
   simp [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit]
   omega
  | one =>
   have t:=p.one_resultant rfl
   simp [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit]
   omega
  | zero =>
   have t:=p.zero_resultant rfl
   simp [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit]
   omega
 ·rintro ⟨a,b⟩
  by_cases hn:k.isNode=1
  ·have h:=p.originY1 hn
   rw [a,if_neg (by decide : ¬ (0:ℤ) < 0)] at h
   omega
  cases k <;> first | rfl | exact (hn rfl).elim
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
open Scalar77 BetaKernel.Table ube T60
set_option autoImplicit false
set_option maxRecDepth 14000
/-- Equality only on the coordinates read by Scalar77. The gate and joint
mass variables are separate integer witnesses. -/
structure Coordinates (x : Point) (q : ℕ → ℚ) (z : ℚ) : Prop where
 c1:(x.x1:ℚ)=q 1
 c4:(x.x4:ℚ)=q 4
 c5:(x.x5:ℚ)=q 5
 c6:(x.x6:ℚ)=q 6
 c7:(x.x7:ℚ)=q 7
 c8:(x.x8:ℚ)=q 8
 c9:(x.x9:ℚ)=q 9
 c10:(x.x10:ℚ)=q 10
 c11:(x.x11:ℚ)=q 11
 c12:(x.x12:ℚ)=q 12
 c13:(x.x13:ℚ)=q 13
 c14:(x.x14:ℚ)=q 14
 c15:(x.x15:ℚ)=q 15
 c16:(x.x16:ℚ)=q 16
 c17:(x.x17:ℚ)=q 17
 c18:(x.x18:ℚ)=q 18
 c19:(x.x19:ℚ)=q 19
 c20:(x.x20:ℚ)=q 20
 c22:(x.x22:ℚ)=q 22
 c24:(x.x24:ℚ)=q 24
 c25:(x.x25:ℚ)=q 25
 den:(x.z:ℚ)=z
def Cor77 (x:Point):Prop:=(-4)*x.x4+((-4)*x.x5+((-4)*x.x6+((-1)*x.x10+((-2)*x.x14+(2*x.x15+((-2)*x.x17+(x.x18+((-7)*x.x19))))))))<=-1048576
def ThinBound77 (x:Point):Prop:=
 (-2)*x.x4+((-2)*x.x5+((-2)*x.x6+(3*x.z+((-2)*x.x20+((-3)*x.x8+((-2)*x.x9+(4*x.x15+((-2)*x.x25))))))))<=0
def PlaneOrder77 (x:Point):Prop:=
 ((x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+(2*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0)\/(x.x8+(x.x9+((-2)*x.x15+((-2)*x.x17+(2*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0)\/(x.x15+(4*x.x16+((-2)*x.x17))<=0/\(-1)*x.x15+((-4)*x.x16+(2*x.x17))<=0/\x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+(2*x.x18))))<=0))
def FirstSplit77 (q:ℕ->ℚ):Prop:=q 11-q 13-q 1+7/2-q 12/2<=0
def FourthSites77 (q:ℕ->ℚ) (z j:ℚ):Prop:=
 ∃ mass:ℤ,(mass:ℚ)=j/\
 ∀ x:Point,Coordinates x q z->x.j=mass->DegreeRows q->FirstSplit77 q->
 ThinBound77 x/\
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site),uAE4_0Totals A v x/\∀ i ∈ A,Q40.Facts (v i)
def RiseCut77 (x:Point):Prop:=
 0<=(380)*(1048576+x.x18-x.x19)+(816)*(x.x4+x.x5)+(-328)*x.x6+(-112)*x.x5 +
  (40)*x.x7+(112)*x.x8+(-460)*x.x15+(604)*x.x19 +
  (-816)*x.x14+(132)*x.x10+(-516)*(1048576+x.x13-x.x11)+(-112)*x.z +
  (-316)*x.x17+(13)*(2*(x.x18-x.x19)+x.x15-2*x.x19)
def MiddleCut77 (x:Point):Prop:=
 0<=(282)*(1048576+x.x18-x.x19)+(1072)*(x.x4+x.x5)+(-1072)*x.x6+(-536)*x.x5 +
  (-368)*x.x15+(536)*x.x19+(-1072)*x.x14+(260)*x.x10 +
  (-544)*(1048576+x.x13-x.x11)+(-200)*x.x17
def Tax64Cut77 (x:Point):Prop:=
 0<=(722)*(1048576+x.x18-x.x19)+(2020)*(x.x4+x.x5)+(-2048)*x.x6+(-976)*x.x5 +
  (4)*x.x7+(16)*x.x8+(-732)*x.x15+(1388)*x.x19 +
  (-2036)*x.x14+(296)*x.x10+(-1244)*(1048576+x.x13-x.x11)+(-16)*x.z +
  (-76)*x.x17+(9)*(2*(x.x18-x.x19)+x.x15-2*x.x19)
def Tax256Cut77 (x:Point):Prop:=
 0<=(3140)*(1048576+x.x18-x.x19)+(8192)*(x.x4+x.x5)+(-6560)*x.x6+(-3152)*x.x5 +
  (80)*x.x8+(-3240)*x.x15+(5420)*x.x19+(-8192)*x.x14 +
  (956)*x.x10+(-4820)*(1048576+x.x13-x.x11)+(-80)*x.z+(-1060)*x.x17 +
  (23)*(2*(x.x18-x.x19)+x.x15-2*x.x19)
def RisingSites77 (q:ℕ->ℚ) (z:ℚ):Prop:=
 ∀ x:Point,Coordinates x q z->DegreeRows q->
 RiseCut77 x/\
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site) (J:ℕ),
  uACp_0Totals A v x/\uACp_1Totals A v x/\
  (∀ i ∈ A,RiseFrame (v i))/\∀ i ∈ A,Rise77 J (v i)
def Tax512LoCut77 (x:Point):Prop:=
 0<=(1048)*(1048576+x.x18-x.x19)+(4096)*(x.x4+x.x5)+(-3728)*x.x6+(-1976)*x.x5 +
  (-28)*x.x8+(-68)*x.x15+(-852)*x.x19+(-4096)*x.x14 +
  (1000)*x.x10+(-2068)*(1048576+x.x13-x.x11)+(28)*x.z+(-988)*x.x17
def Tax512HiCut77 (x:Point):Prop:=
 0<=(-1582)*(1048576+x.x18-x.x19)+(4096)*(x.x4+x.x5)+(-4096)*x.x6+(924)*x.x5 +
  (508)*x.x15+(3080)*x.x19+(2756)*x.x14+(204)*x.x10 +
  (508)*(1048576+x.x13-x.x11)+(4096)*x.x17+(25)*(2*(x.x18-x.x19)+x.x15-2*x.x19)
def Tax1024HiCut77 (x:Point):Prop:=
 0<=(-1642)*(1048576+x.x18-x.x19)+(4096)*(x.x4+x.x5)+(-4096)*x.x6+(-1212)*x.x5 +
  (592)*x.x15+(2912)*x.x19+(2884)*x.x14+(200)*x.x10 +
  (592)*(1048576+x.x13-x.x11)+(4096)*x.x17+(25)*(2*(x.x18-x.x19)+x.x15-2*x.x19)
/-- The factorization of the last source separates the low and high
degree ranges once the second numerator is a 512th power. -/
def HighTax77 (x:Point):Prop:=
 x.x15-2*x.x19<=2*(x.x18-x.x19)+2048\/
 (x.x15-2*x.x19<=63488/\Tax512LoCut77 x)\/
 (65536<=x.x15-2*x.x19/\(Tax512HiCut77 x\/Tax1024HiCut77 x))
def TaxSites77 (q:ℕ->ℚ) (z:ℚ):Prop:=
 ∀ x:Point,Coordinates x q z->DegreeRows q->
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site) (J:ℕ),6 ≤ J/\
  ((2:ℤ)^J=64->Tax64Cut77 x)/\((2:ℤ)^J=256->Tax256Cut77 x)/\
  (512<=(2:ℤ)^J->HighTax77 x)/\
  (∀ i ∈ A,AQKFrame (v i))/\(∀ i ∈ A,AQKSecond (v i))/\
  (∀ i ∈ A,Pole77 (v i))/\(∀ i ∈ A,Tax77 J (v i))/\
  ((2:ℤ)^J=64->uAQK_0_h64Totals A v x)/\
  ((2:ℤ)^J=128->uAQK_0_h128Totals A v x)/\
  ((2:ℤ)^J=256->uAQK_0_h256Totals A v x)/\
  (512<=(2:ℤ)^J->uAQK_0_h512Totals A v x)/\uAQK_1Totals A v x
def MiddleSites77 (q:ℕ->ℚ) (z:ℚ):Prop:=
 ∀ x:Point,Coordinates x q z->DegreeRows q->
 MiddleCut77 x/\
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site),
  hPayYes73_0Totals A v x/\hPayYes73_1Totals A v x/\
  (∀ i ∈ A,MiddleFrame (v i))/\(∀ i ∈ A,Pole77 (v i))/\∀ i ∈ A,Q45.Facts (v i)
def SquareSites77 (q:ℕ->ℚ) (z:ℚ):Prop:=
 ∀ x:Point,Coordinates x q z->DegreeRows q->
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site),
  uAQG_0Totals A v x/\uAQG_1Totals A v x/\∀ i ∈ A,Q46.Facts (v i)
def FlatSites77 (q:ℕ->ℚ) (z:ℚ):Prop:=
 ∀ x:Point,Coordinates x q z->DegreeRows q->
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site),
  uAQF_0Totals A v x/\uAQF_1Totals A v x/\
  (∀ i ∈ A,FlatFrame (v i))/\
  (∀ i ∈ A,let s:=v i;Vanishing77 s.G s.bb s.u s.n s.D)/\∀ i ∈ A,Pole77 (v i)
def ThirdSites77 (q:ℕ->ℚ) (z j8:ℚ):Prop:=
 ∃ mass:ℤ,(mass:ℚ)=j8/\0 ≤ mass/\
 ∀ x:Point,Coordinates x q z->x.j8=mass->DegreeRows q->
 ThinBound77 x/\(FirstSplit77 q->PlaneOrder77 x)/\
 ∃ (ι : Type) (A:Finset ι) (v : ι->Site),
  u3lo63_0Totals A v x/\u3lo63_1Totals A v x/\
  (∀ i ∈ A,ThirdFrame (v i))/\∀ i ∈ A,let s:=v i;Nonzero77 s.G s.bb s.u s.n s.D s.ht
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl BetaKernel.Table ube
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 15000
/-- These are the joint prices at the five actual sums, before they are
hidden by the rational existential quantifiers in `e8SharedPrice`. -/
def E8At77 (x:ℕ->ℚ) (z cr mk pu ou j8:ℚ):Prop:=
 0<=mk/\cr<=x 20/\cr<=j8/\j8<=yDegree x/\
 96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)/\
 4*mk+2*pu<=x 8-z/\mk+2*pu+3*ou<=e8JointBudget x/\
 mk<=x 22/\pu<=x 24/\ou<=x 25/\
 0<=(127)*(x 4+x 5)+(-22)*x 5+(-142)*x 6+(63)*(x 10/2)+(32)*uDegree x+(-21)*yDegree x+(-45)*(qDegree x-x 14)+(-13)*qDegree x+(8)*(x 8-z)+(13)*0+(13)*((x 18-x 19)/2+yDegree x/4)+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*x 9/\
 0<=(127)*(x 4+x 5)+(-18)*x 5+(-132)*x 6+(61)*(x 10/2)+(31)*uDegree x+(-26)*yDegree x+(-44)*(qDegree x-x 14)+(-12)*qDegree x+(5)*(x 8-z)+(12)*0+(14)*((x 18-x 19)/2+yDegree x/4)+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*x 9/\
 0<=(2405928125)*(x 4+x 5)+(-153185516)*x 5+(-2199133944)*x 6+(1130744506)*(x 10/2)+(596444673)*uDegree x+(-163895825)*yDegree x+(-843997431)*(qDegree x-x 14)+(-221549490)*qDegree x+(85480000)*(x 8-z)+(221549490)*0+(264120438)*((x 18-x 19)/2+yDegree x/4)+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*x 9
def E8Integral77 (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ cr mk pu ou j8:ℤ,E8At77 x z cr mk pu ou j8
theorem E8Integral77.forget {x:ℕ->ℚ} {z:ℚ}
 (h:E8Integral77 x z):e8SharedPrice x z:=by
 obtain ⟨cr,mk,pu,ou,j8,p⟩:=h
 exact ⟨cr,mk,pu,ou,j8,p⟩
def E8Alt77 (x:ℕ->ℚ) (z:ℚ):Prop:=
 ((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\E8Integral77 x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))
theorem E8Alt77.forget {x:ℕ->ℚ} {z:ℚ} (h:E8Alt77 x z) :
 ((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))))):=by
 rcases h with l | m | ⟨k,n|⟨⟨a,b,c,d,e,f,g,h,i⟩,j⟩⟩
 ·exact .inl l
 ·exact .inr (.inl m)
 ·exact .inr (.inr ⟨k,.inl n⟩)
 ·exact .inr (.inr ⟨k,.inr ⟨⟨a,b,c,d,e,f,g,h,i.forget⟩,j⟩⟩)
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl BetaKernel.Table ube
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 15000
/-- A bill is selected at the point of payment. Its constructor fixes the
site evidence that survives elimination of the scalar inequalities. -/
inductive NativeBill77 (x : ℕ → ℚ) (z : ℚ) : Prop where
 | sm0 (row:0<=613*uDegree x-512*yDegree x-700*(qDegree x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):NativeBill77 x z
 | sm1 (row:0<=154*(x 10/2)+491*uDegree x-237*yDegree x-418*(qDegree x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):NativeBill77 x z
 | sp (row:0<=43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):NativeBill77 x z
 | uAE6 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x) (row:0<=24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):NativeBill77 x z
 | uAE5 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=6*(x 10/2)+3*uDegree x+1*yDegree x-4*(qDegree x-x 14)-2*qDegree x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)):NativeBill77 x z
 | uAE4 (j:ℚ) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))
  (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x)
  (axis:F2Axis76 x j) (step:F2Step76 x j) (rows:F2ShortSurface76 x z j)
  (sites:Bill77.FourthSites77 x z j):NativeBill77 x z
 | uAE3 (wide:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))
  (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=22*(x 10/2)+11*uDegree x-9*yDegree x-14*(qDegree x-x 14)-8*qDegree x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+yDegree x/4)+11*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+3*x 9):NativeBill77 x z
 | f3log73 (row:0<=159500*(x 4+x 5)-154033*(x 6)+45750*(x 10/2)+77950*(uDegree x)-32200*(yDegree x)-31350*(qDegree x-x 14)-45750*(qDegree x)+4250*((x 18-x 19)/2+yDegree x/4)+3600*(x 9)):NativeBill77 x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):NativeBill77 x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):NativeBill77 x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):NativeBill77 x z
 | uACp (row:0<=5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(uDegree x)-700403130*(yDegree x)-1517298430*(qDegree x-x 14)-1272229840*(qDegree x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+yDegree x/4))
  (sites:Bill77.RisingSites77 x z):NativeBill77 x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):NativeBill77 x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):NativeBill77 x z
 | uAQK (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0))) (row:0<=10009*(x 4+x 5)+564*x 5+(-9998)*x 6+3283*(x 10/2)+4991*uDegree x+(-2092)*yDegree x+(-1724)*(qDegree x-x 14)+(-3277)*qDegree x+101*((x 18-x 19)/2+yDegree x/4))
  (sites:Bill77.TaxSites77 x z):NativeBill77 x z
 | hPayNon73 (row:0<=10009*(x 4+x 5)-1408*(x 5)-8131*(x 6)+3162*(x 10/2)+2835*(uDegree x)-1142*(yDegree x)-1083*(qDegree x-x 14)-3021*(qDegree x)+737*(x 9)):NativeBill77 x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):NativeBill77 x z
 | hPayYes73 (row:0<=300*(x 4+x 5)-375*(x 6)+160*(x 10/2)+123*(uDegree x)-58*(yDegree x)-13*(qDegree x-x 14)-154*(qDegree x)-7*(x 9))
  (sites:Bill77.MiddleSites77 x z):NativeBill77 x z
 | z5PayYes73 (row:0<=28*(x 4+x 5)-54*x 6+14*(x 10/2)+32*uDegree x-16*yDegree x-28*qDegree x-x 9\/0<=14*(x 4+x 5)-33*x 6+7*(x 10/2)+24*uDegree x-11*yDegree x-4*(qDegree x-x 14)-13*qDegree x-3*x 9):NativeBill77 x z
 | uAQG (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)))) (row:0<=2177315864*(x 10/2)+640701636*uDegree x-545243405*yDegree x-768307114*(qDegree x-x 14)-961052454*qDegree x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+yDegree x/4)+814183704*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))
  (sites:Bill77.SquareSites77 x z):NativeBill77 x z
 | uAQF (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (row:0<=307*(x 10/2)+78*uDegree x-255*yDegree x-143*(qDegree x-x 14)-60*qDegree x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+yDegree x/4)+4*x 20)
  (sites:Bill77.FlatSites77 x z):NativeBill77 x z
 | u3lo63 (j8:ℚ) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0))\/(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)))) (fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8<=yDegree x) (cover:yDegree x<=28672\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*j8<=71546+2*yDegree x) (row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8))
  (sites:Bill77.ThirdSites77 x z j8):NativeBill77 x z
 | u3hi63 (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2)) (row:0<=2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*(((x 18-x 19)/2+yDegree x/4)/8)):NativeBill77 x z
 | e8lo63 (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))) (row0:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)) (row1:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22) (row2:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25) (row3:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25) (row4:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
  (sites:E8Alt77 x z):NativeBill77 x z
 | d8 (row:0<=3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):NativeBill77 x z
section
variable {x : ℕ → ℚ} {z : ℚ} {i b v k r e w g a z0 c d y : ℤ}
theorem Account.sm0Native77 (ac:Account x z i b v k r e w g a z0 c)
 {mid:ℤ} (fee:(mid:ℚ)<=x 9) (pay:0<=613*(2*r+e)-512*e-700*(g-w)+44*(a-z0)+788*c+1000*i+184*b-1000*v+300*mid):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.sm0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linear_combination h+1000*ii+184*ib-1000*iv+613*ir-512*ie+700*iw-700*ig+44*ia-44*iz+197*ic+300*fee
theorem Account.sm1Native77 (ac:Account x z i b v k r e w g a z0 c)
 (pay:0<=154*k+491*(2*r+e)-237*e-418*(g-w)+54*(a-z0)+191*c+1000*i-154*b-783*v+21*a):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.sm1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linear_combination h+1000*ii-154*ib-783*iv+77*ik+491*ir-237*ie+418*iw-418*ig+75*ia-54*iz+191/4*ic
theorem Account.spNative77 (ac:Account x z i b v k r e w g a z0 c)
 (pay:0<=43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linear_combination h+100*ii-86*iv+43/2*ik+42*ir-18*ie+56*iw-56*ig+8*ia-8*iz+27/4*ic
theorem Account.uAE6Native77 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x)
 {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
 (pay:0<=24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*mid72):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uAE6 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+56*ii-15*ib-39*iv+12*ik+6*ir-6*ie+14*iw-18*ig+3*ia-3*iz+ic+4*dn+2*fee
theorem Account.uAE5Native77 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000)
 (pay:0<=6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uAE5 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+12*ii-2*ib-11*iv+3*ik+3*ir+ie+4*iw-6*ig+ia-iz+3/4*ic
theorem Account.uAE4Native77 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*yDegree x))
 (axis:F2Axis76 x j8) (step:F2Step76 x j8)
 (payold:0<=6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8)
 (pay:0<=(162000009)*(i)+(30548997)*(b)+(-149454771)*(v)+(72998221)*(k)+(54000008)*(2*r+e)+(18998218)*(e)+(-16003566)*(g-w)+(-72998215)*(g)+(13008915)*(a-z0)+(72998217)*(d)+(16003566)*(c)+(45016047)*(j8))
 (sites:Bill77.FourthSites77 x z j8):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.uAE4 j8 cap74 short76 ht e0 jj axis step ?_ sites
 unfold F2ShortSurface76
 constructor
 ·have ho:=Int.cast_le (R:=ℚ).mpr payold
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at ho dd
  linear_combination ho+12*ii-ib-11*iv+3*ik+3*ir+ie+2*iw-6*ig+ia-iz+1/4*ic+4*dd
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+162000009*ii+30548997*ib-149454771*iv+72998221/2*ik+54000008*ir+18998218*ie+16003566*iw-89001781*ig+13008915*ia-13008915*iz+8001783/2*ic+72998217*dn
theorem Account.uAE3Native77 (ac:Account x z i b v k r e w g a z0 c) (wide:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))
 (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) {j8:ℤ} (jj:240*(j8:ℚ)<=(2097152+130*yDegree x+12*((x 18-x 19)/2)))
 {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
 (pay:0<=22*k+11*(2*r+e)-9*e-14*(g-w)-8*g+56*i-11*b-44*v+8*d+4*(a-z0)+7*c+11*j8+3*mid72):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uAE3 wide cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+56*ii-11*ib-44*iv+11*ik+11*ir-9*ie+14*iw-22*ig+4*ia-4*iz+7/4*ic+8*dn+3*fee+11/240*jj
theorem Account.uACqNative77 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0)
 (pay:0<=46176*(i)-48400*(v)+7900*(k)+32100*(2*r+e)-14381*(e)-6676*(g-w)-17719*(g)+17719*(d)):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uACq
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linear_combination h+46176*ii-48400*iv+3950*ik+32100*ir-14381*ie+6676*iw-24395*ig+17719*dd
theorem Account.uACpNative77 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:y<=0)
 (pay:0<=5831375680*(i)-5620137451*(v)+2617931920*(k)+1993901250*(2*r+e)-700403130*(e)-1517298430*(g-w)-1272229840*(g)+357210430*(a)-357210430*(z0)+1293498120*(d)+331108450*(c)+1324433800*(y))
 (sites:Bill77.RisingSites77 x z):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.uACp ?_ sites
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linear_combination h+5831375680*ii-5620137451*iv+1308965960*ik+1993901250*ir-700403130*ie+1517298430*iw-2789528270*ig+357210430*ia-357210430*iz+165554225/2*ic+1293498120*dd+1324433800*yy
theorem Account.uAQINative77 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:y<=0)
 (pay:0<=55100*(i)-54813*(v)+24900*(k)+20400*(2*r+e)-9100*(e)-4400*(g-w)-23200*(g)+11300*(d)+13600*(y)):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uAQI
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linear_combination h+55100*ii-54813*iv+12450*ik+20400*ir-9100*ie+4400*iw-27600*ig+11300*dd+13600*yy
theorem Account.uAQJNative77 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0)
 (pay:0<=18302038941*(i)-9437893904*(b)-15299719616*(v)+4718946952*(k)+8136035797*(2*r+e)-3417088845*(e)-3172846107*(g-w)-4718946952*(g)+241933251*(a)-241933251*(z0)+4718946952*(d)+569129893*(c)):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.uAQJ
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linear_combination h+18302038941*ii-9437893904*ib-15299719616*iv+2359473476*ik+8136035797*ir-3417088845*ie+3172846107*iw-7891793059*ig+241933251*ia-241933251*iz+569129893/4*ic+4718946952*dd
theorem Account.uAQKNative77 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0))) (dn:d<=0) (yn:y<=0)
 (pay:0<=10009*i+564*b+(-9998)*v+3283*k+4991*(2*r+e)+(-2092)*e+(-1724)*(g-w)+(-3277)*g+2899*d+101*c+380*y)
 (sites:Bill77.TaxSites77 x z):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.uAQK cap74 ?_ sites
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linear_combination h+10009*ii+564*ib-9998*iv+3283/2*ik+4991*ir-2092*ie+1724*iw-5001*ig+101/4*ic+2899*dd+380*yy
theorem Account.uAQGNative77 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)))) (dn:d<=0) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=2177315864*k+640701636*(2*r+e)-545243405*e-768307114*(g-w)-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*d+814183704*j8+480526227*c)
 (sites:Bill77.SquareSites77 x z):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.uAQG cap74 ?_ sites
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+7135220310*ii-4317202810*ib-3342168755*iv+1088657932*ik+640701636*ir-545243405*ie+768307114*iw-1729359568*ig+480526227/4*ic+640701636*dn+33924321/4*fee
theorem Account.uAQFNative77 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (fee:(j8:ℚ)<=x 20)
 (pay:0<=307*k+78*(2*r+e)-255*e-143*(g-w)-60*g+770*i-292*b-450*v+40*d+2*(a-z0)+30*c+4*j8)
 (sites:Bill77.FlatSites77 x z):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.uAQF cap74 ?_ sites
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+770*ii-292*ib-450*iv+307/2*ik+78*ir-255*ie+143*iw-203*ig+2*ia-2*iz+15/2*ic+40*dn+4*fee
theorem Account.u3lo63Native77 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0))\/(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)))) (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (directFee:(j8:ℚ)<=yDegree x) (cover:yDegree x<=28672\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/(5:ℚ)*j8<=71546+2*yDegree x)
 (pay:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y)
 (sites:Bill77.ThirdSites77 x z j8):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.u3lo63 j8 cap74 fee directFee cover ?_ sites
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+9884*ii-2288*ib-7116*iv+1625*ik+2750*ir-6000*ie+1750*iw-3750*ig+625/4*ic+1250*dn+125/2*yn
theorem Account.u3hi63Native77 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2))
 (pay:0<=2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.u3hi63 high h75
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linear_combination h+6344*ii-1384*ib-4680*iv+1049*ik+1902*ir-4000*ie+926*iw-2049*ig+538*dn+195/4*yn
theorem Account.e8lo63Native77 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))) (dn:d<=0) (fee:(j8:ℚ)<=x 20) (mf:(M:ℚ)<=x 22) (sf:(Fm:ℚ)<=x 24) (ofe:(U:ℚ)<=x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
 (pay0:0<=29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
 (pay1:0<=10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
 (pay2:0<=17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
 (pay3:0<=9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
 (pay4:0<=431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
 (sites:E8Alt77 x z):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine NativeBill77.e8lo63 cap74 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sites
 ·have h:=Int.cast_le (R:=ℚ).mpr pay0
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linear_combination h+48*ii+2*ib-53*iv+29/2*ik+15*ir-4*ie+19*iw-26*ig+4*ia-4*iz+5/4*ic+7*dn
 ·have h:=Int.cast_le (R:=ℚ).mpr pay1
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linear_combination h+26*ii-10*ib-10*iv+5*ik+3*ir-ie+8*iw-8*ig+ia-iz+3/4*ic+10*fee+8*mf
 ·have h:=Int.cast_le (R:=ℚ).mpr pay2
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linear_combination h+31*ii-34*iv+17/2*ik+10*ir-3*ie+12*iw-16*ig+ia-iz+3/4*ic+4*dn+2*mf+6*sf+ofe
 ·have h:=Int.cast_le (R:=ℚ).mpr pay3
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linear_combination h+17*ii-ib-2*iv+9/2*ik+4*ir-2*ie+8*iw-8*ig+5*ia-5*iz+3/4*ic+9*fee+2*mf+ofe
 ·have h:=Int.cast_le (R:=ℚ).mpr pay4
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linear_combination h+911*ii-103*ib-764*iv+431/2*ik+200*ir-52*ie+309*iw-380*ig+6*ia-6*iz+47/2*ic+71*dn+155*fee+103*mf+28*sf+34*ofe
 ·exact nn24
 ·exact nn25
 ·exact marked
theorem Account.d8Native77 (ac:Account x z i b v k r e w g a z0 c)
 (pay:0<=3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):NativeBill77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply NativeBill77.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linear_combination h+13*ii+3*ib-15*iv+3/2*ik+10*ir-5*ie+8*iw-8*ig+ia-iz+ic
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.ucl
open T60 ube BetaKernel.Table
set_option maxHeartbeats 4800000
/-- The order-two frame supplies both cuts at the same mass.
Keeping the first cut excludes the third disjunct of the second cut. -/
theorem closeFSW77 {x:ℕ->ℚ} {z:ℚ}
 (degree:DegreeRows x) (extra65:StableGuard63 x z)
 (wide:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))
 (cut74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (r1:4*((x 18-x 19)/2)+8<=yDegree x) (r2:yDegree x<=120000) (r3:0<=22*(x 10/2)+11*uDegree x-9*yDegree x-14*(qDegree x-x 14)-8*qDegree x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+yDegree x/4)+11*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+3*x 9):False:=by
 have split:=uAAX degree
 simp only [qDegree,uDegree,yDegree] at wide cut74 r1 r2 r3
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=degree
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 rcases split with cc | ⟨c,p,bb⟩
 ·
  rcases cut74 with a0|a0|a0
  ·have impossible:(35001767772:ℚ)<=0:=by
    linear_combination 40757980*n0+11471820*n1+9605680*n3+8160520*p9+6580260*p10+2851446*p14+6580260*p15+2806580*p17+2452640*s+40*extra65.cross3+10536725*r2+2193420*a0
   norm_num at impossible
  ·have impossible:(1226998600:ℚ)<=0:=by
    linear_combination 654600*n0+9300*n1+9600*n3+57000*p8+106500*p9+123000*p10+57000*p11+123000*p15+16500*p17+492*extra65.wr72+76275*r1+9025*r2+6000*a0
   norm_num at impossible
  ·rcases wide with wide | wide | wide
   ·have impossible:(5001655502421:ℚ)<=0:=by
     linear_combination 16301921950*n0+850371790*n1+2104247070*p9+2427360795*p10+285886200*p11+571772400*p13+420315033*p14+2313006315*p15-571772400*p16+1598290815*p17+571772400*cc+7389770*extra65.short63+12670*extra65.cross3+114354480*a0+69979800*r2+932113650*wide
    norm_num at impossible
   ·have impossible:(43239620895469472:ℚ)<=0:=by
     linear_combination 811118862315840*n0+153831790924640*p9+183170373579800*p10+19559055103440*p11+39118110206880*p13+124493208269480*p15-39118110206880*p16+63488621880200*p17+39118110206880*cc+107821341840*extra65.short63+545580480*extra65.cross3+333234160*extra65.crossFour73+1447352331263*r1+6182317953533*r2+19559055103440*r3+14590984121600*wide
    norm_num at impossible
   ·have impossible:(16363681008:ℚ)<=0:=by
     linear_combination 3749996160*n0+407551140*n3+979678140*p9+1012401040*p10+259863800*p11+519727600*p13+778331680*p15-519727600*p16+202606180*p17+519727600*cc+774990*extra65.highPeak72+4080*extra65.crossFour73+56627760*a0+11325552*r1+54966177*r2+177441600*wide
    norm_num at impossible
 ·
  unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  rcases cut74 with a0|a0|a0
  ·have impossible:(26761850768:ℚ)<=0:=by
    linear_combination 62181180*n0+17532180*n1+18969300*n3+12801540*p9+18399120*p11+3999450*p12+13799340*p13-15000000*p16+6798240*s+11499450*c+3500550*p+600330*bb+60*extra65.crossFour68+1015077*r1+11158082*r2+2900220*a0
   norm_num at impossible
  ·have impossible:(1277555350:ℚ)<=0:=by
    linear_combination 657552*n0+10776*n1+4680*n3+159750*p9+20250*p10+123000*p11+106500*p13+20250*p15-139500*p16+69750*c+69750*p+16500*bb+492*extra65.short41b+129525*r1+9025*r2+6000*a0
   norm_num at impossible
  ·rcases wide with wide | wide | wide
   ·have impossible:(1095234432137133:ℚ)<=0:=by
     linear_combination 12909275519492*n0+772779289664*n1+1444292393565*p9+1663789717815*p10-131698394550*p13+498697920696*p14+1593550574055*p15-131698394550*p16+1352103517380*p17+65849197275*c+65849197275*p+131698394550*bb+5364951346*extra65.short63+4768868*extra65.cross3+5669988*extra65.crossFour68+70239143760*a0+790190367300*wide
    norm_num at impossible
   ·have impossible:(195854943875629907425:ℚ)<=0:=by
     linear_combination 85960895616280000*n0+17200703168398875*p9+18442460461895875*p10-1294833392540250*p13+13893220290591875*p15-1294833392540250*p16+7491466169510250*p17+647416696270125*c+647416696270125*p+1294833392540250*bb+13756636126048*extra65.wr72+66622591000*extra65.cross3+27866465600*extra65.cross13+96937445978000*a0+165572719586125*r2+1484100908442000*r3+3179962237097000*wide
    norm_num at impossible
   ·have impossible:(16363681008:ℚ)<=0:=by
     linear_combination 3749996160*n0+407551140*n3+979678140*p9+492673440*p10+259863800*p11+258604080*p15-519727600*p16+202606180*p17+259863800*c+259863800*p+259863800*bb+774990*extra65.highPeak72+4080*extra65.crossFour73+56627760*a0+11325552*r1+54966177*r2+177441600*wide
    norm_num at impossible
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem VDr (ft:Frame 2 0 i b v k r e w g a z u n D) (mid:Middle69 i v k r e w g a):
 0<=(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(a-a%2)+(72998217)*D+(16003566)*(g-g%8)+(45016047)*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1/\w=1):=fun p=>msm g0 p.1 p.2
  have U:0<=i:=by clear*-ii;omega
  have A:0<=b:=by clear*-bn;omega
  have y:i+v<=1:=by clear*-iv;omega
  have W:0<=e:=by clear*-en;omega
  have Uf:e<=1:=by clear*-eu;omega
  have Un:0<=r:=by clear*-rn;omega
  have Uo:0<=k+i:=by clear*-ki;omega
  have B:4*v-3*i+b<=2*k-w:=by clear*-so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear*-er;omega
  have P:0<=a:=by clear*-an;omega
  have V:1*(u-z)<=k-r+w/\k-r+w<=1*(u-z):=by clear*-ord zd;omega
  have d:-1<=D:=by clear*-lo;omega
  have Ua:2*((u-z)/2)-(u-z)<=D:=by clear*-lo zd;omega
  have t:2*((u-z)/2)<=(u-z)/\(u-z)<=2*((u-z)/2)+1:=by clear*-ii zd;omega
  have Ug:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear*-sh;omega
  have f:0<=g/\g<=0:=by clear*-g0;omega
  have m:w<=r+i:=by clear*-wi;omega
  have S:v<=0\/2<=r/\w<=0:=by clear*-z3 vn ii iv;omega
  have L:r-k-w<=1*D\/k-r+w<=1*D:=by clear*-zl;omega
  have q:r<=0\/2<=r\/w<=0\/2<=w:=by clear*-mz;omega
  have s:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear*-gd;omega
  have H:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear*-an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*0<=0:=by clear*-bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  obtain Ug|Ug:=Ug
  ·obtain L|L:=L
   ·obtain F|F:=lt_or_ge (g/8) 0
    ·linarith only[F,f,s]
    ·obtain O|O:=lt_or_ge (a/2) 0
     ·linarith only[O,P,H]
     ·obtain G|G:=lt_or_ge v 1
      ·linarith only[F,O,G,U,A,P,Ug,f,m,L,Q,W,Un]
      ·obtain S|S:=S
       ·linarith only[G,S]
       ·linarith only[F,O,U,A,f,S,L,Q,y,W,B]
   ·obtain F|F:=lt_or_ge (g/8) 0
    ·linarith only[F,f,s]
    ·obtain O|O:=lt_or_ge ((u-z)/2) 0
     ·obtain G|G:=lt_or_ge ((r-e)/2) 1
      ·obtain K|K:=lt_or_ge (a/2) 0
       ·linarith only[K,P,H]
       ·linarith only[F,O,G,K,U,A,C,P,V,t,Ug,f,L,Q,Uo,B]
      ·linarith only[F,G,U,A,C,P,d,Ug,f,H,Q,y,W,B]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 1
      ·obtain q|q|q|q:=q
       ·obtain M|M:=lt_or_ge ((u-z)/2) 1
        ·obtain N|N:=lt_or_ge (a/2) 0
         ·linarith only[N,P,H]
         ·linarith only[F,O,N,U,A,P,V,Ua,Ug,f,L,Q,W,Uo,B]
        ·linarith only[F,M,U,A,P,V,t,f,L,H,Q,y,W,Un,B]
       ·linarith only[G,C,q,Uf]
       ·obtain M|M:=lt_or_ge (a/2) 0
        ·linarith only[M,P,H]
        ·linarith only[F,O,M,U,A,P,V,Ua,Ug,f,L,Q,W,Uo,B]
       ·linarith only[F,G,A,C,P,f,L,q,H,Q,y,W,Uo,B]
      ·linarith only[F,O,G,U,A,C,P,V,Ua,f,L,H,Q,y,W,B]
  ·obtain L|L:=L
   ·obtain F|F:=lt_or_ge (g/8) 0
    ·linarith only[F,f,s]
    ·obtain O|O:=lt_or_ge (a/2) 0
     ·linarith only[O,P,H]
     ·obtain G|G:=lt_or_ge v 1
      ·linarith only[F,O,G,U,A,f,m,L,Q,W,Un,B]
      ·obtain S|S:=S
       ·linarith only[G,S]
       ·linarith only[F,O,U,A,f,S,L,Q,y,W,B]
   ·obtain F|F:=lt_or_ge (g/8) 0
    ·linarith only[F,f,s]
    ·obtain O|O:=lt_or_ge ((u-z)/2) 0
     ·linarith only[F,O,U,A,P,V,t,Ug,f,L,H,Q,y,W,B]
     ·obtain G|G:=lt_or_ge (a/2) 0
      ·linarith only[G,P,H]
      ·obtain K|K:=lt_or_ge v 1
       ·linarith only[F,G,K,U,A,Ug,f,L,Q,W,Un,B]
       ·obtain S|S:=S
        ·linarith only[K,S]
        ·linarith only[F,O,G,U,A,V,Ua,f,S,L,Q,y,W,B]
 ·have gpos:0<g:=by omega
  have U:0<=i:=by clear*-ii;omega
  have A:0<=b:=by clear*-bn;omega
  have Uq:b<=i:=by clear*-bi;omega
  have j:0<=v:=by clear*-vn;omega
  have y:i+v<=1:=by clear*-iv;omega
  have W:0<=e:=by clear*-en;omega
  have Uf:e<=1:=by clear*-eu;omega
  have Un:0<=r:=by clear*-rn;omega
  have Uo:0<=k+i:=by clear*-ki;omega
  have B:4*v-3*i+b<=2*k-w:=by clear*-so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear*-er;omega
  have P:0<=a:=by clear*-an;omega
  have Ub:0<=z:=by clear*-zn;omega
  have Ur:z<=4*(z/4)/\4*(z/4)<=z:=by clear*-zd;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear*-ord;omega
  have d:-1<=D:=by clear*-lo;omega
  have Ua:2*(u/2)-u<=D:=by clear*-lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear*-ii;omega
  have Ug:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear*-sh;omega
  have f:4<=g:=by clear*-ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear*-gd;omega
  have Uc:0<=z/\z<=0:=by clear*-zz;omega
  have S:v<=e:=by clear*-ve ii iv en;omega
  have E:g<=r:=by clear*-far;omega
  have L:2*g<=w+r\/2*g-i<=r:=by clear*-far;omega
  have q:w<=r+i\/w<=2*g+a-r/\2*g+a-r<=w:=by clear*-far;omega
  have s:w<=2*r+i:=by clear*-far;omega
  have H:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear*-gd;omega
  have Q:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear*-an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear*-bad gpos;simp only [if_pos gpos] at bad;omega
  obtain Ug|Ug:=Ug
  ·obtain L|L:=L
   ·obtain F|F:=lt_or_ge (u/2) 2
    ·obtain O|O:=lt_or_ge ((r-e)/2) 3
     ·obtain G|G:=lt_or_ge (a/2) 0
      ·linarith only[G,P,Q]
      ·obtain K|K:=lt_or_ge (u/2) 1
       ·obtain M|M:=lt_or_ge e 1
        ·obtain N|N:=lt_or_ge i 1
         ·linarith only[O,K,M,N,A,C,Ub,V,t,f,L,j,B]
         ·obtain T|T:=lt_or_ge k 1
          ·linarith only[T,A,P,Ug,f,j,y,B]
          ·linarith only[T,O,G,K,M,N,A,C,Ub,V,d,t,S,E,H,o]
        ·linarith only[G,K,M,U,A,Ub,V,d,t,f,L,H,j,o,B]
       ·obtain q|q:=q
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·obtain T|T:=lt_or_ge ((r-e)/2) 2
          ·linarith only[T,C,f,E,Uf]
          ·obtain l|l:=lt_or_ge v 1
           ·linarith only[l,O,G,K,U,A,C,V,Ua,Uc,S,E,q,H,o,B]
           ·linarith only[T,l,G,K,N,U,A,C,V,d,Ua,m,Uc,S,H,o,B]
         ·linarith only[O,N,C,m,E,Uf]
        ·obtain N|N:=lt_or_ge D 0
         ·obtain T|T:=lt_or_ge k 3
          ·obtain l|l:=lt_or_ge i 1
           ·linarith only[T,l,K,N,A,V,Ua,f,Uc,E,j,B]
           ·linarith only[l,K,A,V,d,Ua,f,Uc,S,E,q,H,Q,o,W,B]
          ·obtain l|l:=lt_or_ge ((r-e)/2) 2
           ·linarith only[l,C,f,E,Uf]
           ·obtain Ue|Ue:=lt_or_ge (g/4) 2
            ·obtain Uh|Uh:=lt_or_ge v 1
             ·linarith only[T,Uh,F,O,G,U,A,C,Ub,V,d,t,S,E,H,o]
             ·linarith only[l,Ue,Uh,G,K,U,A,C,V,d,Ua,m,Uc,S,H,o,B]
            ·linarith only[Ue,O,C,m,E,Uf]
         ·linarith only[G,N,U,A,f,S,E,L,H,o,W,B]
     ·obtain G|G:=lt_or_ge (g/4) 2
      ·linarith only[O,G,U,A,C,P,d,Ug,m,S,H,Q,o,W,B]
      ·linarith only[F,G,U,A,P,Ub,V,d,t,m,L,H,j,Q,o,W,B]
    ·obtain q|q:=q
     ·linarith only[F,U,A,P,V,d,Ua,Uc,S,L,q,H,Q,o,Uf,B]
     ·obtain G|G:=lt_or_ge (a/2) 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 2
       ·linarith only[K,C,f,E,Uf]
       ·linarith only[F,G,K,U,A,C,V,d,Ua,Uc,S,E,q,H,Q,o,B]
      ·linarith only[U,A,Uq,j,y,W,Uf,Un,Uo,B,C,P,Ub,Ur,V,d,Ua,t,f,m,Uc,S,E,s,H,Q,o,Ug,L,F,q,G]
   ·linarith only[U,A,P,d,Ug,f,S,L,H,Q,o,W,B]
  ·obtain L|L:=L
   ·obtain F|F:=lt_or_ge (u/2) 2
    ·obtain O|O:=lt_or_ge ((r-e)/2) 3
     ·obtain G|G:=lt_or_ge (a/2) 0
      ·linarith only[G,P,Q]
      ·obtain q|q:=q
       ·obtain M|M:=lt_or_ge (u/2) 1
        ·obtain N|N:=lt_or_ge e 1
         ·obtain T|T:=lt_or_ge i 1
          ·linarith only[T,O,M,N,A,C,Ub,V,t,f,L,j,B]
          ·obtain l|l:=lt_or_ge (u/2) 0
           ·linarith only[l,O,N,A,C,Ub,V,t,f,L,j,y,B]
           ·obtain Ue|Ue:=lt_or_ge D 0
            ·obtain Uh|Uh:=lt_or_ge k 1
             ·linarith only[l,Ue,Uh,A,V,Ua,f,Uc,E,j,y,B]
             ·linarith only[T,Uh,O,G,M,A,C,Ub,V,d,t,S,E,H,o,y]
            ·linarith only[T,Ue,G,A,f,S,E,L,H,o,W,B]
         ·linarith only[G,M,N,U,A,Ub,V,d,t,f,L,H,j,o,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 2
         ·linarith only[N,C,f,E,Uf]
         ·obtain T|T:=lt_or_ge v 1
          ·linarith only[T,O,G,M,U,A,C,V,Ua,Uc,S,L,q,H,o,B]
          ·linarith only[T,F,G,N,U,A,C,Ub,V,d,t,S,L,H,o,B]
       ·obtain M|M:=lt_or_ge k 3
        ·obtain N|N:=lt_or_ge (u/2) 1
         ·obtain T|T:=lt_or_ge e 1
          ·obtain l|l:=lt_or_ge i 1
           ·linarith only[T,l,O,N,A,C,Ub,V,t,f,L,j,B]
           ·obtain Ue|Ue:=lt_or_ge k 1
            ·linarith only[T,Ue,O,A,C,f,L,j,y,B]
            ·linarith only[l,Ue,O,G,N,A,C,Ub,V,d,t,S,E,H,o,y]
          ·linarith only[T,G,N,U,A,Ub,V,d,t,f,L,H,j,o,B]
         ·obtain T|T:=lt_or_ge i 1
          ·linarith only[T,G,M,N,A,V,Ua,f,Uc,E,H,j,o,W,B]
          ·linarith only[T,N,A,V,d,Ua,f,Uc,S,E,q,H,Q,o,W,B]
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·obtain T|T:=lt_or_ge ((r-e)/2) 2
          ·linarith only[T,C,f,E,Uf]
          ·obtain l|l:=lt_or_ge v 1
           ·linarith only[l,F,O,G,M,U,A,C,Ub,V,d,t,S,E,H,o]
           ·linarith only[T,l,G,N,U,A,C,d,m,S,L,H,o,B]
         ·linarith only[O,N,C,m,E,Uf]
     ·obtain G|G:=lt_or_ge (g/4) 2
      ·obtain K|K:=lt_or_ge (u/2) (-1:ℤ)
       ·obtain M|M:=lt_or_ge (a/2) 0
        ·linarith only[M,P,Q]
        ·linarith only[O,K,M,U,A,C,Ub,V,d,t,L,H,j,o,W,B]
       ·linarith only[O,G,K,U,A,C,P,V,d,Ua,m,Uc,S,H,Q,o,W,B]
      ·linarith only[F,G,U,A,P,Ub,V,d,t,m,L,H,j,Q,o,W,B]
    ·obtain q|q:=q
     ·linarith only[F,U,A,P,V,d,Ua,Uc,S,L,q,H,Q,o,Uf,B]
     ·obtain G|G:=lt_or_ge (a/2) 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 2
       ·linarith only[K,C,f,E,Uf]
       ·linarith only[F,G,K,U,A,C,V,d,Ua,Uc,S,E,q,H,Q,o,B]
      ·linarith only[U,A,Uq,j,y,W,Uf,Un,Uo,B,C,P,Ub,Ur,V,d,Ua,t,f,m,Uc,S,E,s,H,Q,o,Ug,L,F,q,G]
   ·linarith only[U,A,P,d,Ug,f,S,L,H,Q,o,W,B]
 ·have gpos:0<g:=by omega
  have U:0<=i:=by clear*-ii;omega
  have A:0<=b:=by clear*-bn;omega
  have j:0<=v:=by clear*-vn;omega
  have y:i+v<=1:=by clear*-iv;omega
  have W:0<=e:=by clear*-en;omega
  have B:4*v-3*i+b<=2*k-w:=by clear*-so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear*-er;omega
  have P:0<=a:=by clear*-an;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear*-ord;omega
  have Ua:2*(u/2)-u<=D:=by clear*-lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear*-ii;omega
  have f:4<=g:=by clear*-ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear*-gd;omega
  have Uc:0<=z/\z<=0:=by clear*-zz;omega
  have S:v<=e:=by clear*-ve ii iv en;omega
  have E:k<=r-w/\r-w<=k:=by clear*-near;omega
  have L:g-1*D<=r+i:=by clear*-near;omega
  have q:u<=0/\0<=u/\1<=n:=by clear*-near;omega
  have s:a+2*g-w-r<=1*n\/2*g-r-i<=2*n:=by clear*-near;omega
  have H:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear*-gd;omega
  have Q:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear*-an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear*-bad gpos;simp only [if_pos gpos] at bad;omega
  obtain s|s:=s
  ·obtain Ud|Ud:=lt_or_ge (u/2) 0
   ·linarith only[Ud,t,q]
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,Q]
    ·obtain O|O:=lt_or_ge ((r-e)/2) 1
     ·linarith only[F,O,U,A,C,f,S,E,L,H,o,W,B]
     ·obtain G|G:=lt_or_ge n 6
      ·obtain K|K:=lt_or_ge k 2
       ·obtain M|M:=lt_or_ge k 1
        ·obtain N|N:=lt_or_ge ((r-e)/2) 2
         ·obtain T|T:=lt_or_ge i 1
          ·linarith only[T,O,M,A,C,E,j,W,B]
          ·obtain l|l:=lt_or_ge k 0
           ·linarith only[l,O,A,C,E,j,y,W,B]
           ·linarith only[T,l,F,N,A,C,f,S,E,L,H,o,y]
         ·linarith only[M,N,A,C,E,j,y,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 2
         ·obtain T|T:=lt_or_ge v 1
          ·linarith only[T,F,M,N,U,A,C,f,S,E,L,H,o]
          ·linarith only[T,O,K,A,C,S,E,y,B]
         ·obtain T|T:=lt_or_ge (g/4) 2
          ·linarith only[T,Ud,F,K,N,A,C,V,Ua,m,Uc,q,H,j,o,W,B]
          ·linarith only[T,F,K,A,m,E,L,H,j,o,y,W,B]
       ·obtain M|M:=lt_or_ge ((r-e)/2) 2
        ·linarith only[F,K,M,U,A,C,f,S,E,L,H,o,B]
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·linarith only[Ud,F,K,M,N,U,A,C,Ua,m,S,E,q,H,o,B]
         ·linarith only[Ud,F,N,U,A,Ua,m,S,E,L,q,H,o,W,B]
      ·obtain K|K:=lt_or_ge k 1
       ·obtain M|M:=lt_or_ge ((r-e)/2) 2
        ·obtain N|N:=lt_or_ge v 1
         ·obtain T|T:=lt_or_ge i 1
          ·linarith only[T,O,K,A,C,E,j,W,B]
          ·obtain l|l:=lt_or_ge k 0
           ·linarith only[l,O,A,C,E,j,y,W,B]
           ·linarith only[T,l,F,M,N,A,C,f,S,E,L,H,o]
         ·linarith only[O,K,N,A,C,S,E,y,B]
        ·linarith only[K,M,A,C,E,j,y,W,B]
       ·obtain M|M:=lt_or_ge v 1
        ·obtain N|N:=lt_or_ge k 2
         ·obtain T|T:=lt_or_ge ((r-e)/2) 2
          ·linarith only[T,F,K,M,U,A,C,f,S,E,L,H,o]
          ·obtain l|l:=lt_or_ge (g/4) 2
           ·linarith only[T,l,Ud,F,N,A,C,V,Ua,m,Uc,q,H,j,o,W,B]
           ·linarith only[l,F,N,A,m,E,L,H,j,o,y,W,B]
         ·linarith only[Ud,F,M,N,U,A,V,Ua,Uc,S,L,q,H,o,B]
        ·linarith only[Ud,F,M,U,A,V,Ua,f,Uc,S,E,L,H,o,B]
  ·obtain Ud|Ud:=lt_or_ge (u/2) 0
   ·linarith only[Ud,t,q]
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,Q]
    ·obtain O|O:=lt_or_ge ((r-e)/2) 1
     ·linarith only[F,O,U,A,C,f,S,E,L,H,o,W,B]
     ·obtain G|G:=lt_or_ge k 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 2
       ·obtain M|M:=lt_or_ge v 1
        ·obtain N|N:=lt_or_ge i 1
         ·linarith only[O,G,N,A,C,E,j,W,B]
         ·obtain T|T:=lt_or_ge n 3
          ·linarith only[T,F,K,A,C,f,E,L,s,H,j,o,y,B]
          ·obtain l|l:=lt_or_ge k 0
           ·linarith only[l,O,A,C,E,j,y,W,B]
           ·linarith only[l,F,K,M,N,A,C,f,S,E,L,H,o]
        ·linarith only[O,G,M,A,C,S,E,y,B]
       ·linarith only[G,K,A,C,E,j,y,W,B]
      ·obtain K|K:=lt_or_ge v 1
       ·obtain M|M:=lt_or_ge k 2
        ·obtain N|N:=lt_or_ge ((r-e)/2) 2
         ·linarith only[F,G,K,N,U,A,C,f,S,E,L,H,o]
         ·obtain T|T:=lt_or_ge (g/4) 2
          ·linarith only[T,Ud,F,M,N,A,C,V,Ua,m,Uc,q,H,j,o,W,B]
          ·linarith only[T,F,M,A,m,E,L,H,j,o,y,W,B]
        ·linarith only[Ud,F,K,M,U,A,V,Ua,Uc,S,L,q,H,o,B]
       ·linarith only[Ud,F,K,U,A,V,Ua,f,Uc,S,E,L,H,o,B]
 ·have gpos:0<g:=by omega
  have U:0<=i:=by clear*-ii;omega
  have A:0<=b:=by clear*-bn;omega
  have j:0<=v:=by clear*-vn;omega
  have y:i+v<=1:=by clear*-iv;omega
  have W:0<=e:=by clear*-en;omega
  have Uf:e<=1:=by clear*-eu;omega
  have B:4*v-3*i+b<=2*k-w:=by clear*-so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear*-er;omega
  have P:0<=a:=by clear*-an;omega
  have Ub:0<=z:=by clear*-zn;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear*-ord;omega
  have d:-1<=D:=by clear*-lo;omega
  have Ua:2*(u/2)-u<=D:=by clear*-lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear*-ii;omega
  have f:4<=g:=by clear*-ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear*-gd;omega
  have Uc:0<=z/\z<=0:=by clear*-zz;omega
  have S:v<=e:=by clear*-ve ii iv en;omega
  have E:w<=2*g+a-r/\2*g+a-r<=w:=by clear*-high;omega
  have L:w<=2*r+i-4*v:=by clear*-high;omega
  have Up:5*w<=4*g+4*r-2*e+5*i+2:=by clear*-high;omega
  have q:v<=0\/a<=1/\1<=a:=by clear*-high ii iv;omega
  have s:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear*-gd;omega
  have H:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear*-an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear*-bad gpos;simp only [if_pos gpos] at bad;omega
  obtain Uj|Uj:=lt_or_ge ((r-e)/2) 2
  ·obtain Ud|Ud:=lt_or_ge (u/2) 3
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge e 1
     ·linarith only[Uj,O,C,P,f,E,L,j,y]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 1
      ·linarith only[G,C,P,f,E,L,j,y,Uf]
      ·obtain K|K:=lt_or_ge k 3
       ·obtain M|M:=lt_or_ge (u/2) 2
        ·linarith only[Uj,F,O,M,A,C,P,Ub,V,d,t,f,E,s,j,Q,B]
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·linarith only[F,O,G,K,M,N,A,C,V,d,Ua,m,Uc,s,j,Q,B]
         ·linarith only[Uj,Ud,N,A,C,P,Ub,V,t,m,E,j,y,Uf,B]
       ·obtain q|q:=q
        ·linarith only[Uj,Ud,F,O,K,U,A,C,P,Ub,V,d,t,E,q,s,Q]
        ·linarith only[Uj,Ud,K,C,Ub,V,t,f,E,q,Uf]
   ·linarith only[Uj,Ud,A,C,P,V,Ua,Uc,E,L,Up,s,H,j,Q,Uf,B]
  ·obtain Ud|Ud:=lt_or_ge (u/2) 2
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge k 3
     ·obtain G|G:=lt_or_ge (u/2) 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·obtain M|M:=lt_or_ge e 1
        ·obtain N|N:=lt_or_ge i 1
         ·linarith only[G,K,M,N,A,C,P,Ub,V,t,f,E,j,B]
         ·obtain T|T:=lt_or_ge k 1
          ·linarith only[T,K,M,A,C,P,f,E,j,y,B]
          ·linarith only[T,F,G,K,M,N,A,C,P,Ub,V,d,t,S,E,s,Q]
        ·linarith only[Uj,F,G,M,U,A,C,P,Ub,V,d,t,E,s,j,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,K,M,U,A,C,P,d,m,S,E,s,Q,W,B]
        ·linarith only[F,O,G,M,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·obtain M|M:=lt_or_ge i 1
        ·linarith only[Uj,F,O,G,M,A,C,P,V,Ua,Uc,E,s,j,Q,W,B]
        ·linarith only[Uj,G,K,M,A,C,V,d,Ua,m,Uc,S,E,s,H,Q,W,B]
       ·linarith only[F,O,K,A,P,d,m,E,s,j,Q,y,W,B]
     ·obtain q|q:=q
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·linarith only[Ud,F,O,K,U,A,P,Ub,V,d,t,m,S,E,q,s,Q]
       ·linarith only[Ud,F,K,U,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·linarith only[Ud,F,O,K,U,A,C,Ub,V,d,t,f,E,q,s,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,O,K,M,U,A,C,d,m,S,E,s,H,Q,B]
        ·linarith only[Ud,F,M,U,A,Ub,V,d,t,m,E,q,s,j,Q,W,B]
   ·obtain F|F:=lt_or_ge (a/2) 1
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,Ud,F,O,U,A,C,V,Ua,m,Uc,S,E,s,H,Q,W,B]
     ·obtain G|G:=lt_or_ge (g/8) 1
      ·linarith only[O,G,m,s]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 4
       ·obtain M|M:=lt_or_ge (u/2) 4
        ·linarith only[O,G,K,M,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 3
         ·linarith only[O,G,N,A,C,P,d,m,E,L,Up,H,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 3
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·linarith only[T,l,G,N,U,A,C,P,d,m,S,E,Q,W,B]
          ·linarith only[T,G,K,A,C,P,d,m,E,L,H,j,Q,Uf,B]
       ·obtain M|M:=lt_or_ge (g/4) 3
        ·linarith only[G,K,M,U,A,C,P,d,m,S,E,H,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 6
         ·obtain T|T:=lt_or_ge (u/2) 5
          ·linarith only[T,G,M,N,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·obtain Ue|Ue:=lt_or_ge ((r-e)/2) 5
            ·obtain Uh|Uh:=lt_or_ge (u/2) 7
             ·linarith only[l,Ue,Uh,G,M,A,C,P,Ub,V,d,t,m,E,j,Q,y,B]
             ·obtain Um|Um:=lt_or_ge i 1
              ·obtain Ui|Ui:=lt_or_ge (g/8) 2
               ·obtain Uk|Uk:=lt_or_ge e 1
                ·obtain Ul|Ul:=lt_or_ge (u/2) 8
                 ·linarith only[Ue,Um,Uk,Ul,M,A,C,P,Ub,V,t,m,E,j,B]
                 ·linarith only[l,Ue,Uk,Ul,U,A,C,P,V,Ua,Uc,E,L,s,j,Q,B]
                ·linarith only[l,Ui,Uk,K,U,A,C,P,d,E,L,s,Q,B]
               ·linarith only[l,Ue,Um,Ui,A,C,P,d,E,L,Up,s,Q,B]
              ·obtain Ui|Ui:=lt_or_ge e 1
               ·obtain Uk|Uk:=lt_or_ge (g/8) 2
                ·obtain Ul|Ul:=lt_or_ge k 7
                 ·linarith only[l,Uh,Ul,G,K,A,C,P,V,Ua,Uc,E,j,Q,y,W,B]
                 ·linarith only[l,Um,Uk,Ul,K,A,C,d,S,L,s,Q,W]
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,E,L,s,j,Q,B]
               ·linarith only[l,Um,Ui,K,A,C,P,d,E,L,s,j,Q,B]
            ·obtain Uh|Uh:=lt_or_ge (g/4) 4
             ·linarith only[l,Ue,Uh,U,A,C,P,d,m,S,E,s,Q,W,B]
             ·linarith only[l,Uh,N,U,A,C,P,d,m,E,L,s,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 4
          ·linarith only[T,N,U,A,C,P,d,m,S,E,s,H,Q,W,B]
          ·obtain l|l:=lt_or_ge (g/8) 2
           ·linarith only[T,l,m,s]
           ·obtain Ue|Ue:=lt_or_ge (g/4) 5
            ·linarith only[l,Ue,N,U,A,C,P,d,m,S,E,H,Q,W,B]
            ·obtain Uh|Uh:=lt_or_ge ((r-e)/2) 8
             ·obtain Um|Um:=lt_or_ge (u/2) 12
              ·linarith only[l,Ue,Uh,Um,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
              ·obtain Ui|Ui:=lt_or_ge (a/2) 0
               ·linarith only[Ui,P,H]
               ·obtain Uk|Uk:=lt_or_ge ((r-e)/2) 7
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,m,E,L,Up,j,Q,B]
                ·obtain Ul|Ul:=lt_or_ge (g/4) 6
                 ·linarith only[Ui,Uk,Ul,U,A,C,P,d,m,S,E,s,Q,W,B]
                 ·linarith only[Uh,Ui,Ul,A,C,P,d,m,E,L,Up,s,j,Q,B]
             ·linarith only[Uh,U,A,C,P,d,E,L,s,H,j,Q,W,B]
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,F,O,U,A,C,d,m,S,E,s,H,Q,W,B]
     ·linarith only[F,O,U,A,d,m,S,E,Up,s,H,Q,W,B]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0<=a) (cn:0<=c) (td8:(k-r+w)%8=0) (wi:w<=r+i):
 0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 lia
lemma pd81 (st:Site i b v k r e w) (an:0<=a) (g8:8<=g) (dv8:g%8=0) (cd8:c=g-g%16)
 (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):
 0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:8<=g:=by omega
 have ex2:g%16<=8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8<=1
 ·by_cases bc1:(r-e)/2<=2<;>omega
 have bc1:(g)/16<=0:=by omega
 have bc2:3<=(r-e)/2:=by omega
 by_cases bc3:v<=0
 ·by_cases bc4:k<=10<;>omega
 by_cases bc4:r<=8<;>omega
end
section
end
section
end
section
lemma psp0 (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (wi:w<=r+i):
 0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e<=r:=by omega
 have ia:i<=1:=by omega
 have az:0<=a-a%2:=by omega
 have cn:0<=c:=by omega
 lia
lemma psp1 (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (dv4:g%4=0)
 (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w<=2*r+i) (wp:5*w<=4*g+4*r-2*e+5*i+2):
 0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:0<=c:=by omega
 have ex2:g%8<=4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2<=0
 ·have bc1:(g)/4<=0:=by omega
  by_cases bc2:e<=0<;>omega
 by_cases bc1:r<=2
 ·by_cases bc2:(g)/4<=0<;>omega
 by_cases bc2:(g)/8<=0
 ·by_cases bc3:(k-r+w)/2<=2
  ·have bc4:1<=(g)/4:=by omega
   by_cases bc5:i<=0
   ·have bc6:2<=(r-e)/2:=by omega
    have bc7:3<=k:=by omega
    by_cases bc8:v<=0<;>omega
   have bc6:k<=1:=by omega
   by_cases bc7:(k-r+w)/2<=1<;>omega
  by_cases bc4:w<=5
  ·have bc5:1<=v:=by omega
   have bc6:5<=k:=by omega
   have bc7:(k-r+w)/2<=3:=by omega
   by_cases bc8:(r-e)/2<=1<;>omega
  by_cases bc5:i<=0
  ·have bc6:2<=(r-e)/2:=by omega
   have bc7:2<=3*r-2*g-a:=by omega
   by_cases bc8:r<=4
   ·have bc9:1<=(a)/2:=by omega
    have bc10:(k-r+w)/2<=3:=by omega
    by_cases bc11:v<=0<;>omega
   have bc9:2<=(a)/2:=by omega
   have bc10:3<=3*r-2*g-a:=by omega
   have bc11:(r-e)/2<=2:=by omega
   have bc12:k<=5:=by omega
   by_cases bc13:v<=0<;>omega
  have bc6:1<=(a)/2:=by omega
  by_cases bc7:(r-e)/2<=1
  ·by_cases bc8:w<=6<;>omega
  have bc8:3<=k:=by omega
  by_cases bc9:(k-r+w)/2<=3<;>omega
 have bc3:4<=(r-e)/2:=by omega
 have bc4:9<=r:=by omega
 by_cases bc5:(g)/8<=1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private def wyx:TerminalSiteKind->ℤ
 | .one =>1
 | _ =>0
private def zBB:TerminalSiteKind->ℤ
 | .exception =>1
 | _ =>0
private theorem qsF {kind:TerminalSiteKind} {x:L} (atSite:TerminalSiteAt D x kind):
 uem D x=wyx kind/\u5m (terminalExceptional D) x=zBB kind:=by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e:x∈ui8 D↔x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases atSite with
 | exterior away =>rw[uDh8 _ _ away,uDh8 _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg =>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [two,reg,wyx,zBB]
 | exception i h exc =>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [exc.1,exc,wyx,zBB]
 | one i h val =>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,wyx,zBB]
 | zero i h val =>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,wyx,zBB]
 | three i h val =>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,wyx,zBB]
theorem xGD (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (x:L):
 let i:=ucY D x
 let b:=uem D x
 let v:=udQ D x
 let k:=ord x (ext A.terminalK)
 let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
 let e₀:=ord x (ext (A.terminalY B))
 let g:=ord x (ext (planeMap (A.secondG B)))
 let w:=g-ord x (ext R)
 let a:=ord x (ext (planeMap (D.gj 2)))
 let c:=uf0 j J x
 let mid:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 (j=0->0<=613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid)/\
 (j=1->0<=154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a)/\
 (j=2->(∃ f:EL,rho data=f^2)->0<=43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=u6G data input atSite pr
 have hoG:=uk9 j J Jn x
 dsimp only at hoG
 rw[<-gPow] at hoG
 let c:=uf0 j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(uod pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w];clear*-hr this ph;omega
 have cases:w<=r+i\/(w=2*n.secondNumerator+n.leading-r/\w<=2*r+i/\
  5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w<=r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(ul6 pr (by clear*-h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw;clear*-this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw;clear*-hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq;have hh:=pr.phi_eq
   dsimp only[r,w];clear*-this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk: -i<=n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢;clear*-hp hh hq hk hw sh;omega
  have qi:0<=i/\i<=1:=by have:=st.ii;have hv:=st.vn;have hi:=st.iv;unfold i;omega
  have bound:w-i<=n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢;clear*-hp qc hw qi loss rg;omega
  have lim:w<=2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *;clear*-this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.umD
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i<=2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear*-hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear*-pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 have smAux:
  (j=0->0<=613*r-512*n.finalSource-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle)/\
  (j=1->0<=154*n.determinantRoot+491*r-237*n.finalSource-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading):=by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=qsF atSite
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  ·intro hj
   subst j
   have keep:n.secondNumerator%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%2:=by clear*-cg dg;omega
   rw [eq]
   cases kind
   ·exact Sm740exterior.row n pr keep sr rn kn cases
   ·exact Sm740high.row n pr keep sr rn kn cases
   ·exact Sm740exception.row n pr keep sr rn kn cases
   ·exact Sm740three.row n pr keep sr rn kn cases
   ·exact Sm740one.row n pr keep sr rn kn cases
   ·exact Sm740zero.row n pr keep sr rn kn cases
  ·intro hj
   subst j
   have keep:n.secondNumerator%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%4:=by clear*-cg dg;omega
   rw [eq]
   cases kind
   ·have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.exception_leading rfl;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear*-aux aa;dsimp only [wyx,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
 refine ⟨smAux.1,smAux.2,?_⟩
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear*-dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=uk9 2 e en x
  dsimp only at hoD
  rw[<-dPow] at hoD
  have dz:n.secondDenominator%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*ubQ.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear*-dz ord;omega
  exact psp1 st an gn lg dg ev wm wc wp
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
theorem qh2 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0)
 (sm:j<=1\/(j=2/\∃ f:EL,rho data=f^2)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(why A B ∪ uwH (terminalExceptional D)) ∪
  (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input j J e Jn en gPow dPow df₂ S
  (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=xGD data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·have j01:j=0\/j=1:=by omega
  rcases j01 with hj|hj
  ·have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=terminalCoordinates A B r 9:=by
    rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
     ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
    have nddeg:=ucP.udu
    have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
    have nz:planeMap (D.gj 1)≠0:=fun he =>
     input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    have nn':planeMap Ndom≠0:=fun he =>
     nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    unfold middle nd
    rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
    exact le_rfl
   apply ac.sm0Native77 fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>(hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   simp only [Finset.sum_sub_distrib]
   exact pay
  ·apply ac.sm1Native77
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>(hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
 ·apply ac.spNative77
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>(hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
theorem wnJ (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
 (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S):
 (∑x∈S,ord x (rationalDerivative f/f))<=0:=by
 rw[ucW _ S cover]
 exact (utG fn df).trans (by decide)
theorem zmW (j:ℕ) (jj:j=2\/j=3) (J:K[X]) (Jn:J≠0)
 (gPow:A.secondG B=J^(2^j)) (x:L):
 let g:=ord x (ext (planeMap (A.secondG B)))
 uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[<-gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear*-dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" =>algebraMap K L
theorem jfk (data:A.TerminalData B r) (input:NativeInputs A r) (x:L):
 udQ D x=1->ord x (ext (planeMap (D.gj 2)))=1:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear*-hv
  cases kind <;>simp [TerminalSiteKind.threeCredit] at *
 exact pr.three_leading hk
theorem zKj (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (f:EL) (df:rationalDerivative f≠0) (S:Finset L)
 (sub:(mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset⊆S):
 (∀x:L,(ord x (ext (A.terminalY B))-ord x f)%4<=1)\/
 ∃ tw:L->ℤ,(∑x∈S,tw x)<=0/\∀x:L,-2<=tw x/\-((ord x (ext (A.terminalY B))-ord x f)%4)<=tw x/\
  (ord x f=0->0<ord x (f+1)->4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)-ord x (ext (A.terminalY B))<=tw x):=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f⁻¹
 have fn:=Z5.nz df
 have fi:=inv_ne_zero fn
 have yn:y≠0:=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ):=
  ucj _ _
 have oi (x:L):ord x f⁻¹=-ord x f:=by
  have m:=ord_mul x fi fn
  rw[inv_mul_cancel₀ fn,ord_one] at m
  omega
 have op:f⁻¹+1=(f+1)/f:=by rw[add_div,div_self fn,one_div,add_comm]
 have pn:f⁻¹+1≠0:=by rw[op];exact div_ne_zero (add_one df) fn
 by_cases zp:twist a P=0
 ·left
  intro x
  have q:=(tw_local yn fi x a).1 zp
  rw[oi x] at q
  rw[ey,sub_eq_add_neg];exact q
 right
 refine ⟨twcost a P,tw_sum a P S sub,?_⟩
 intro x
 obtain ⟨lb,rb⟩:=(tw_local yn fi x a).2 zp
 rw[oi x] at rb
 refine ⟨lb,?_,?_⟩
 ·rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=tw_near yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,ord_div x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 clear*-v;omega
theorem zGl (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (r:K[X]) (S:Finset L) (hs:terminalSupport (ext (planeMap B.den)) ⊆ S):
 ((∑x∈S,ord x (ext (planeMap B.den)):ℤ):ℚ)<=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
 rw[<-uqq,ucW _ S hs,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap,Int.cast_natCast]
set_option maxHeartbeats 4800000 in
theorem FSW (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (fourth : ∀ S:Finset L,terminalSupport (ext (planeMap (A.secondG B))) ⊆ S->
  Bill77.FourthSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree
   (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(((((why A B ∪ terminalSupport m) ∪ terminalSupport f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S
  (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=wnJ f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 2 J x=g-g%8:=zmW 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=ucG.uCRO A B J e Jn en gPow dPow num S
 simp only[ucG.uAYe] at cuts
 obtain ⟨ht,paths⟩:=cuts
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=terminalCoordinates A B r 9:=by
  rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
   ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:planeMap (D.gj 1)≠0:=fun he =>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  have nn':planeMap Ndom≠0:=fun he =>
   nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  unfold middle nd
  rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  exact le_rfl
 have more74:((0<=12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4))\/(0<=8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16))\/(0<=6*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+21*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*0+(terminalCoordinates A B r) 9))/\
  ((240:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)->((0<=8*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-2*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+19*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-20*(terminalCoordinates A B r) 6+2*(terminalCoordinates A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+8*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))\/(0<=41*((terminalCoordinates A B r) 10/2)+41*uDegree (terminalCoordinates A B r)-82*yDegree (terminalCoordinates A B r)-11*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-41*qDegree (terminalCoordinates A B r)+100*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+3*(terminalCoordinates A B r) 5-100*(terminalCoordinates A B r) 6+41*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+85*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+97*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))\/(0<=19*((terminalCoordinates A B r) 10/2)+21*uDegree (terminalCoordinates A B r)-7*yDegree (terminalCoordinates A B r)-17*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+66*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-14*(terminalCoordinates A B r) 5-52*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+3*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)+6*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+6*0+(terminalCoordinates A B r) 9))):=by
  have gm (x:L):ord x (ext (planeMap (A.secondG B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
  have em (x:L):ord x (ext (planeMap B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den))) (by have:=gm x;clear*-this;omega) (by have:=em x;clear*-this;omega)
  have dz:=zGl A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
    (div:ord x f%4=0):2<=ord x (rationalDerivative f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have:=gm x;clear*-this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have:=em x;clear*-this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.uCEE x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
    (zero:ord x f=0):2<=ord x (rationalDerivative f/f)/\(4<=ord x (f+1)->6<=ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    clear*-a0;omega
   constructor
   ·left
    apply ac.pf2wa dn
    have pt (x:L):=jxN (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L):=juA (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
  have cp:=uAGf A B 2 J e Jn gPow dPow f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ)<=
   4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3):
   -1<=ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have:=gm x;clear*-this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.uCNX x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  rcases zKj A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·
   constructor
   ·right;left
    apply ac.pf2wb ym
    have pt (x:L):=jDt (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L):=jji (hp x) (uqy data input x (hp x)) (uBOC data input x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
  ·
   constructor
   ·right;right
    apply ac.pf2wc0 tcap fee
    have pt (x:L):=xxB (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (jfk data input x) (uA8z data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
   ·intro jfee
    right;right
    apply ac.pf2fc0 dn ym jfee tcap fee
    have pt (x:L):=xy1 (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (jfk data input x) (uA8z data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
 by_cases e0:120000<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 ·have pt (x:L):=uCGq (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE6Native77 more74.1 dn qht qe0 fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=120000:=by omega
 have more73:
  (59*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=4194400+52*(B.den.natDegree:ℤ)/\
   239*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=16777216+196*(B.den.natDegree:ℤ)/\
   48*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+8*B.den.natDegree+17*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)/\
   (63*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ)\/
    128*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=
    4194304+65*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*(B.den.natDegree:ℤ))/\
   (301*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ)\/
    2560*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=
    20971520+1923*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+52*(B.den.natDegree:ℤ)))\/
  (∀x:L,ord x (ext (planeMap (A.secondG B)))=4->ord x (ext (A.terminalY B))=1)\/
  240*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+130*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ·exact .inr (ucG.uCRP A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  ·omega
  ·omega
  ·exact .inl h
  exact .inr (.inr h.2)
 rcases more73 with ⟨e0,short76,jj,axis,step⟩|ng|jj
 ·have pt (x:L):=VDr (hp x) (uqy data input x (hp x))
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  have h76:=Int.cast_le (R:=ℚ).mpr short76
  push_cast at h76
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at h76
  have qa:F2Axis76 (terminalCoordinates A B r)
   (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases axis with ha | ha
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have qs:F2Step76 (terminalCoordinates A B r)
   (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases step with hs | hs
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have support:terminalSupport (ext (planeMap (A.secondG B))) ⊆ S:=by
   intro x hx
   simp only [S,why,Finset.mem_union,hx,true_or]
   done
  apply ac.uAE4Native77 (sites:=fourth S support) more74.1 h76 dn qht qe0 qjj qa qs
  ·have po (x:L):=uCGo (hp x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>po x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCGp (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE5Native77 more74.1 dn qht qe0
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCGn (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.uAE3Native77 more74.1 (more74.2 qjj) dn qht qe0 qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
set_option maxHeartbeats 12000000 in
theorem FW1 (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let S₀:=why A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=wnJ f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=zmW 3 (by decide) J Jn gPow x
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
   spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  apply NativeBill77.f3log73
  have hΛ:=wnJ v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=159500*(i)-154033*(v)+45750*(k)+77950*(t)-32200*(y)-31350*(w)-45750*(g)+45750*(d)+4250*(g-g%16)+3600*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e dPow hf pr dlog N.middle le_rfl
   have res:=uBRe ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply NativeBill77.f3flat73
  have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)<=terminalCoordinates A B r 16-
   (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
   rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   have bound:=ujh _ bc
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
    (utx data input.bn input.qn input.q2 input.width).2.2.2.2
   rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
   conv_rhs at bound =>
    rw[ux6,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
   have d₁:=congrArg (fun i:ℤ =>(i:ℚ)) deg
   have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
   push_cast at d₁ d₂
   change (spatialDegree (rationalDerivative (ux6 A B)):ℚ)<=(A.layer.den.natDegree:ℤ)-
    ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
   push_cast
   linarith only[d₁,d₂]
  have pt (x:L):
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J e gPow dPow df hf pr dlog).2 bc
   have res:=uBRf ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply NativeBill77.f3zero73
 have pt (x:L):
  let k:=ord x (ext A.terminalK)
  let y:=ord x (ext (A.terminalY B))
  let t:=2*ord x (ext (A.terminalD B))+y
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let i:=ucY D x
  let v:=udQ D x
  let d:=ord x (rationalDerivative f/f)
  0<=92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
   have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   omega
  have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
  have me:ord x l=N.middle:=u38 data input x m
  have sp:=uAcm data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
   obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
   rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
   omega
  have fee:=(uAFB data x J e gPow dPow df hf pr dlog).1 bc
  have res:=uBRd ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
   (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
 simp only[<-eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def u4n:ueU:=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem uAh8 {j l:ℕ} (lj:l+3<=j) (mid:4<=l):
 u4n.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=uCG7 node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,u4n,zero_mul,add_zero]
 linarith only[pr]
abbrev LongPlus77:=LongPlus
theorem LongPlus77.forget {x:ℕ->ℚ} {z db dp dt cash:ℚ}
 (h:LongPlus77 x z db dp dt cash):LongPlus x z db dp dt cash:=id h
def LongRoute77 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r:K[X]):Prop:=
 ∀ (cut pole T₀:K[X]),T₀≠0->cut≠0->pole≠0->
  (∀ data:A.TerminalData B r,um0 data cut pole T₀)->
  LongPlus77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
   cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole)
theorem LongRoute77.forget (route:LongRoute77 A B r):uoJ A B r:=by
 intro cut pole t tn cn pn moved
 exact .inl (route cut pole t tn cn pn moved).forget
private theorem uCX6 {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:64*d<=-64) (high:yDegree x=1024) (fee:(jm:ℚ)<=1)
 (pay:169*(db:ℤ)+106*dp<=53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
 {cash:ℕ} {spent:ℤ} (le:spent<=(cash:ℤ))
 (better:166*(db:ℤ)+104*dp<=52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
 (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent)
 (ext0:14*(db:ℤ)+13*dp<=(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*spent)
 (addL372:12149*(db:ℤ)+12146*dp<=(2135)*k+(10011)*(2*t+y)+(-9997)*y+(2132)*(g-w)+(-9997)*g+(10005)*i+(2)*v+(9999)*(64*d)+(10000)*jm+(1136)*spent):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL372
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  have l75:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv dn75 l75
  linarith only[cv,dn75,l75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  have l74:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv74 dn74 l74
  linear_combination cv74+(3/2)*ik+(10)*ir-(8)*ig-(2)*iw+(14)*ii+(10)*dn74+l74
 refine ⟨⟨high,?_,?_⟩,?_⟩<;>(have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]
private theorem jRt {v:K[X]} (vn:v≠0) (S:Finset L)
 (hv:terminalSupport (ext (planeMap v))⊆S):
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem privateCYn77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (hj:9<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
 (gap:yDegree (terminalCoordinates A B r)=1024):LongRoute77 A B r:=by
 intro cut pole T₀ tn cn pn moved
 let S:=((why A B ∪ terminalSupport (ext (planeMap cut))) ∪
  terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)<=1:=by
  rcases uAsr (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
  rw[ucW _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))<=-64:=by clear*-dn;omega
 have cs:=jRt cn S (Finset.subset_union_right.trans
  (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=jRt pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
  (fun x _ =>uCYk data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
  (fun x _ =>uCYl data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole S
 have gd73:=uAh8 (j:=j) (l:=6) hj (by decide)
 have zz6:=Finset.sum_le_sum (s:=S) (fun x _ =>
  urc data input cut pole T₀ (moved data) j 6 u4n 2 gd73 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
  Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at zz6
 have gd740:=uCVQ (l:=6) hj rfl
 have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
  urc data input cut pole T₀ (moved data) j 6 VNN 1 gd740 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,VNN,zero_mul,add_zero,
  Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
 have gdL372:=xvQ (l:=6) hj (by omega)
 have payL372:=Finset.sum_le_sum (s:=S) (fun x _ =>
  urc data input cut pole T₀ (moved data) j 6 qcA 1136 gdL372 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,qcA,zero_mul,add_zero,
  Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL372
 exact uCX6 ac bound gap mass pay le better zz6 pay740 payL372
private def XmY:ueU:=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem uCVm {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
 XmY.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,XmY,zero_mul,add_zero]
 have le:(if 0<g then e else 0)<=e:=by split<;>first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def Xb6:ueU:=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem uCVn {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
 Xb6.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG4 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Xb6,zero_mul,add_zero]
 linarith only[p]
private def XaZ:ueU:=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem uCVp {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=2):
 XaZ.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG5 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,XaZ,zero_mul,add_zero]
 linarith only[p]
private def VZK:ueU:=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem uCVq {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=3):
 VZK.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG6 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,VZK,zero_mul,add_zero]
 linarith only[p]
private def VV1:ueU:=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem uCVo {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3):
 VV1.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0<=g:=by
  rcases ft.cases with t|t
  ·have:=t.1;omega
  ·have:=t.1;omega
 have bound:32*(if 0<g then e else 0)<=g:=by
  have eu:=ft.st.eu
  clear*-gn gd eu
  split<;>omega
 simp only[ueU.value,VV1,zero_mul,add_zero]
 linarith only[p,bound]
private theorem uA8U {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:d<=-4) (lo:64<=yDegree x)
 (pay:76*(db:ℤ)+47*dp<=(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
 (extra:99*(db:ℤ)+62*dp<=31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
 (limit:1216*(db:ℤ)+752*dp<=384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
 {fund:ℤ} (refund:(fund:ℚ)<=cash)
 (added:(Site77.rangeBook x z/\11601*(db:ℤ)+7816*dp<=(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(fund+2*dp)/\10881*(db:ℤ)+6802*dp<=(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d/\16*(db:ℤ)+10*dp<=(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund/\96*(db:ℤ)+60*dp<=30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d/\1272*(db:ℤ)+883*dp<=(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(fund+2*dp))\/d<=-8/\46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*(fund+2*dp)/\8007*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d/\7976*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d/\196044*(db:ℤ)+196041*dp<=(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*fund/\441*(db:ℤ)+285*dp<=135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund/\116577*(db:ℤ)+77514*dp<=(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-95795)*v+(42563)*d+(521)*(fund+2*dp))
 (ext0:41*(db:ℤ)+26*dp<=(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
 (ext1:45*(db:ℤ)+28*dp<=(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(13/2)*ik+(13)*ir+(15)*ie-(15)*ig+(2)*iw+(28)*ii-(50)*iv+(13)*dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(7)*ik+(14)*ir-(15)*ie-(16)*ig+(3)*iw+(17)*ii-(56)*iv+(14)*dn74
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·rcases added with ⟨book,addL411,addL83,sa,added,l76⟩|⟨dn8,bill4831,addL118,addL121,addL449,added,m76⟩
  ·left
   refine ⟨book,?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL411
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL83
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv74:=Int.cast_le (R:=ℚ).mpr sa
    have dn74:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv74 dn74
    linear_combination cv74+(5/2)*ik+(5)*ir-(6)*ie-(6)*ig+iw+(14)*ii-(2)*iv+(5)*dn74+refund
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr l76
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  ·right
   refine ⟨?_,?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ) |>.mpr bill4831
    have hd:=Int.cast_le (R:=ℚ) |>.mpr dn8
    push_cast at cv hd
    unfold paid4831
    linear_combination cv+(13/2)*ik+20*ir-33*ie-20*ig+50*ii-36*iv+20*hd+2*refund
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL118
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL121
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL449
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr m76
   have dn:=Int.cast_le (R:=ℚ).mpr dn8
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
private def VJg:ueU:=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem uCVX {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
 VJg.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGr node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VJg,zero_mul,add_zero]
 linarith only[p]
private def VVy:ueU:=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem uCVY {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
 VVy.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGs node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VVy,zero_mul,add_zero]
 linarith only[p]
private def VIK:ueU:=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem uCVZ {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4):
 VIK.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGt node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,VIK,zero_mul,add_zero]
 linarith only[p]
private theorem uCVW {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:d<=-16) (lo:256<=yDegree x) (fee:2*(jm:ℚ)<=yDegree x+44)
 (pay:83*(db:ℤ)+52*dp<=(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
 (extra:182*(db:ℤ)+114*dp<=57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
 {fund:ℤ} (refund:(fund:ℚ)<=cash)
 (added:62*(db:ℤ)+40*dp<=19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund)
 (ext0:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*fund)
 (addL485:5441*(db:ℤ)+5438*dp<=(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*fund):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL485
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(3/2)*ik+(13)*ir-(10)*ig-(3)*iw+(58)*ii+(13)*dn74+(2)*refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def VOk:ueU:=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem uCVj {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
 VOk.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG0 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VOk,zero_mul,add_zero]
 linarith only[p]
private def VUK:ueU:=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem uCVk {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
 VUK.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG1 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VUK,zero_mul,add_zero]
 linarith only[p]
private def VIb:ueU:=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem uCVl {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5):
 VIb.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG2 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,VIb,zero_mul,add_zero]
 linarith only[p]
private theorem uCVi {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:d<=-32) (lo:512<=yDegree x) (fee:3*(jm:ℚ)<=yDegree x)
 (pay:67*(db:ℤ)+42*dp<=(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
 (extra:265*(db:ℤ)+166*dp<=83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
 {fund:ℤ} (refund:(fund:ℚ)<=cash)
 (added:39*(db:ℤ)+39*dp<=7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund)
 (addL183:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
 (addL192:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL183
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL192
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def VUT:ueU:=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem uCVf {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
 VUT.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGx node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VUT,zero_mul,add_zero]
 linarith only[p]
private def Xn4:ueU:=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem uCVg {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
 Xn4.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGy node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Xn4,zero_mul,add_zero]
 linarith only[p]
private def VKD:ueU:=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem uCVh {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6):
 VKD.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGz node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,VKD,zero_mul,add_zero]
 linarith only[p]
private theorem uCVe {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (six:Site77.rangeSix x) (dn:d<=-64) (lo:2048<=yDegree x) (fee:4*(jm:ℚ)<=yDegree x)
 (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
 (extra:1470*(db:ℤ)+922*dp<=461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
 {fund:ℤ} (refund:(fund:ℚ)<=cash)
 (added:78*(db:ℤ)+53*dp<=23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund)
 (ext0:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*fund)
 (addL228:7978*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-472)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7029)*jm)
 (addL556:12138*(db:ℤ)+12137*dp<=(2133)*k+(10004)*(2*t+y)+(-9999)*y+(2132)*(g-w)+(-9999)*g+(10002)*i+(-9999)*v+(10000)*d+(10001)*jm+(1135)*fund):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨six,?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL228
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL556
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(3/2)*ik+(13)*ir-(10)*ig-(3)*iw+(13)*ii-(14)*iv+(13)*dn74+(5/4)*fee+(4)*refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def VFo:ueU:=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem uCVs {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
 VFo.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG8 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VFo,zero_mul,add_zero]
 linarith only[p]
private def VG2:ueU:=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem uCVt {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
 VG2.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG9 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VG2,zero_mul,add_zero]
 linarith only[p]
private def VEt:ueU:=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem uCVu {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7):
 VEt.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCHA node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VEt,zero_mul,add_zero]
 linarith only[p]
private theorem uCVr {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:d<=-128) (lo:2048<=yDegree x) (fee:(jm:ℚ)<=1)
 (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
 (extra:41*(db:ℤ)+26*dp<=13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
 (added:22322*(db:ℤ)+14000*dp<=7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
 {spent:ℤ} (le:(spent:ℚ)<=cash) (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
 (q76:126*(db:ℤ)+125*dp<=(21)*k+(104)*(2*t+y)+(-99)*y+(20)*(g-w)+(-99)*g+(102)*i+(-99)*v+(100)*d+(100)*jm+(11)*(spent+2*dp)):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr q76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private def Xhs:ueU:=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem uCVb {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
 Xhs.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGu node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,Xhs,zero_mul,add_zero]
 linarith only[p]
private def XaE:ueU:=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem uCVc {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
 XaE.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGv node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,XaE,zero_mul,add_zero]
 linarith only[p]
private def VIM:ueU:=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem uCVd {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l):
 VIM.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGw node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,VIM,zero_mul,add_zero]
 linarith only[p]
private theorem uCVa {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (dn:d<=-16) (lo:4096<=yDegree x)
 (pay:35*(db:ℤ)+22*dp<=(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
 (extra:35*(db:ℤ)+22*dp<=11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
 (added:484*(db:ℤ)+304*dp<=152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
 {spent:ℤ} (le:(spent:ℚ)<=cash) (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
 (ext0:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
 (ext1:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
 (addL299:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
 (addL302:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
 (r76:4232*(db:ℤ)+4231*dp<=(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(spent+2*dp))
 (bill6921:75107*(db:ℤ)+54024*dp<=21084*k+32940*(2*t+y)+(-54021)*y+1*(g-w)
  +(-32938)*g+100000*i+(-94314)*v+32940*d+2174*(spent+2*dp)) :
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ) |>.mpr bill6921
  have hd:=Int.cast_le (R:=ℚ) |>.mpr dn
  push_cast at cv hd
  unfold paid6921
  linear_combination cv+10542*ik+32940*ir-54021*ie-iw-32937*ig+100000*ii-94314*iv+32940*hd+2174*le
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL299
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL302
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(7/2)*ik+(7)*ir-(7)*ie-(8)*ig+iw+(8)*ii-(28)*iv+(7)*dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74+(7/2)*ik+(7)*ir-(6)*ie-(8)*ig+iw+(8)*ii-(28)*iv+(7)*dn74
 refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr r76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private theorem uCcV {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
 {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
 (book:Site77.lowBook x z) (dn:d<=-2) (lo:32<=yDegree x)
 {fund:ℤ} (refund:(fund:ℚ)<=cash)
 (addL664:15061*(db:ℤ)+10686*dp<=(4245)*k+(6441)*(2*t+y)+(-3179)*y+(-130)*(g-w)+(-6426)*g+(10005)*i+(2)*v+(6429)*d+1094*(fund+2*dp))
 (plain:0<=7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
 (pay:64*(db:ℤ)+40*dp<=20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
 (variation:0<=39*k+39*(2*t+y)-77*y-7*(g-w)-36*g+100*i-100*v+39*d+65*b):
 LongPlus77 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,book,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL664
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨lo,?_,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr variation
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
theorem nativeLong77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):LongRoute77 A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·intro cut pole T₀ tn cn pn moved
  let S:=((why A B ∪ terminalSupport (ext (planeMap cut))) ∪
   terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=jRt cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=jRt pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32<=yDegree (terminalCoordinates A B r):=by
   have le:=VIR (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))<=-2:=by
   have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
    rw[ucW _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>uCG3 (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l XfO (uCcW lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,XfO,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gdL664:=xwE (l:=l) lj (by omega)
  have payL664:=Finset.sum_le_sum (s:=S) (fun x _ =>
   qN9 data input cut pole T₀ (moved data) j l qa7 1094 gdL664 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qa7,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL664
  have refund75:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have variation:=Finset.sum_le_sum (s:=S) (fun x _ =>
   zRv (hp x) lj h (u26 data input x) (uAB1 data input x))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at variation
  have book:Site77.lowBook (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
   subst l
   have sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ S:=by
    intro x hx
    simp only [S,why,Finset.mem_union,hx,true_or]
   let p77:=sitePoint77 A B j J f 0 0
   have ac77:Site77.booked (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) S p77:=by
    dsimp only [Site77.booked,p77,sitePoint77];exact ac
   have hp77 : ∀ x,(p77 x).frame true j 1:=fun x => by
    dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact hp x
   have mid77 : ∀ x,(p77 x).mid:=fun x => by
    dsimp only [Site77.Point.mid,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact uqy data input x (hp x)
   refine Site77.makeLow (p:=p77) (S:=S) (j:=j) ac77 lj hp77
    (sitePlace77 data input j J f 0 0) mid77 (by simpa only [p77,sitePoint77] using bound) ?_
   have hsp:(∑ x ∈ S,(p77 x).sp)=∑ x ∈ S,upo A B x:=by
    apply Finset.sum_congr rfl;intro x _
    dsimp only [Site77.Point.sp,Site77.Point.r,Site77.Point.w,p77,sitePoint77,upo]
   rw [hsp,uACI A B S sg]
   rfl
  exact uCcV ac book bound small refund75 payL664 plain paid variation
 by_cases special:l=6/\yDegree (terminalCoordinates A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
  exact privateCYn77 data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 let S:=((why A B ∪ terminalSupport (ext (planeMap cut))) ∪
  terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=jRt cn S (Finset.subset_union_right.trans
  (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=jRt pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w<=(2:ℤ)^l):
  (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))<=-w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
   rw[ucW _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2<=l:=by omega
 have h2:(2:ℤ)^2<=2^l:=pow_le_pow_right₀ (by decide) two
 have small:64<=yDegree (terminalCoordinates A B r):=by
  have le:=VIR (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l<=3
 ·have gd:=uCVm lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l XmY gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,XmY,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVn lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l Xb6 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,Xb6,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd73:=uCVo lj two hs
  have limit73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l VV1 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VV1,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at limit73
  have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  rcases (show l=2\/l=3 by omega) with atS|atS
  ·have gd72:=uCVp lj two atS
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l XaZ 0 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,XaZ,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uA8S (l:=l) lj (by omega)
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l FaN 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,FaN,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gd741:=uA8T (l:=l) lj (by omega)
   have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l jMe 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,jMe,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
   have gd742:=uCVR (l:=l) lj atS
   have pay742:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l VKc 1 gd742 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VKc,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay742
   have gdL83:=jow (l:=l) lj (by omega)
   have payL83:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l qBv 0 gdL83 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,qBv,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL83
   have gdL411:=xJZ (l:=l) lj (by omega)
   have payL411:=Finset.sum_le_sum (s:=S) (fun x _ =>
    qN9 data input cut pole T₀ (moved data) j l qby 1000 gdL411 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,qby,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL411
   have goodL:=jEI (l:=l) lj atS
   have payL:=Finset.sum_le_sum (s:=S) (fun x _ =>
    qN9 data input cut pole T₀ (moved data) j l qCT 22 goodL hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,qCT,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL
   have book:Site77.rangeBook (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
    subst l
    let p77:=sitePoint77 A B j J f 0 0
    have ac77:Site77.booked (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) S p77:=by
     dsimp only [Site77.booked,p77,sitePoint77];exact ac
    have hp77 : ∀ x,(p77 x).frame true j 2:=fun x => by
     dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact hp x
    have mid77 : ∀ x,(p77 x).mid:=fun x => by
     dsimp only [Site77.Point.mid,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact uqy data input x (hp x)
    exact Site77.makeRange (p:=p77) (S:=S) (j:=j) ac77 lj hp77
     (sitePlace77 data input j J f 0 0) mid77 (by simpa only [p77,sitePoint77] using bound)
   exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inl ⟨book,payL411,payL83,pay742,extra72,payL⟩) pay740 pay741
  have gd72:=uCVq lj two atS
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l VZK 4 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VZK,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have gd740:=uA8S (l:=l) lj (by omega)
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l FaN 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,FaN,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
  have gd741:=uA8T (l:=l) lj (by omega)
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l jMe 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,jMe,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
  have gdL118:=xuy (l:=l) lj (by omega)
  have payL118:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l qcD 0 gdL118 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qcD,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL118
  have gdL121:=xwP (l:=l) lj (by omega)
  have payL121:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l zZ4 0 gdL121 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,zZ4,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL121
  have gdL449:=xJp (l:=l) lj (by omega)
  have payL449:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l qbj 33334 gdL449 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qbj,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL449
  have goodM:=jIo (l:=l) lj atS
  have payM:=Finset.sum_le_sum (s:=S) (fun x _ =>
   qN9 data input cut pole T₀ (moved data) j l qCz 521 goodM hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qCz,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payM
  have pay4831:=Finset.sum_le_sum (s:=S) (fun x _ =>
   G5Long4831.qN9_u4n_l3 data input cut pole T₀ (moved data) j (by omega)
    J e Jn en gPow dPow f df (by simpa only [atS] using hf) x)
  simp only [ueU.due,ueU.value,G5Long4831.u4n_l3,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay4831
  rw [<- atS] at pay4831
  exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inr ⟨bound 8 (by rw[atS];decide),pay4831,payL118,payL121,payL449,extra72,payM⟩) pay740 pay741
 have late:4<=l:=by omega
 have h4:(2:ℤ)^4<=2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096<=yDegree (terminalCoordinates A B r)):LongPlus77 (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)
  cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole):=by
  have gd:=uCVb lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l Xhs gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,Xhs,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVc lj two late
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l XaE gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,XaE,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVd lj two late
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l VIM gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VIM,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj late
  have zz6:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at zz6
  have gd740:=uCVU (l:=l) lj late
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l VYN 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VYN,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
  have gd741:=uCVV (l:=l) lj late
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l Xd7 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,Xd7,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
  have gdL299:=xBQ (l:=l) lj (by omega)
  have payL299:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l qb6 0 gdL299 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qb6,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL299
  have gdL302:=xLY (l:=l) lj (by omega)
  have payL302:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l zWN 0 gdL302 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,zWN,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL302
  have goodR:=joI (l:=l) lj late
  have payR:=Finset.sum_le_sum (s:=S) (fun x _ =>
   qN9 data input cut pole T₀ (moved data) j l qAF 652 goodR hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qAF,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payR
  have pay6921:=Finset.sum_le_sum (s:=S) (fun x _ =>
   qN9 data input cut pole T₀ (moved data) j l G5LongBill.qG5_6921 2174
    (G5LongBill.g5_q6921_good lj late) hl lj J e Jn en gPow dPow f df hf x)
  simp only [ueU.due,ueU.value,G5LongBill.qG5_6921,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay6921
  exact uCVa ac (bound 16 h4) h paid uju extra72 refund73 zz6 pay740 pay741 payL299 payL302 payR pay6921
 by_cases at4:l=4
 ·rcases uBj7 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVX lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l VJg gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VJg,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVY lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l VVy gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VVy,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVZ lj two at4
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l VIK 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VIK,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVS lj at4
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l VSC 2 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VSC,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gdL485:=xL8 (l:=l) lj (by omega)
   have payL485:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l zZc 909 gdL485 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,zZc,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL485
   exact uCVW ac (bound 16 h4) lo mass paid uju refund72 extra72 pay740 payL485
  exact wide up
 have h5:(2:ℤ)^5<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases uBj8 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVj lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l VOk gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VOk,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVk lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l VUK gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VUK,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVl lj two at5
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l VIb 5 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VIb,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gdL183:=xBB (l:=l) lj (by omega)
   have payL183:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l qaP 0 gdL183 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,qaP,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL183
   have gdL192:=xFj (l:=l) lj (by omega)
   have payL192:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l zZn 0 gdL192 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,zZn,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL192
   exact uCVi ac (bound 32 h5) lo mass paid uju refund72 extra72 payL183 payL192
  exact wide up
 have h6:(2:ℤ)^6<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases uAsr (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=uCVf lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l VUT gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VUT,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVg lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l Xn4 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,Xn4,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVh lj two at6
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l VKD 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,VKD,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVT lj at6
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l Xck 4 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,Xck,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gdL228:=xvy (l:=l) lj (by omega)
   have payL228:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l zVO 0 gdL228 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,zVO,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL228
   have gdL556:=xC4 (l:=l) lj (by omega)
   have payL556:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l zYM 1135 gdL556 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,zYM,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL556
   have six:Site77.rangeSix (terminalCoordinates A B r):=by
    subst l
    let p77:=sitePoint77 A B j J f 0 0
    have ac77:Site77.booked (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) S p77:=by
     dsimp only [Site77.booked,p77,sitePoint77];exact ac
    have hp77 : ∀ x,(p77 x).frame true j 6:=fun x => by
     dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact hp x
    have mid77 : ∀ x,(p77 x).mid:=fun x => by
     dsimp only [Site77.Point.mid,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact uqy data input x (hp x)
    exact Site77.makeRangeSix (p:=p77) (S:=S) (j:=j) ac77 lj hp77
     (sitePlace77 data input j J f 0 0) mid77 (by simpa only [p77,sitePoint77] using bound 64 (by decide))
   exact uCVe ac six (bound 64 h6) lo mass paid uju refund72 extra72 pay740 payL228 payL556
  exact wide up
 have h7:(2:ℤ)^7<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases uBj4 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have at7:l=7:=by
   have le:=VIR (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=uCVs lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l VFo gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VFo,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVt lj two at7
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l VG2 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VG2,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVu lj two at7
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
   utD data input cut pole T₀ (moved data) j l VEt gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,VEt,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj (by omega)
  have zz6:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at zz6
  have goodQ:=jn0 (l:=l) lj at7
  have payQ:=Finset.sum_le_sum (s:=S) (fun x _ =>
   qN9 data input cut pole T₀ (moved data) j l qyW 11 goodQ hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,qyW,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payQ
  exact uCVr ac (bound 128 h7) lo.ge mass paid uju extra72 refund73 zz6 payQ
 exact wide up
theorem uCYn (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (hj:9<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
 (gap:yDegree (terminalCoordinates A B r)=1024):uoJ A B r:=by
 exact (privateCYn77 data input j J e Jn en gPow dPow df₂ hj f df hf gap).forget
theorem FgFRoute77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):uoJ A B r:=by
 exact (nativeLong77 data input j J e Jn en gPow dPow df₂ l hl lj f df hf).forget
theorem FgF (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):NativeBill77 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 exact .inr (FgFRoute77 data input j J e Jn en gPow dPow df₂ l hl lj f df hf)
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
/-- The order inequalities used by the small branch hold pointwise,
including after enlarging its accounting support. -/
structure SmallSites77 (data : A.TerminalData B r) (j : ℕ) (J : K[X]) : Prop where
 rows : ∀ x:L,
 let i:=ucY D x
 let b:=uem D x
 let v:=udQ D x
 let k:=ord x (ext A.terminalK)
 let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
 let e₀:=ord x (ext (A.terminalY B))
 let g:=ord x (ext (planeMap (A.secondG B)))
 let w:=g-ord x (ext R)
 let a:=ord x (ext (planeMap (D.gj 2)))
 let c:=uf0 j J x
 let mid:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 (j=0->0<=613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid)/\
 (j=1->0<=154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a)/\
 (j=2->(∃ f:EL,rho data=f^2)->0<=43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2))
 place : ∀ x,(sitePoint77 A B j J 0 0 0 x).place
 booked : ∀ S:Finset L,why A B ⊆ S->
  Site77.booked (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree S
   (sitePoint77 A B j J 0 0 0)
/-- Same support for the terminal account and the logarithmic derivative.
The two auxiliary orders may be specialized by a subsequent route. -/
structure LogSites77 (data : A.TerminalData B r) (strong : Bool) (j l : ℕ)
 (J:K[X]) (f:EL):Prop where
 sites : ∀ (χ δ : EL) (x:L),let p:=sitePoint77 A B j J f χ δ x
  p.frame strong j l/\p.place/\p.mid
 charge : ∀ (χ δ : EL) (S:Finset L),why A B ⊆ S->
  terminalSupport (rationalDerivative f/f) ⊆ S->
  let p:=sitePoint77 A B j J f χ δ
  Site77.booked (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree S p/\
   (∑ x ∈ S,(p x).D)<=0
theorem logSites77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (st:Bool) (j l:ℕ) (jl:l+1<=j) (jj:2<=j) (val:st=true->l+2<=j)
 (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂ : (J*e).derivative ≠ 0)
 (f:EL) (df:rationalDerivative f ≠ 0) (hf:rho data=f^(2^l)) :
 LogSites77 data st j l J f:=by
 constructor
 ·intro χ δ x
  have ft:=flex_frame st data input j l jl jj val J e Jn en gPow dPow f df hf x
  refine ⟨?_,sitePlace77 data input j J f χ δ x,?_⟩
  ·dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,sitePoint77]
   exact ft
  ·dsimp only [Site77.Point.mid,Site77.Point.r,Site77.Point.w,sitePoint77]
   exact uqy data input x ft
 ·intro χ δ S cover support
  dsimp only [Site77.booked,sitePoint77]
  exact ⟨account data input j J e Jn en gPow dPow df₂ S cover,
   wnJ f (Z5.nz df) df S support⟩
theorem qh2Native77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0)
 (sm:j<=1\/(j=2/\∃ f:EL,rho data=f^2)) :
  SmallSites77 data j J/\NativeBill77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 refine ⟨?_,qh2 data input j J e Jn en gPow dPow df₂ sm⟩
 refine ⟨xGD data input j J e Jn en gPow dPow,sitePlace77 data input j J 0 0 0,?_⟩
 intro S hs
 dsimp only [Site77.booked,sitePoint77]
 exact account data input j J e Jn en gPow dPow df₂ S hs
theorem FSWNative77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (fourth : ∀ S:Finset L,terminalSupport (ext (planeMap (A.secondG B))) ⊆ S->
  Bill77.FourthSites77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree
   (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S)) :
  LogSites77 data true 2 0 J f/\NativeBill77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 refine ⟨?_,FSW data input J e Jn en gPow dPow df₂ f df hf fourth⟩
 exact logSites77 data input true 2 0 (by omega) (by omega) (by intro;omega)
  J e Jn en gPow dPow df₂ f df hf
theorem FW1Native77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)) :
  LogSites77 data true 3 0 J f/\NativeBill77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 refine ⟨?_,FW1 data input J e Jn en gPow dPow df₂ f df hf⟩
 exact logSites77 data input true 3 0 (by omega) (by omega) (by intro;omega)
  J e Jn en gPow dPow df₂ f df hf
theorem FgFNative77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) :
  LogSites77 data true j l J f/\uoJ A B r:=by
 refine ⟨?_,FgFRoute77 data input j J e Jn en gPow dPow df₂ l hl lj f df hf⟩
 exact logSites77 data input true j l (by omega) (by omega) (by intro;omega)
  J e Jn en gPow dPow df₂ f df hf
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
