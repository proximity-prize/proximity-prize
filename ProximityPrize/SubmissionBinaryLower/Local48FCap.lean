import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e



theorem near48F (hm : 0≤ m) (hi : 0≤ i ∧ i≤ e ∧ e≤1) (ha : 0≤ a)
    (hy : 0≤ y ∧ y≤1) (fee : a≤4*d+3*y+i) (bs : 0≤ b ∧ b≤ i) (hz : 0≤ zd)
    (hn : 0≤ H) (hc : H+i≤1) (even : (k+2*a)%4=0)
    (kd : 2*((m+1)/2)-2*i ≤ k)
    (root0 : m=0 → -a-3*i-1+e ≤ 4*R) (rl : -m-2*i-2*a ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R) (boost : b=1 → (a=0 ∨ 0< m) → m+1≤ k+2*i)
    (br : 12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H < 0)
    (angle : (k+4*H-2*a-4*R)%8=0) (tilt : (o+2*g-l-2*a-4*R)%8=0)
    (go : (g-zd)%4=0) (ho : o=2*d+y) (eq : l=2*Z-o)
    (h : Z≤ -(zd+R)) (pos : 0< Z)
    (rate : 4*Z≤2*m+a+3*i+1-y ∨ Z≤ m+i) : False := by
  let D := k+2*i-m
  let w := -R-Z-zd
  have H0 : 0≤ w := by unfold w; clear * - h; omega
  have cd : 0≤ D := by unfold D; clear * - kd; omega
  have hb : b=1 → (a=0 ∨ 0< m) → 1≤ D := by unfold D; clear * - boost; omega
  have pd : -i≤ d := by clear * - fee hi hy ha; omega
  have apt : a%2≤ a := by clear * - ha; omega
  have loose : 48*(D-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0 ∨
      12*(D-b)+i+a+3*d-2*y-2*(a%2)+5*w+6*zd+H<0 := by
    unfold D w
    clear * - rate br rl
    rcases rate with x|x
    · left; omega
    · right; omega
  have no : (D-b<0 ∧ b=1 ∧ D=0 ∧ i=1 ∧ m=0 ∧ k= -2 ∧ H=0) ∨ b≤ D := by
    by_cases q : b≤ D
    · exact .inr q
    · left
      have bt : b=1 := by clear * - q cd bs hi; omega
      have mt : m=0 := by clear * - q cd bs hi hm hb bt; omega
      unfold D at q cd ⊢
      clear * - q cd bs hi mt hc hn; omega
  rcases no with ⟨neg,b1,d0,i1,m0,k2,h0⟩|ok
  · have cr : -a-3≤4*R := by have v := root0 m0; clear * - v i1 hi; omega
    have ban : 3≤ a := by
      clear * - ha i1 m0 k2 even one b1 pos hz h; omega
    have mini : 3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24 := by
      unfold w; clear * - cr br m0 k2 i1 b1 h0; omega
    have small : a≤13 ∧ zd=0 ∧ R= -Z := by
      unfold w at mini H0
      clear * - mini ban hz H0 hy fee i1; omega
    obtain ⟨le,u0,r0⟩ :=small
    have forced : a=9 ∧ Z=3 := by
      clear * - br cr k2 h0 r0 u0 b1 i1 ban le fee hy pos angle even
      grind (liaSteps := 700) -ring
    clear * - forced eq ho tilt go u0 r0 br k2 i1 b1 h0 fee hy
    omega
  · rcases loose with lo|lo
    · have data : D=b ∧ m≤1 ∧ a≤12 ∧ zd≤5 := by
        clear * - lo ok hm hi ha hy fee hn hz
        grind (liaSteps := 700) -ring
      unfold D at data
      have cases : (m=0 ∧ i=0 ∧ b=0 ∧ k=0) ∨ (m=0 ∧ i=1 ∧ b=0 ∧ k= -2) ∨
          (m=1 ∧ i=1 ∧ b=1 ∧ k=0) := by
        clear * - data even kd hm hi bs
        grind (liaSteps := 500) -ring
      clear * - cases data hm hi ha hy fee bs hn hc even kd root0 rl br h pos rate hz eq tilt go ho
      rcases cases with c|c|c
      · clear * - c data hi ha hy fee hn even root0 rl br h pos rate hz
        grind (liaSteps := 1000) -ring
      · have forced : a=1 ∧ y=1 ∧ Z=1 ∧ R= -1 ∧ zd=0 := by
          clear * - c data hi ha hy fee hn even root0 rl br h pos rate hz
          grind (liaSteps := 1000) -ring
        clear * - forced eq tilt go ho; omega
      · clear * - c data hi ha hy fee hn even rl br h pos rate hz
        grind (liaSteps := 1000) -ring
    · have d0 : b=D ∧ w=0 ∧ zd=0 ∧ a≤5 := by
        clear * - lo hm ok H0 hz ha fee pd hi hy hn apt
        grind (liaSteps := 500) -ring
      have ze : Z= -R ∧ zd=0 ∧ k=b-2*i+m := by
        unfold D w at d0; clear * - d0; omega
      have bound : m≤3 := by
        clear * - ze br rl h ha fee hy hn apt hi hz d0; omega
      have tight : 2*o+2*Z-2*a=8*((o+Z-a)/4) := by
        clear * - ze tilt ho eq go; omega
      obtain ⟨_,_,_,small⟩:=d0
      clear * - bound small ze hm hi ha hy fee bs hn hc even kd root0 rl br angle ho pos tight
      by_cases mm : m=0
      · by_cases it : i=0 <;> grind (liaSteps := 900) -ring
      by_cases it : i=0
      · grind (liaSteps := 900) -ring
      clear * - bound small ze hm hi ha hy fee bs hn even kd rl br pos mm it
      have mi : m=1 := by grind (liaSteps := 800) -ring
      have a4 : a=0 ∨ a=2 ∨ a=4 := by clear * - small ze mi it hi bs kd even ha; omega
      rcases a4 with u|u|u <;> grind (liaSteps := 800) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
