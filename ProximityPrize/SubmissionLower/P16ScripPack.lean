import ProximityPrize.SubmissionLower.P16HingeBundle

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

namespace Pine71.Swell
open Banner Biv Contact Census Koala73.Geometry Koala73.Loom Tests

-- Each block stores the stride, right endpoint and one maximizing order.
-- The original sequenceOK check verifies the reconstructed charge at every order.
def scannedBlocks (b u a w : ℕ) : ℕ → ℕ → List Block
  | 0, _ => []
  | n+1, code =>
    let e := code % 8192
    let j := (code / 8192) % 16777216
    let i := (code / 137438953472) % 128
    let m := (e * (j+47234) + j + 131071*(a-b) + 178304) / 178305
    let fee := costFast a w (m-e*i) - costFast (a-b) (w-u) (m-(e+1)*i)
    ⟨m,e,j,fee⟩ :: scannedBlocks b u a w n (code / 17592186044416)

def readPacket (b u a w l c d n code top : ℕ) : Packet :=
  ⟨a,w,l,c,d,scannedBlocks b u a w n code,top⟩

-- Round a Newton step for A*y^2 - B*y + D - C to an integer.
def tierStep (A B C D y : ℕ) : ℕ :=
  (A*y*y+C-D)/(2*A*y-B)+1

-- The low bit chooses the active charge and the other bits encode an upper
-- estimate.  quotesOK checks the result against both inequalities.
def tierLevel (p m n e t k hint : ℕ) : ℕ :=
  let x := k+1
  let K := 1031*k
  let A := p*x
  let B := 1031*(m+n*x)
  let U := 1031*m*x
  let F := if hint%2=0 then 1 else e
  let V := if hint%2=0 then 0 else U*t
  let C := if hint%2=0 then U*47234 else 0
  let step := tierStep (A*F) ((A*K+B)*F+V) C (B*K*F)
  step (step (step (step (hint/2*524288))))

def readTier (b u p : ℕ) (z : Packet) (code : ℕ) : Tiers :=
  let i := z.w/3
  let j := 2*z.w/3
  let level := tierLevel p (plainBoth b u z.a z.w z.l) (plainDrift b u z.l) z.d (hazard u)
  let cut0 := code/1%4096
  let val0 := level (u*(i/3)/6) cut0
  let cut1 := code/4096%4096
  let val1 := if cut1 = 0 then val0 else level (u*(2*i/3)/6) cut1
  let cut2 := code/16777216%4096
  let val2 := if cut2 = 0 then val1 else level (u*i/6) cut2
  let cut3 := code/68719476736%4096
  let val3 := if cut3 = 0 then val2 else level (u*(i+i/3)/6) cut3
  let cut4 := code/281474976710656%4096
  let val4 := if cut4 = 0 then val3 else level (u*(i+2*i/3)/6) cut4
  let cut5 := code/1152921504606846976%4096
  let val5 := if cut5 = 0 then val4 else level (u*j/6) cut5
  let cut6 := code/4722366482869645213696%4096
  let val6 := if cut6 = 0 then val5 else level (u*(j+i/3)/6) cut6
  let cut7 := code/19342813113834066795298816%4096
  let val7 := if cut7 = 0 then val6 else level (u*(j+2*i/3)/6) cut7
  let cut8 := code/79228162514264337593543950336%4096
  let val8 := if cut8 = 0 then val7 else level (u*z.w/6) cut8
  ⟨val0,val1,val2,val3,val4,val5,val6,val7,val8⟩

def readLevels (b u c v x y : ℕ) : List Packet → ℕ → List (Tiers × Tiers)
  | [], _ => []
  | z::zs, code =>
    (readTier b u x z code,readTier c v y z (code/324518553658426726783156020576256)) ::
      readLevels b u c v x y zs (code/105312291668557186697918027683670432318895095400549111254310977536)

theorem readPrice {b u n c v p : ℕ} {zs : List Packet} (x y code : ℕ)
    (hr : sequenceOK (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : quotesOK b u c v x y zs (readLevels b u c v x y zs code)=true := by decide +kernel)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p := by decide +kernel) :
    JointPlan b u n c v p := packetPrice hr hf hc
end Pine71.Swell
