import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.Narrow73
theorem zero0 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:t=0) (hp:0<H) :
  (t=0 ∧ P0) ∨ (t=0 ∧ P1):=by
 rcases s with e|e|e|e|e|e|e|e
 ·exact Or.inl e
 ·exact Or.inr (e)
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero1 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t=H) (hp:0<H) :
  (4*t=H ∧ P2) ∨ (4*t=H ∧ P3):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact Or.inl e
 ·exact Or.inr (e)
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero2 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t=2*H) (hp:0<H) :
  (2*H≤4*t ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero3 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:3*H≤4*t) (hp:0<H) :
  (2*H≤4*t ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero4 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t≤ -H) (hp:0<H) :
  (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact Or.inl e
 ·exact Or.inr (Or.inl e)
 ·exact Or.inr (Or.inr (e))
theorem main0 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=0*H) (hp:0<H) :
  (4*t=0*H ∧ P0):=by
 rcases s with e|e|e|e|e|e|e|e
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main1 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=1*H) (hp:0<H) :
  (4*t=1*H ∧ P1):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main2 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=2*H) (hp:0<H) :
  (4*t=2*H ∧ P2):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main3 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=3*H) (hp:0<H) :
  (4*t=3*H ∧ P3):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main4 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=4*H) (hp:0<H) :
  (4*t=4*H ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main5 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=5*H) (hp:0<H) :
  (4*t=5*H ∧ P5):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main6 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=6*H) (hp:0<H) :
  (4*t=6*H ∧ P6):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
theorem main7 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:7*H≤4*t) (hp:0<H) :
  (7*H≤4*t ∧ P7):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
end ProximityPrize.SubmissionBinaryLower.Narrow73
