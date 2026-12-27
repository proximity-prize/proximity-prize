import Mathlib.Tactic.Linarith
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem compatibleMain67x0 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=0*H) (pos:0<H) :
  (4*t=0*H∧R0):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x1 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=1*H) (pos:0<H) :
  (4*t=1*H∧R1):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x2 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=2*H) (pos:0<H) :
  (4*t=2*H∧R2):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x3 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=3*H) (pos:0<H) :
  (4*t=3*H∧R3):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x4 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=4*H) (pos:0<H) :
  (4*t=4*H∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x5 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=5*H) (pos:0<H) :
  (4*t=5*H∧R5):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleMain67x6 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=6*H) (pos:0<H) :
  (4*t=6*H∧R6):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega

theorem compatibleMain67x7 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:7*H≤4*t) (pos:0<H) :
  (7*H≤4*t∧R7):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h

theorem compatibleZero67x0 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:t=0) (pos:0<H) :
  (t=0∧R0) ∨ (t=0∧R1):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleZero67x1 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t=H) (pos:0<H) :
  (4*t=H∧R2) ∨ (4*t=H∧R3):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleZero67x2 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t=2*H) (pos:0<H) :
  (2*H≤4*t∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleZero67x3 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:3*H≤4*t) (pos:0<H) :
  (2*H≤4*t∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleZero67x4 {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t≤ -H) (pos:0<H) :
  (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (h))

theorem compatibleFar67x0 {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:4*t≤0) (pos:0<H) :
  (4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1):=by
 rcases allRows with h|h|h|h
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleFar67x1 {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:4*t=H) (pos:0<H) :
  (0≤4*t∧4*t≤H∧R1):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega

theorem compatibleFar67x2 {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:2*H≤4*t) (pos:0<H) :
  (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (h)

theorem compatibleFar67x3 {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:5*H≤4*t) (pos:0<H) :
  (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h

theorem compatibleFar67x4 {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:7*H≤4*t) (pos:0<H) :
  (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h


theorem sharedNear67 {G H L xNear a b M R:ℤ}
 (u:a≤M∨b≤M) (v:M-H≤L) (w:M-2*H≤xNear) (q:4*G-H<M→4*G≤L∧4*G≤M)
 (u':a≤R∨b≤R) (v':R-H≤L) (w':R-2*H≤xNear) (q':4*G-H<R→4*G≤L∧4*G≤R) :
 ∃ U:ℤ,(a≤U∨b≤U)∧U-H≤L∧U-2*H≤xNear∧(4*G-H<U→4*G≤L∧4*G≤U)∧U≤M∧U≤R:=by
 rcases le_total M R with h|h
 ·exact ⟨M,u,v,w,q,le_rfl,h⟩
 ·exact ⟨R,u',v',w',q',h,le_rfl⟩

theorem alignedNearPsi67 {H L xNear yNear wNear M R U:ℤ}
 (f:(M≤H∧-5*H≤yNear) ∨ (M≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear) ∨ (M≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear) ∨ (4*H≤L∧3*H≤xNear∧9*H≤yNear))
 (s:(R≤H∧-4*H≤wNear) ∨ (R≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear) ∨ (R≤3*H∧2*H≤L∧H≤xNear∧0*H≤wNear) ∨ (4*H≤L∧3*H≤xNear∧6*H≤wNear)) (m:U≤M) (r:U≤R) (pos:0<H):
  ((U≤H∧-5*H≤yNear)∧(U≤H∧-4*H≤wNear)) ∨
  ((U≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear)∧(U≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear)) ∨
  ((U≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear)∧(U≤3*H∧2*H≤L∧H≤xNear∧0*H≤wNear)) ∨
  ((4*H≤L∧3*H≤xNear∧9*H≤yNear)∧(4*H≤L∧3*H≤xNear∧6*H≤wNear)):=by
 rcases f with f|f|f|f <;> rcases s with s|s|s|s
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; right; refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> omega

theorem alignedNearAux67 {H L xNear yNear wNear M R U:ℤ}
 (f:(M≤H∧-5*H≤yNear) ∨ (M≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear) ∨ (M≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear) ∨ (4*H≤L∧3*H≤xNear∧9*H≤yNear))
 (s:(R≤H∧-2*H≤wNear) ∨ (R≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear) ∨ (R≤3*H∧2*H≤L∧H≤xNear∧3*H≤wNear) ∨ (4*H≤L∧3*H≤xNear∧15*H≤wNear)) (m:U≤M) (r:U≤R) (pos:0<H):
  ((U≤H∧-5*H≤yNear)∧(U≤H∧-2*H≤wNear)) ∨
  ((U≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear)∧(U≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear)) ∨
  ((U≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear)∧(U≤3*H∧2*H≤L∧H≤xNear∧3*H≤wNear)) ∨
  ((4*H≤L∧3*H≤xNear∧9*H≤yNear)∧(4*H≤L∧3*H≤xNear∧15*H≤wNear)):=by
 rcases f with f|f|f|f <;> rcases s with s|s|s|s
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; right; refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
