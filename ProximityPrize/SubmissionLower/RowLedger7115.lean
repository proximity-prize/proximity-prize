import ProximityPrize.SubmissionLower.QuickOrdinary
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Prefix
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

/-- Polynomial prefixes of the six moments for the ordinary row volume.
The argument of num is the exponent 2c + 3d, giving period six. -/
def m0 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => (60+k*(180+k*180))
    | 1 => (60+k*(240+k*180))
    | 2 => (120+k*(300+k*180))
    | 3 => (180+k*(360+k*180))
    | 4 => (240+k*(420+k*180))
    | _ => (300+k*(480+k*180))

theorem m0_step (t : ℕ) : m0 (t+1) = m0 t+60*(num t) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m0,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def m1 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => k*(210+k*(630+k*720))
    | 1 => k*(270+k*(990+k*720))
    | 2 => (120+k*(750+k*(1350+k*720)))
    | 3 => (300+k*(1290+k*(1710+k*720)))
    | 4 => (540+k*(1890+k*(2070+k*720)))
    | _ => (840+k*(2550+k*(2430+k*720)))

theorem m1_step (t : ℕ) : m1 (t+1) = m1 t+60*(num t*t) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m1,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def m2 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => k*(150+k*(1290+k*(2880+k*3240)))
    | 1 => k*(210+k*(2010+k*(5040+k*3240)))
    | 2 => (240+k*(1890+k*(5610+k*(7200+k*3240))))
    | 3 => (780+k*(4590+k*(9930+k*(9360+k*3240))))
    | 4 => (1740+k*(8430+k*(14970+k*(11520+k*3240))))
    | _ => (3240+k*(13530+k*(20730+k*(13680+k*3240))))

theorem m2_step (t : ℕ) : m2 (t+1) = m2 t+60*(num t*t*t) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m2,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def m3 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => (60+k*(210+k*(270+k*120)))
    | 1 => (60+k*(270+k*(330+k*120)))
    | 2 => (120+k*(390+k*(390+k*120)))
    | 3 => (240+k*(570+k*(450+k*120)))
    | 4 => (300+k*(690+k*(510+k*120)))
    | _ => (420+k*(870+k*(570+k*120)))

theorem m3_step (t : ℕ) : m3 (t+1) = m3 t+60*(num t*(t%2+num t)) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m3,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def m4 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => k*(240+k*(840+k*(1140+k*540)))
    | 1 => k*(300+k*(1260+k*(1500+k*540)))
    | 2 => (120+k*(900+k*(2100+k*(1860+k*540))))
    | 3 => (480+k*(2160+k*(3360+k*(2220+k*540))))
    | 4 => (720+k*(3000+k*(4320+k*(2580+k*540))))
    | _ => (1320+k*(4620+k*(5700+k*(2940+k*540))))

theorem m4_step (t : ℕ) : m4 (t+1) = m4 t+60*(num t*(t%2+num t)*t) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m4,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def m5 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-1)/6
    match (t-1)%6 with
    | 0 => k*(148+k*(1560+k*(4220+k*(5400+k*2592))))
    | 1 => k*(208+k*(2340+k*(7100+k*(7560+k*2592))))
    | 2 => (240+k*(2128+k*(7620+k*(12860+k*(9720+k*2592)))))
    | 3 => (1320+k*(8068+k*(18960+k*(21500+k*(11880+k*2592)))))
    | 4 => (2280+k*(12868+k*(27840+k*(28700+k*(14040+k*2592)))))
    | _ => (5280+k*(24568+k*(44460+k*(38780+k*(16200+k*2592)))))

theorem m5_step (t : ℕ) : m5 (t+1) = m5 t+60*(num t*(t%2+num t)*t*t) := by
  by_cases ht : t=0
  · subst t; decide
  generalize hk : (t-1)/6=k
  generalize hr : (t-1)%6=r
  have hu : r<6 := by omega
  interval_cases r
  · have he : t = (k*6+1) := by omega
    have hu : t-1 = k*6+0 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 1 := by omega
    have hx : num t = k := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+2) := by omega
    have hu : t-1 = k*6+1 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 2 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+3) := by omega
    have hu : t-1 = k*6+2 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 3 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+4) := by omega
    have hu : t-1 = k*6+3 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 4 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+5) := by omega
    have hu : t-1 = k*6+4 := by omega
    have hn : t/6 = k := by omega
    have hm : t%6 = 5 := by omega
    have hx : num t = k+1 := by unfold num; omega
    have hp : t%2 = 1 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring
  · have he : t = (k*6+6) := by omega
    have hu : t-1 = k*6+5 := by omega
    have hn : t/6 = k+1 := by omega
    have hm : t%6 = 0 := by omega
    have hx : num t = k+2 := by unfold num; omega
    have hp : t%2 = 0 := by omega
    simp only [m5,Nat.succ_ne_zero,ht,if_false,Nat.add_sub_cancel,hk,hr,hn,hm,hx,hp]
    try rw [he]
    ring

def vol0 (a w t : ℕ) :=
  let l := 2*a+1-w
  (w+1)*(l*m0 t+m3 t) - (l*m1 t+m4 t)

def vol1 (a w t : ℕ) :=
  let l := 2*a+1-w
  (w+1)*(l*m1 t+m4 t) - (l*m2 t+m5 t)

def basic (a w t : ℕ) := (w+1-t)*num t*(2*a+1-w+(t%2+num t))

theorem vol0_eq (a w t : ℕ) (ht : t≤w+1) :
    vol0 a w t = 60 * ∑ i ∈ range t, basic a w i := by
  let l := 2*a+1-w
  have hu (s : ℕ) (hs : s≤w+1) :
      (w+1)*(l*m0 s+m3 s) = (l*m1 s+m4 s) + 60 * ∑ i ∈ range s, basic a w i := by
    induction s with
    | zero => simp [m0,m1,m3,m4]
    | succ s ih =>
      rw [sum_range_succ,m0_step,m1_step,m3_step,m4_step,mul_add 60,basic]
      change _ = _ + (_ + 60*((w+1-s)*num s*(l+(s%2+num s))))
      have he := Nat.sub_add_cancel (by omega : s≤w+1)
      linear_combination (norm := ring) ih (by omega) + 60*num s*(l+(s%2+num s))*he.symm
  dsimp only [vol0]
  rw [hu t ht]; dsimp [l]; omega

theorem vol1_eq (a w t : ℕ) (ht : t≤w+1) :
    vol1 a w t = 60 * ∑ i ∈ range t, basic a w i*i := by
  let l := 2*a+1-w
  have hu (s : ℕ) (hs : s≤w+1) :
      (w+1)*(l*m1 s+m4 s) = (l*m2 s+m5 s) + 60 * ∑ i ∈ range s, basic a w i*i := by
    induction s with
    | zero => simp [m1,m2,m4,m5]
    | succ s ih =>
      rw [sum_range_succ,m1_step,m2_step,m4_step,m5_step,mul_add 60,basic]
      change _ = _ + (_ + 60*((w+1-s)*num s*(l+(s%2+num s))*s))
      have he := Nat.sub_add_cancel (by omega : s≤w+1)
      linear_combination (norm := ring) ih (by omega) + 60*num s*(l+(s%2+num s))*s*he.symm
  dsimp only [vol1]
  rw [hu t ht]; dsimp [l]; omega

theorem basic_eq (ha : w ≤ a) (hq : q≤t) :
    basic a w (t-q) = 2*(Banner.row a w q t).card := by
  have hh := plainEval_eq ha q t
  rw [plainEval,if_pos hq] at hh
  dsimp only at hh
  unfold basic
  rw [show 2*a+1-w+((t-q)%2+num (t-q)) = 2*a+1+(t-q)%2+num (t-q)-w by omega]
  omega

def row0 (a w q t : ℕ) := vol0 a w (min (t-q) (w+1))
def row1 (a w q t : ℕ) :=
  vol1 a w (min (t-q) (w+1)) + q*row0 a w q t

theorem outside (ha : w≤a) (hh : t<q ∨ w<t-q) : (Banner.row a w q t).card = 0 := by
  have hv := plainEval_eq ha q t
  unfold plainEval at hv
  split at hv
  · dsimp only at hv
    rw [show w+1-(t-q)=0 by omega,zero_mul,zero_mul,mul_zero] at hv
    omega
  omega

theorem row0_eq (ha : w≤a) (q t : ℕ) :
    row0 a w q t = 120 * ∑ i ∈ range t, (Banner.row a w q i).card := by
  induction t with
  | zero => simp [row0,vol0,m0,m1,m3,m4]
  | succ t ih =>
    rw [sum_range_succ,mul_add,←ih]
    by_cases hin : t<q ∨ w<t-q
    · rw [outside ha hin]; unfold row0
      rw [show min (t+1-q) (w+1)=min (t-q) (w+1) by omega];ring
    unfold row0
    rw [min_eq_left (by omega : t+1-q ≤ w+1),min_eq_left (by omega : t-q≤w+1),
      vol0_eq _ _ _ (by omega),vol0_eq _ _ _ (by omega),show t+1-q=t-q+1 by omega,
      sum_range_succ,basic_eq ha (by omega : q≤t)]
    ring

theorem row1_eq (ha : w≤a) (q t : ℕ) :
    row1 a w q t = 120 * ∑ i ∈ range t, (Banner.row a w q i).card*i := by
  induction t with
  | zero => simp [row1,row0,vol0,vol1,m0,m1,m2,m3,m4,m5]
  | succ t ih =>
    rw [sum_range_succ,mul_add,←ih]
    by_cases hin : t<q ∨ w<t-q
    · rw [outside ha hin]; unfold row1 row0
      rw [show min (t+1-q) (w+1)=min (t-q) (w+1) by omega];ring
    unfold row1
    rw [row0_eq ha,row0_eq ha,sum_range_succ,min_eq_left (by omega : t+1-q ≤ w+1),
      min_eq_left (by omega : t-q≤w+1), vol1_eq _ _ _ (by omega),vol1_eq _ _ _ (by omega),
      show t+1-q=t-q+1 by omega,sum_range_succ,basic_eq ha (by omega : q≤t)]
    have he := Nat.sub_add_cancel (by omega : q≤t)
    linear_combination (norm := ring) 120*(Banner.row a w q t).card*he

def cum0 (a w b u q t : ℕ) := row0 a w 0 t - row0 (a-b) (w-u) q t
def cum1 (a w b u q t : ℕ) := row1 a w 0 t - row1 (a-b) (w-u) q t
def Valid (a w b u q : ℕ) :=
  w≤a ∧ w-u≤a-b ∧ b≤a ∧ u≤w ∧ q≤u ∧ ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b

theorem cum0_eq (h : Valid a w b u q) (t : ℕ) :
    cum0 a w b u q t = 120 * ∑ i ∈ range t, count a w b u q i := by
  obtain ⟨ha,ht,hb,hu,hq,he⟩ := h
  rw [cum0,row0_eq ha,row0_eq ht,←Nat.mul_sub]
  simp_rw [← count_eq ha ht,Banner.increment]
  rw [Finset.sum_tsub_distrib (range t) (fun i _ => shift_order hb hu hq he i)]

theorem cum1_eq (h : Valid a w b u q) (t : ℕ) :
    cum1 a w b u q t = 120 * ∑ i ∈ range t, count a w b u q i*i := by
  obtain ⟨ha,ht,hb,hu,hq,he⟩ := h
  rw [cum1,row1_eq ha,row1_eq ht,←Nat.mul_sub]
  simp_rw [← count_eq ha ht,Banner.increment,Nat.sub_mul]
  rw [Finset.sum_tsub_distrib (range t) (fun i _ => Nat.mul_le_mul_right i (shift_order hb hu hq he i))]

def between (f : ℕ → ℕ) (s t : ℕ) := f t-f s

theorem between_eq {F g : ℕ → ℕ} (h : ∀ t,F t=120*∑ i ∈ range t, g i) (hs : s≤t) :
    between F s t = 120 * ∑ i ∈ Ico s t, g i := by
  rw [between,h,h,←sum_range_add_sum_Ico g hs,mul_add,Nat.add_sub_cancel_left]

def ramp (F G : ℕ → ℕ) (s t q d i x j y : ℕ) :=
  if s=t then 0 else
    let l := min t (max s ((i*d+q-1)/q))
    between F s t*x/120 +
    (q*between G l t - i*d*between F l t)*(y-x)/(120*((j-i)*d))

theorem unit_ramp (h : i≤q*k/d) :
    ((q*k/d-i)*(y-x)/(j-i)) * ((j-i)*d) + (i*d)*(y-x) ≤ q*k*(y-x) := by
  calc
    _ ≤ ((q*k/d-i)*(y-x))*d + (i*d)*(y-x) := by
      rw [←mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)) _
    _ = (q*k/d)*d*(y-x) := by
      linear_combination (norm := ring) d*(y-x)*(Nat.sub_add_cancel h)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem ramp_sound {F G g : ℕ → ℕ}
    (hf : ∀ t,F t=120*∑ k ∈ range t, g k)
    (hg : ∀ t,G t=120*∑ k ∈ range t, g k*k)
    (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ ramp F G s t q d i x j y := by
  by_cases he : s=t
  · simp [he,ramp]
  let l := min t (max s ((i*d+q-1)/q))
  have hl : s≤l := le_min hs (le_max_left ..)
  have ht : l≤t := min_le_left ..
  rw [ramp,if_neg he]
  simp only [mul_add,sum_add_distrib]
  apply Nat.add_le_add
  · rw [between_eq hf hs,←sum_mul,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  change _ ≤ (q*between G l t - i*d*between F l t)*(y-x)/(120*((j-i)*d))
  rw [←sum_Ico_consecutive _ hl ht]
  have hz : (∑ k ∈ Ico s l, g k*((q*k/d-i)*(y-x)/(j-i)))=0 := by
    apply sum_eq_zero
    intro k hk
    rw [mem_Ico] at hk
    have hn : ¬ i≤q*k/d := by rw [←RowPlan.threshold hq hd]; unfold l at hk; omega
    simp [show q*k/d-i=0 by omega]
  rw [hz,zero_add,between_eq hf ht,between_eq hg ht,Nat.le_div_iff_mul_le (by have := Nat.sub_pos_of_lt hi; positivity),
    Nat.sub_mul _ _ (y-x)]
  apply le_tsub_of_add_le_left
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [mem_Ico] at hk
  have hk' : i≤q*k/d := by rw [←RowPlan.threshold hq hd]; unfold l at hk;omega
  have hh := Nat.mul_le_mul_left (120*g k) (unit_ramp (j:=j) (x:=x) (y:=y) hk')
  convert hh using 1 <;> ring


def pieces (F G : ℕ → ℕ) (s t w u q d i x j y : ℕ) :=
  let a := min t (max s q)
  let b := min t (max a (w-u+q+1))
  ramp F G s a q d i x j y + ramp F G a b q d i x j y + ramp F G b t q d i x j y

theorem pieces_bound {F G g : ℕ → ℕ}
    (hf : ∀ t,F t=120*∑ k ∈ range t, g k)
    (hg : ∀ t,G t=120*∑ k ∈ range t, g k*k)
    (ha : s≤r) (hq : 0<q) (hd : 0<6*radius u) :
    (∑ k ∈ Ico s r,g k*(x+(q*k/(6*radius u)-i)*(y-x)/(j-i))) ≤
      pieces F G s r w u q (6*radius u) i x j y := by
  have go (s r : ℕ) (ha : s≤r) :
      (∑ k ∈ Ico s r, g k*(x+(q*k/(6*radius u)-i)*(y-x)/(j-i))) ≤
          ramp F G s r q (6*radius u) i x j y := by
        by_cases hi : i<j
        · exact ramp_sound hf hg ha hi hq hd
        have hj : j-i=0 := by omega
        by_cases he : s=r
        · simp [he,ramp]
        simp only [ramp,if_neg he,hj,zero_mul,mul_zero,Nat.div_zero,zero_div,add_zero]
        rw [between_eq hf ha,←sum_mul,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  let a := min r (max s q)
  let b := min r (max a (w-u+q+1))
  have hsa : s≤a := le_min ha (le_max_left ..)
  have hab : a≤b := le_min (min_le_left ..) (le_max_left ..)
  have hbr : b≤r := min_le_left ..
  rw [←sum_Ico_consecutive _ (hsa.trans hab) hbr,←sum_Ico_consecutive _ hsa hab]
  exact Nat.add_le_add (Nat.add_le_add (go _ _ hsa) (go _ _ hab)) (go _ _ hbr)

def ledger (F G : ℕ → ℕ) (w u q s i x : ℕ) : List Node → ℕ
  | [] => between F s (w+1)*x/120
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if s=w+1 then 0 else pieces F G s r w u q (6*radius u) i x j y + ledger F G w u q r j y xs

theorem bound {F G g : ℕ → ℕ}
    (hf : ∀ t,F t=120*∑ k ∈ range t, g k)
    (hg : ∀ t,G t=120*∑ k ∈ range t, g k*k)
    (hs : s≤w+1) (hq : 0<q) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ ledger F G w u q s i x xs := by
  induction xs generalizing s i x with
  | nil =>
    simp only [bdr,march,ledger]
    rw [between_eq hf hs,←sum_mul,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    let r := max s (stop w u q j)
    have ha : s≤r := le_max_left ..
    have ht : r≤w+1 := max_le hs (min_le_left ..)
    have hd : 0<6*radius u := by unfold radius;split <;> decide
    by_cases hs₀ : s=w+1
    · simp [ledger,hs₀]
    rw [ledger,if_neg hs₀,←sum_Ico_consecutive _ ha ht]
    refine Nat.add_le_add ?_ (le_trans (le_of_eq ?_) (ih (s:=r) (i:=j) (x:=y) ht))
    · have hc := pieces_bound (w:=w) (i:=i) (x:=x) (j:=j) (y:=y) hf hg ha hq hd
      refine le_trans (le_of_eq ?_) hc
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have ht' := (stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only [r] at hk; omega)
      rw [bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have ht' := mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only [r] at hk; omega)
    rw [bdr,march,ite_eq_right ht']
    rfl

namespace Direct
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod

def m0 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => (60+ₙk*ₙ(180+ₙk*ₙ180))
    | 1 => (60+ₙk*ₙ(240+ₙk*ₙ180))
    | 2 => (120+ₙk*ₙ(300+ₙk*ₙ180))
    | 3 => (180+ₙk*ₙ(360+ₙk*ₙ180))
    | 4 => (240+ₙk*ₙ(420+ₙk*ₙ180))
    | _ => (300+ₙk*ₙ(480+ₙk*ₙ180))

def m1 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => k*ₙ(210+ₙk*ₙ(630+ₙk*ₙ720))
    | 1 => k*ₙ(270+ₙk*ₙ(990+ₙk*ₙ720))
    | 2 => (120+ₙk*ₙ(750+ₙk*ₙ(1350+ₙk*ₙ720)))
    | 3 => (300+ₙk*ₙ(1290+ₙk*ₙ(1710+ₙk*ₙ720)))
    | 4 => (540+ₙk*ₙ(1890+ₙk*ₙ(2070+ₙk*ₙ720)))
    | _ => (840+ₙk*ₙ(2550+ₙk*ₙ(2430+ₙk*ₙ720)))

def m2 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => k*ₙ(150+ₙk*ₙ(1290+ₙk*ₙ(2880+ₙk*ₙ3240)))
    | 1 => k*ₙ(210+ₙk*ₙ(2010+ₙk*ₙ(5040+ₙk*ₙ3240)))
    | 2 => (240+ₙk*ₙ(1890+ₙk*ₙ(5610+ₙk*ₙ(7200+ₙk*ₙ3240))))
    | 3 => (780+ₙk*ₙ(4590+ₙk*ₙ(9930+ₙk*ₙ(9360+ₙk*ₙ3240))))
    | 4 => (1740+ₙk*ₙ(8430+ₙk*ₙ(14970+ₙk*ₙ(11520+ₙk*ₙ3240))))
    | _ => (3240+ₙk*ₙ(13530+ₙk*ₙ(20730+ₙk*ₙ(13680+ₙk*ₙ3240))))

def m3 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => (60+ₙk*ₙ(210+ₙk*ₙ(270+ₙk*ₙ120)))
    | 1 => (60+ₙk*ₙ(270+ₙk*ₙ(330+ₙk*ₙ120)))
    | 2 => (120+ₙk*ₙ(390+ₙk*ₙ(390+ₙk*ₙ120)))
    | 3 => (240+ₙk*ₙ(570+ₙk*ₙ(450+ₙk*ₙ120)))
    | 4 => (300+ₙk*ₙ(690+ₙk*ₙ(510+ₙk*ₙ120)))
    | _ => (420+ₙk*ₙ(870+ₙk*ₙ(570+ₙk*ₙ120)))

def m4 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => k*ₙ(240+ₙk*ₙ(840+ₙk*ₙ(1140+ₙk*ₙ540)))
    | 1 => k*ₙ(300+ₙk*ₙ(1260+ₙk*ₙ(1500+ₙk*ₙ540)))
    | 2 => (120+ₙk*ₙ(900+ₙk*ₙ(2100+ₙk*ₙ(1860+ₙk*ₙ540))))
    | 3 => (480+ₙk*ₙ(2160+ₙk*ₙ(3360+ₙk*ₙ(2220+ₙk*ₙ540))))
    | 4 => (720+ₙk*ₙ(3000+ₙk*ₙ(4320+ₙk*ₙ(2580+ₙk*ₙ540))))
    | _ => (1320+ₙk*ₙ(4620+ₙk*ₙ(5700+ₙk*ₙ(2940+ₙk*ₙ540))))

def m5 (t : ℕ) : ℕ :=
  if t=0 then 0 else
    let k := (t-ₙ1)/ₙ6
    match (t-ₙ1)%ₙ6 with
    | 0 => k*ₙ(148+ₙk*ₙ(1560+ₙk*ₙ(4220+ₙk*ₙ(5400+ₙk*ₙ2592))))
    | 1 => k*ₙ(208+ₙk*ₙ(2340+ₙk*ₙ(7100+ₙk*ₙ(7560+ₙk*ₙ2592))))
    | 2 => (240+ₙk*ₙ(2128+ₙk*ₙ(7620+ₙk*ₙ(12860+ₙk*ₙ(9720+ₙk*ₙ2592)))))
    | 3 => (1320+ₙk*ₙ(8068+ₙk*ₙ(18960+ₙk*ₙ(21500+ₙk*ₙ(11880+ₙk*ₙ2592)))))
    | 4 => (2280+ₙk*ₙ(12868+ₙk*ₙ(27840+ₙk*ₙ(28700+ₙk*ₙ(14040+ₙk*ₙ2592)))))
    | _ => (5280+ₙk*ₙ(24568+ₙk*ₙ(44460+ₙk*ₙ(38780+ₙk*ₙ(16200+ₙk*ₙ2592)))))

def vol0 (a w t : ℕ) :=
  let l := 2*ₙa+ₙ1-ₙw
  (w+ₙ1)*ₙ(l*ₙm0 t+ₙm3 t) -ₙ (l*ₙm1 t+ₙm4 t)

def vol1 (a w t : ℕ) :=
  let l := 2*ₙa+ₙ1-ₙw
  (w+ₙ1)*ₙ(l*ₙm1 t+ₙm4 t) -ₙ (l*ₙm2 t+ₙm5 t)

def row0 (a w q t : ℕ) := vol0 a w (min (t-ₙq) (w+ₙ1))
def row1 (a w q t : ℕ) :=
  vol1 a w (min (t-ₙq) (w+ₙ1)) +ₙ q*ₙrow0 a w q t

def cum0 (a w b u q t : ℕ) := row0 a w 0 t -ₙ row0 (a-ₙb) (w-ₙu) q t
def cum1 (a w b u q t : ℕ) := row1 a w 0 t -ₙ row1 (a-ₙb) (w-ₙu) q t
end Direct

def fits (a w b u q i x c : ℕ) (xs : List Node) :=
  decide (ledger (Direct.cum0 a w b u q) (Direct.cum1 a w b u q) w u q 0 i x xs ≤ c)
theorem closedCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → fits a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  have hv : Valid a w b u q := by
    refine ⟨ha,ht,hb,hu,hk,?_⟩
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩

  have hpq : 0<q := by omega
  rw [rowSeries_eq _ hpq (Nat.zero_le _)]
  exact (bound (cum0_eq hv) (cum1_eq hv) (Nat.zero_le _) hpq).trans (of_decide_eq_true (hc q hq hk))


theorem closedBound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : fits a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  have hv : Valid a w b u q := ⟨ha,ht,hb,hu,hq',he⟩
  rw [rowSeries_eq _ hq (Nat.zero_le _)]
  exact (bound (cum0_eq hv) (cum1_eq hv) (Nat.zero_le _) hq).trans (of_decide_eq_true hok)

end Aster71.Swell.Prefix
end
