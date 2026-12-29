import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.FourthMotion107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
variable {a b w z p r u i j t l y g d c q v χ : ℕ}

structure Nodes where
  origin : ℕ
  rest : List Node

def Nodes.cost (n : Nodes) (v q t : ℕ) := bdr v q 0 n.origin n.rest t

def Nodes.test (n : Nodes) (P : RowPlan) (w v q c : ℕ) :=
  match P.scaled w v q 0 0 n.origin n.rest with
  | some x => decide (x ≤ c)
  | none => false

theorem Nodes.bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound f) (hq : 0<q) (hc : n.test P w v q c=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  unfold test at hc
  split at hc
  · rename_i x hx
    rw [decide_eq_true_eq] at hc
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound h (Nat.zero_le _) hq hx).trans hc
  contradiction

theorem Nodes.double_bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound (fun t => 2*f t)) (hq : 0<q) (hc : n.test P w v q (2*c)=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  have hh := bound h hq hc
  simp_rw [mul_assoc,←mul_sum] at hh
  omega

structure Info where
  b : ℕ
  u : ℕ
  r : ℕ
  family : ℕ
  gap : ℕ
  parity : ℕ

def Info.lane (k : Info) := if k.gap=2 then 30 else 31
def Info.quick (k : Info) := decide (k.u=6 ∧ 8≤k.b ∧ k.b≤17)
def Info.prefix (k : Info) (g : ℕ) (rapid m : Bool) : Affine.Scheme :=
  ((if k.gap=2 then (if g=3 then 24 else 20) else 10,k.r,if rapid=true ∧ k.r=2 then m else false),rapid)

structure Sheet where
  a : ℕ
  w : ℕ
  z : ℕ
  p : ℕ
  R : ℕ
  l : ℕ
  d : ℕ
  c : ℕ
  alt : ℕ
  cut : ℕ
  fast : Nodes
  slow : Nodes

variable {k : Info} {s : Sheet} {n : Nodes} {σ : Affine.Scheme}

def Sheet.quadPage (s : Sheet) (k : Info) (σ : Affine.Scheme) (n : Nodes) :=
  Affine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.quadPrice (s : Sheet) (k : Info) (n : Nodes) (v q : ℕ) :=
  n.test (FourthMotion.plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c

instance {a w z p R : ℕ} : Decidable (FourthMotion.zone a w z p R) := by unfold FourthMotion.zone;infer_instance

def Sheet.quadBase (s : Sheet) (k : Info) (g : ℕ) :=
  let a := s.a
  let w := s.w
  let z := s.z
  let p := s.p
  let R := s.R
  decide (FourthMotion.zone a w z p R ∧ FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
  s.quadPrice k s.fast 6 6 &&
  (if k.u=7 ∧ k.r=3 then s.quadPrice k s.fast 6 7 else true) &&
  (if k.quick then
    s.quadPage k (k.prefix g true false) s.fast && s.quadPage k (k.prefix g true true) s.fast &&
    s.quadPage k (k.prefix g false false) s.slow && s.quadPrice k s.slow 5 6
   else s.quadPage k (Affine.lane k.lane) s.fast)

def Info.seven (k : Info) (rapid : Bool) : Affine.Scheme :=
  ((if k.gap=2 then 20 else 10,4,true),rapid)

def Sheet.quadSeven (s : Sheet) (k : Info) :=
  decide (k.u=7 ∧ k.r=3 ∧ 9≤k.b ∧ k.b≤17) &&
  decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
    FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
  s.quadPage k (Affine.lane k.lane) s.fast &&
  s.quadPage k (k.seven true) s.slow &&
  s.quadPage k (k.seven false) s.fast &&
  s.quadPrice k s.fast 6 6 &&
  s.quadPrice k s.fast 5 7 &&
  s.quadPrice k s.slow 6 7

def Sheet.quad (s : Sheet) (k : Info) (g : ℕ) :=
  if k.u=7 ∧ 0<s.slow.origin then s.quadSeven k else s.quadBase k g

def Sheet.linearPage (s : Sheet) (k : Info) :=
  Affine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.paired (s : Sheet) (k : Info) (g : ℕ) :=
  let a := s.a
  let w := s.w
  let b := k.b
  let y := s.cut
  decide (k.r=2 ∧ s.z=w ∧ s.p=w ∧ y≤a-w ∧ 2*y≤w ∧
    y+g-6≤a-b-(w-6) ∧ 2*(y+g-6)≤w-6 ∧ 6≤y+g) &&
  s.fast.test (SlopeTrim.PairOrder.plan a w b y g) w 6 6 s.c

def Sheet.bare (s : Sheet) (k : Info) :=
  decide (SlopeTrim.Bare.zone s.a s.w s.z s.p ∧
    SlopeTrim.Bare.zone (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
  s.fast.test (SlopeTrim.Bare.plan s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)

def Sheet.line (s : Sheet) (k : Info) (g : ℕ) :=
  decide (k.u=6 ∧ k.b≤s.a ∧ 6≤s.w ∧ g≤6) && s.linearPage k &&
    if s.cut=0 then s.bare k else s.paired k g

def simpleGross (b u a w : ℕ) :=
  let v := u-2
  let h := if u=5 then 88548 else rate b u
  h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)

def simplePermit (b u a w z : ℕ) :=
  simpleGross b u a w ≤ gross b u z 0 ∧ simpleGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)
instance : Decidable (simplePermit b u a w z) := by unfold simplePermit;infer_instance

def simpleIndex (χ b u : ℕ) := if χ=30 ∧ b≤15 then 5 else u

def Sheet.simple (s : Sheet) (k : Info) :=
  decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
    k.b*s.a<2130706433 ∧ s.a≤s.l ∧ s.l<18000000 ∧ 0<s.d ∧ s.w≤s.a ∧
    s.w-k.u≤s.a-k.b ∧ k.b≤s.a ∧ k.u≤s.w ∧ s.z=s.w ∧ s.p=s.w ∧
    simplePermit k.b k.u s.a s.w s.alt) &&
  Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.test (s : Sheet) (k : Info) (g : ℕ) :=
  if k.family=2 then s.quad k g else if k.family=1 then s.line k g else s.simple k

end Aster71.Step14
end
