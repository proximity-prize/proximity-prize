import ProximityPrize.SubmissionLower.JointAlign
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace Iris71.Certificate.JointPlan

/-- Variable-width plans within a group of rows. -/
def deck (offsets data i : ℕ) :=
  let lo := entry 24 offsets i
  let hi := entry 24 offsets (i+1)
  (data >>> lo) % (1 <<< (hi-lo))

/-- The data for each batch of twelve successive strips use a common
start and bit width in each of the five fields. Strip ends are offsets
from the smallest possible end. The checker verifies the decoded data. -/
def blocks (p : ℕ) := p % 1024
def slab (p i : ℕ) := p >>> ((p >>> (10 + 16*(i/12))) % 65536)
def stride (s : ℕ) := (s >>> 106) % 128
def record (s i : ℕ) := s >>> (113 + stride s * (i%12))
def size0 (s : ℕ) := (s >>> 10) % 32
def size1 (s : ℕ) := (s >>> 18) % 32
def size2 (s : ℕ) := (s >>> 48) % 32
def size3 (s : ℕ) := (s >>> 80) % 32
def size4 (s : ℕ) := (s >>> 101) % 32
def stop (p i : ℕ) :=
  if i = 0 then 0 else
    let s := slab p (i-1)
    i + s % 1024 + record s (i-1) % (1 <<< size0 s)
def slotId (p i : ℕ) :=
  let s := slab p i
  (s >>> 15) % 8 + (record s i >>> size0 s) % (1 <<< size1 s)
def tag (p i : ℕ) := min 3 (slotId p i)
def arg (p i : ℕ) :=
  let s := slab p i
  let y := record s i >>> (size0 s + size1 s)
  let w := (s >>> 23) % (1 <<< 25) + y % (1 <<< size2 s)
  if slotId p i = 3 then 4*w + 1 else
    let z := y >>> size2 s
    let a := (s >>> 53) % (1 <<< 27) + z % (1 <<< size3 s)
    let k := (s >>> 85) % (1 <<< 16) + (z >>> size3 s) % (1 <<< size4 s)
    4*(w + (a <<< 25) + (k <<< 52)) + 2

def width (q : ℕ) := if q % 4 = 0 then (q >>> 2) % (1 <<< 32) else (q >>> 2) % (1 <<< 25)

structure Witness where
  p : ℕ
  p₂ : ℕ
  p₃ : ℕ
  u : ℕ
  v : ℕ
  f : ℕ
  extra : ℕ

def rounded (n d : ℕ) := (n + d / 2) / d

/-- One Newton step followed by a downward correction. Only the integer
inequalities in jointTest are used to certify the result. -/
def cubeStep (x y : ℕ) : ℕ :=
  let z := (2*y + x/(y*y))/3
  if z*z*z > x then z-1 else z

def center (mode a T z x p p₂ p₃ : ℕ) : Witness :=
  let S := 100000000
  let g := if mode = 3 then 3 else 1
  let d := if mode = 3 then 4*p-S else p
  let L := x-z
  let u := min S (rounded ((a*d+g*S*L-g*S*a)*S) (T*d))
  let pos := d*T*(S*S+u*u)
  let neg := d*2*a*u*S
  let base := 2*g*S*S*u
  let h := pos+base*a-(neg+base*L)
  if mode = 4 then
    let v := min 4294967295 (max 1 (rounded (S^3*d*T) (h+3*pos-3*neg)))
    ⟨p,p₂,p₃,u,v,0,0⟩
  else
    let n := if mode = 3 then 3 else 4
    let top := g*S^4*T
    let v := min 4294967295 (max 1 (rounded top h))
    let k := (n-1)*v
    let f := min S (rounded (top+k*pos-k*neg) (n*d*T*S*S))
    ⟨p,p₂,p₃,u,v,f,0⟩

def decode (s mode a T z i q : ℕ) : Witness :=
  let S := 100000000
  let w := width q
  if q % 4 = 1 then
    let p := min S ((100*S+shadowSlope*((if s = shadowHigh then shadowTop else shadowHigh)+250100)+99-shadowSlope*w)/100)
    center mode a T z w p 0 0
  else if q % 4 = 2 then
    let p := (q >>> 27) % (1 <<< 27)
    let k := q >>> 54
    let y := cubeStep (p*p*i*S/1024) (k*2048)
    let v := cubeStep (p*i*i*S*S/1048576) (y*y/p)
    center mode a T z w p y v
  else
    let v := q >>> 2
    ⟨entry 32 v 1,entry 32 v 2,entry 32 v 3,entry 32 v 4,entry 32 v 5,entry 32 v 6,entry 32 v 7⟩

end Iris71.Certificate.JointPlan
