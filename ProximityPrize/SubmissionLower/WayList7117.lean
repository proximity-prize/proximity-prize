import ProximityPrize.SubmissionLower.CornerTape7117
import ProximityPrize.SubmissionLower.LimitSheet7117
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
def capRow (heads tape i : Nat) : Nat :=
  let h := Nat.shiftRight heads (Nat.mul 52 (Nat.div i 12))
  let l := Nat.mod h 131072
  let r := Nat.mod (Nat.shiftRight h 17) 131072
  let w := Nat.mod (Nat.shiftRight h 34) 32
  let o := Nat.mod (Nat.shiftRight h 39) 8192
  let j := Nat.mod i 12
  let p := Nat.div (Nat.add (Nat.mul (Nat.sub 11 j) l) (Nat.mul j r)) 11
  let b := Nat.mod (Nat.shiftRight tape (Nat.add o (Nat.mul j w))) (Nat.shiftLeft 1 w)
  let q := Nat.sub (Nat.add p b) (Nat.shiftLeft 1 (Nat.sub w 1))
  Nat.shiftLeft (Nat.add 4096 (Nat.mod q 4096)) (Nat.shiftRight q 12)
structure WayList where
  t4 : Nat
  t5 : Nat
  t6 : Nat
  t7 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t9 : Nat
  t10 : Nat
  t11 : Nat
  t12 : Nat
  t13 : Nat
  t14 : Nat
def WayList.rows (p : WayList) (m : Program) :=
  [Tape.script m 4 0 p.t4,
   Tape.script m 5 39 p.t5,
   Tape.script m 6 518 p.t6,
   Tape.script m 7 1175 p.t7,
   Tape.script m 1 0 p.t1,
   Tape.script m 2 0 p.t2,
   Tape.script m 3 0 p.t3,
   Tape.script m 9 0 p.t9,
   Tape.script m 10 0 p.t10,
   Tape.script (m.forKind 11) 11 0 p.t11,
   Tape.script m 12 0 p.t12,
   Tape.script m 13 0 p.t13,
   Tape.script m 14 0 p.t14]
theorem WayList.done (p : WayList) (m : Program) (stop : Nat)
    (hf : 10000000000000000 ≤ score (m.free stop) m.sheet.rate)
    (h4 : Tape.test m 4 0 p.t4 = true)
    (h5 : Tape.test m 5 39 p.t5 = true)
    (h6 : Tape.test m 6 518 p.t6 = true)
    (h7 : Tape.test m 7 1175 p.t7 = true)
    (h1 : Tape.test m 1 0 p.t1 = true)
    (h2 : Tape.test m 2 0 p.t2 = true)
    (h3 : Tape.test m 3 0 p.t3 = true)
    (h9 : Tape.test m 9 0 p.t9 = true)
    (h10 : Tape.test m 10 0 p.t10 = true)
    (h11 : Tape.test (m.forKind 11) 11 0 p.t11 = true)
    (h12 : Tape.test m 12 0 p.t12 = true)
    (h13 : Tape.test m 13 0 p.t13 = true)
    (h14 : Tape.test m 14 0 p.t14 = true)
    : WideCertified ⟨m,stop,p.rows m⟩ := by
  refine ⟨hf,?_⟩
  exact .step (Tape.sound _ _ _ _ h4) <|
    .step (Tape.sound _ _ _ _ h5) <|
    .step (Tape.sound _ _ _ _ h6) <|
    .step (Tape.sound _ _ _ _ h7) <|
    .step (Tape.sound _ _ _ _ h1) <|
    .step (Tape.sound _ _ _ _ h2) <|
    .step (Tape.sound _ _ _ _ h3) <|
    .step (Tape.sound _ _ _ _ h9) <|
    .step (Tape.sound _ _ _ _ h10) <|
    .step (Tape.sound _ _ _ _ h11) <|
    .step (Tape.sound _ _ _ _ h12) <|
    .step (Tape.sound _ _ _ _ h13) <|
    .step (Tape.sound _ _ _ _ h14) <| .nil
end Iris71.Certificate.Corridor.Auction.Peak
end
