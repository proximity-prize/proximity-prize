import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace Koala7000.Anchor25QCert

abbrev Quad7034 := Nat × Nat × Nat × Nat

def tailPlate (w u : Nat) : Nat × Nat :=
  statsWU.loopI w w (nmin w (nmin (w / 2) u) + 1) 0 0

def tailBase (w u : Nat) : Quad7034 :=
  statsWU.loopQ w u w 0 0 0 0

def addQuad (a b : Quad7034) : Quad7034 :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2.1+b.2.2.1, a.2.2.2+b.2.2.2)

def stepQuad (q : Nat) (p : Nat × Nat) : Quad7034 :=
  (p.1, q * p.1, p.2, q * q * p.1)

def extendQuad (w : Nat) (a : Quad7034) (p : Nat × Nat) : Nat → Quad7034
  | 0 => a
  | t+1 => addQuad (extendQuad w a p t) (stepQuad (w+t) p)

private theorem loopQ_acc (w u m : Nat) (a b c d : Nat) :
    statsWU.loopQ w u m a b c d = addQuad (statsWU.loopQ w u m 0 0 0 0) (a,b,c,d) := by
  induction m generalizing a b c d with
  | zero => simp [statsWU.loopQ, addQuad]
  | succ m ih =>
    simp only [statsWU.loopQ, Nat.zero_add]
    rw [ih, ih (statsWU.loopI _ _ _ _ _).1]
    simp only [addQuad, Nat.add_assoc, Nat.add_comm]

private theorem extendQuad_eq (w u t : Nat) :
    statsWU.loopQ w u (w+t) 0 0 0 0 =
      extendQuad w (tailBase w u) (tailPlate w u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : nmin (w + t) w = w := by
      unfold nmin
      split
      · next h => have := Nat.ble_eq.mp h; omega
      · rfl
    rw [Nat.add_succ, statsWU.loopQ, he]
    simp only [Nat.zero_add, extendQuad]
    rw [loopQ_acc, ih]
    rfl

theorem statsWU_of_cached {w u D : Nat} {a : Quad7034} {p : Nat × Nat} {r : Quad7034}
    (hw : w ≤ D) (ha : tailBase w u = a) (hp : tailPlate w u = p)
    (hr : extendQuad w a p (D+1-w) = r) : statsWU D w u = r := by
  unfold statsWU
  rw [show D+1 = w+(D+1-w) from by omega, extendQuad_eq, ha, hp]
  exact hr

end Koala7000.Anchor25QCert
