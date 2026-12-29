import ProximityPrize.SubmissionLower.Band107
-- Pure-Nat accelerated Step14 checker (SuperRush v2):
--   1. Fast span, hinge, and fit tests (from Rush / 25130d0c / f58a7b44).
--   2. Pure-Nat newton6Nat / fifthPanelNat / rapidFullNat (zero Int in Tilt.Four corners).
--   3. Pure-Nat slab36Nat / fifthPanelSign / quick36Nat / QuadraticNat / nfourthTest (zero Int in bars).
--   4. Per-Sheet hoisting of rapidFullNat (8 values) & samplesNat (X₀, Y₀), and per-Window hoisting of corners.
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

section FastHinge
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Hinge
open Finset Contact
variable {a w k p m b u t r j δ : ℕ}

structure HingeSide where
  a : ℕ
  w : ℕ
  n : ℕ
  aSub : ℕ
  C2 : ℕ
  C1 : ℕ
  C0 : ℕ
  D2 : ℕ
  D1 : ℕ
  D0 : ℕ

def makeSide (a w k p : ℕ) : HingeSide :=
  let K := k + 1
  let n := w - 3 * K
  let t := Biv.momentN 0 n
  let m1 := Biv.momentN 1 n
  match Nat.ble (2 * (p + 1)) w with
  | true =>
    let r := w - 2 * (p + 1)
    let aa := (r + 2) * (r + 4)
    let u := w % 2
    let P2 := aa * (40 * r + 60)
    let P1 := aa * (10 * r * r + 60 * r + 60) + u * 60 * w
    let P0 := aa * (28 * r * r * r + 97 * r * r + 20 * r * w * w + 54 * r + 30 * w * w)
    let N2 := u * 60
    let N1 := aa * (40 * r * w + 60 * w) + u * 30
    let N0 := aa * (30 * r * r * w + 60 * r * w) + u * 15 * (2 * w * w + 6 * w + 3)
    ⟨a, w, n, a - K, N2, 960 * K * t + N1, 960 * K * m1 + N0, P2, P1, 960 * K * ((K + n) * t) + P0⟩
  | false =>
    ⟨a, w, n, a - K, 0, 960 * K * t, 960 * K * m1, 0, 0, 960 * K * ((K + n) * t)⟩

def evalSide (s : HingeSide) (m : ℕ) : ℕ × ℕ :=
  match s with
  | ⟨a, w, n, aSub, C2, C1, C0, D2, D1, D0⟩ =>
    (Nat.add (Nat.add (Nat.mul 960 (Biv.costFast a w m)) (Nat.mul (Nat.add (Nat.mul C2 m) C1) m)) C0,
     Nat.add (Nat.add (Nat.mul 960 (Biv.costFast aSub n m)) (Nat.mul (Nat.add (Nat.mul D2 m) D1) m)) D0)

theorem evalSide_value (hp : 2 * p ≤ w) (m : ℕ) :
    ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
    80 * value a w k p m := by
  have ad (x y : ℕ) : Nat.add x y = x + y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x * y := rfl
  have h80 : 80 * rebate w p m = residualFee w p m := by
    have h : 80 * refund w p m = atEnd w p (antiderivative w m) := by
      exact boundary (fun P R => stepPoly m P R) _ _ (by
        intro P R he
        rw [he]
        push_cast
        unfold stepPoly antiderivative
        ring) hp
    rw [← rebate_eq hp, ← residualFee_eq hp] at h
    exact h
  have hdiff :
      ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
      960 * Trim.price a w k m - residualFee w p m := by
    unfold evalSide makeSide Trim.price residualFee
    dsimp only
    simp only [ad, mu]
    by_cases h : 2 * (p + 1) ≤ w
    · rw [Nat.ble_eq.mpr h, if_pos h]
      dsimp only
      push_cast
      ring
    · have hf : Nat.ble (2 * (p + 1)) w = false := by
        cases hq : Nat.ble (2 * (p + 1)) w
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) h
      rw [hf, if_neg h]
      dsimp only
      push_cast
      ring
  unfold value
  omega

def paySide (a w k p m a' w' k' p' m' fee δ : ℕ) : Bool :=
  let f := evalSide (makeSide a w k p) m
  let g := evalSide (makeSide a' w' k' p') m'
  Nat.ble (Nat.mul 2 p) w && Nat.ble (Nat.mul 2 p') w' &&
    Nat.ble (Nat.add (Nat.add f.1 g.2) (Nat.mul 960 fee))
      (Nat.add (Nat.add f.2 g.1) (Nat.mul 960 δ))

theorem paySide_sound {a' w' k' p' m' fee : ℕ}
    (h : paySide a w k p m a' w' k' p' m' fee δ = true) :
    value a w k p m + 12*(fee:ℤ) ≤ 12*(δ:ℤ) + value a' w' k' p' m' := by
  have ad (x y : ℕ) : Nat.add x y = x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu] at h
  have h₁ := evalSide_value (a:=a) (k:=k) h.1.1 m
  have h₂ := evalSide_value (a:=a') (k:=k') h.1.2 m'
  omega

def approvedN (a w k p b r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
    Nat.ble b a && Nat.ble j m && Nat.ble 2 k && Nat.ble 3 p &&
    Nat.ble (Nat.mul 2 (Nat.add p 1)) w && (Nat.beq r 2 || Nat.beq r 3) &&
    paySide a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (penalty a w k m b j + budgetTail a w p m b r j) δ

theorem approvedN_sound (h : approvedN a w k p b r m δ j=true) :
    approved a w k p b r m δ j=true := by
  have ad (x y : ℕ) : Nat.add x y = x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [approvedN,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,ad,mu] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, paySide_sound h9⟩

def pairApprovedN (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    Nat.ble b a && Nat.ble j m &&
    Nat.ble (Nat.sub (Nat.sub w u) (Nat.mul 3 (Nat.add (Nat.sub k t) 1)))
      (Nat.sub w (Nat.mul 3 (Nat.add k 1))) &&
    Nat.ble 3 p && Nat.ble (Nat.add (Nat.mul 2 (Nat.add p 1)) 1) w &&
    (Nat.beq u 6 || (Nat.beq u 7 && Nat.beq (Nat.mod w 2) 1)) &&
    (Nat.beq r 2 || Nat.beq r 3) &&
    paySide a w k p m (a-b) (w-u) (k-t) (p-r) (m-j) (pairFee a w k m b u t j + budgetPair a w p m b u r j) δ

theorem pairApprovedN_sound (h : pairApprovedN a w k p b u t r m δ j=true) :
    pairApproved a w k p b u t r m δ j=true := by
  have ad (x y : ℕ) : Nat.add x y = x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x*y := rfl
  have sb (x y : ℕ) : Nat.sub x y = x-y := rfl
  have md (x y : ℕ) : Nat.mod x y = x%y := rfl
  simp only [pairApprovedN,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,ad,mu,sb,md] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, paySide_sound h10⟩

end Aster71.Hinge
end
end FastHinge

section PureNatNewton
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

private theorem pn_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem pn_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem pn_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem pn_div (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem iSum_two (g : ℕ → ℤ) : iSum g 2 = g 0 + g 1 := by
  simp [iSum]

private theorem fall_cast (n : ℕ) :
    ((n : ℤ) * ↑(n - 1)) = (n : ℤ) * (n - 1) ∧
    ((n : ℤ) * ↑(n - 1) * ↑(n - 2)) = (n : ℤ) * (n - 1) * (n - 2) ∧
    ((n : ℤ) * ↑(n - 1) * ↑(n - 2) * ↑(n - 3)) = (n : ℤ) * (n - 1) * (n - 2) * (n - 3) ∧
    ((n : ℤ) * ↑(n - 1) * ↑(n - 2) * ↑(n - 3) * ↑(n - 4)) =
      (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) ∧
    ((n : ℤ) * ↑(n - 1) * ↑(n - 2) * ↑(n - 3) * ↑(n - 4) * ↑(n - 5)) =
      (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
  by_cases h : n < 6
  · interval_cases n <;> decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega),
      Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub (show 5 ≤ n by omega),
      Nat.cast_one, Nat.cast_ofNat]

def newton6Nat (n a b c d e f : ℕ) : ℕ × ℕ :=
  let p1 := n
  let p2 := Nat.mul p1 (Nat.sub n 1)
  let p3 := Nat.mul p2 (Nat.sub n 2)
  let p4 := Nat.mul p3 (Nat.sub n 3)
  let p5 := Nat.mul p4 (Nat.sub n 4)
  let p6 := Nat.mul p5 (Nat.sub n 5)
  let c1 := Nat.mul 720 p1
  let c2 := Nat.mul 360 p2
  let c3 := Nat.mul 120 p3
  let c4 := Nat.mul 30 p4
  let c5 := Nat.mul 6 p5
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul c1 a)
    (Nat.mul c2 b))
    (Nat.mul c3 (Nat.add c a)))
    (Nat.mul c4 (Nat.add d (Nat.mul 3 b))))
    (Nat.mul c5 (Nat.add (Nat.add e (Nat.mul 6 c)) a)))
    (Nat.mul p6 (Nat.add (Nat.add f (Nat.mul 10 d)) (Nat.mul 5 b)))
  let neg := Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul c2 a)
    (Nat.mul c3 (Nat.mul 2 b)))
    (Nat.mul c4 (Nat.add (Nat.mul 3 c) a)))
    (Nat.mul c5 (Nat.add (Nat.mul 4 d) (Nat.mul 4 b))))
    (Nat.mul p6 (Nat.add (Nat.add (Nat.mul 5 e) (Nat.mul 10 c)) a))
  (pos, neg)

theorem newton6Nat_eq (n a b c d e f : ℕ) :
    ((newton6Nat n a b c d e f).1 : ℤ) - (newton6Nat n a b c d e f).2 =
    newton6 n a b c d e f := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := fall_cast n
  unfold newton6Nat newton6 newtonSum
  dsimp only
  simp only [pn_add, pn_mul, pn_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [h6, h5, h4, h3, h2]
  ring

def fifthPanelNat (f : ℕ → ℕ) (i j : ℕ) : ℕ × ℕ :=
  let d := Nat.sub j i
  let n0 := Nat.div (Nat.add d 1) 2
  let n1 := Nat.div d 2
  let i1 := Nat.add i 1
  let r0 := newton6Nat n0 (f i) (f (Nat.add i 2)) (f (Nat.add i 4))
              (f (Nat.add i 6)) (f (Nat.add i 8)) (f (Nat.add i 10))
  let r1 := newton6Nat n1 (f i1) (f (Nat.add i1 2)) (f (Nat.add i1 4))
              (f (Nat.add i1 6)) (f (Nat.add i1 8)) (f (Nat.add i1 10))
  (Nat.add r0.1 r1.1, Nat.add r0.2 r1.2)

theorem fifthPanelNat_eq (f : ℕ → ℕ) (i j : ℕ) :
    ((fifthPanelNat f i j).1 : ℤ) - (fifthPanelNat f i j).2 =
    fifthPanel (fun k => (f k : ℤ)) i j := by
  unfold fifthPanelNat fifthPanel
  rw [iSum_two]
  dsimp only [sample6, many]
  simp only [pn_add, pn_sub, pn_div, Nat.cast_add]
  have hn0 : (j - i + 1) / 2 = (j - i + 2 - 1 - 0) / 2 := by omega
  have hn1 : (j - i) / 2 = (j - i + 2 - 1 - 1) / 2 := by omega
  rw [hn0, hn1]
  have e0 := newton6Nat_eq ((j - i + 2 - 1 - 0) / 2)
    (f i) (f (i + 2)) (f (i + 4)) (f (i + 6)) (f (i + 8)) (f (i + 10))
  have e1 := newton6Nat_eq ((j - i + 2 - 1 - 1) / 2)
    (f (i + 1)) (f (i + 1 + 2)) (f (i + 1 + 4)) (f (i + 1 + 6)) (f (i + 1 + 8)) (f (i + 1 + 10))
  simp only [show i + 0 + 2 * 0 = i by omega, show i + 0 + 2 * 1 = i + 2 by omega,
    show i + 0 + 2 * 2 = i + 4 by omega, show i + 0 + 2 * 3 = i + 6 by omega,
    show i + 0 + 2 * 4 = i + 8 by omega, show i + 0 + 2 * 5 = i + 10 by omega,
    show i + 1 + 2 * 0 = i + 1 by omega, show i + 1 + 2 * 1 = i + 1 + 2 by omega,
    show i + 1 + 2 * 2 = i + 1 + 4 by omega, show i + 1 + 2 * 3 = i + 1 + 6 by omega,
    show i + 1 + 2 * 4 = i + 1 + 8 by omega, show i + 1 + 2 * 5 = i + 1 + 10 by omega]
  linarith

def newton6Sign (n : ℕ) (a b c d e f : ℕ × ℕ) : ℕ × ℕ :=
  let p1 := n
  let p2 := Nat.mul p1 (Nat.sub n 1)
  let p3 := Nat.mul p2 (Nat.sub n 2)
  let p4 := Nat.mul p3 (Nat.sub n 3)
  let p5 := Nat.mul p4 (Nat.sub n 4)
  let p6 := Nat.mul p5 (Nat.sub n 5)
  let c1 := Nat.mul 720 p1
  let c2 := Nat.mul 360 p2
  let c3 := Nat.mul 120 p3
  let c4 := Nat.mul 30 p4
  let c5 := Nat.mul 6 p5
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul c1 a.1)
    (Nat.mul c2 (Nat.add b.1 a.2)))
    (Nat.mul c3 (Nat.add (Nat.add c.1 (Nat.mul 2 b.2)) a.1)))
    (Nat.mul c4 (Nat.add (Nat.add (Nat.add d.1 (Nat.mul 3 c.2)) (Nat.mul 3 b.1)) a.2)))
    (Nat.mul c5 (Nat.add (Nat.add (Nat.add (Nat.add e.1 (Nat.mul 4 d.2)) (Nat.mul 6 c.1)) (Nat.mul 4 b.2)) a.1)))
    (Nat.mul p6 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add f.1 (Nat.mul 5 e.2)) (Nat.mul 10 d.1)) (Nat.mul 10 c.2)) (Nat.mul 5 b.1)) a.2))
  let neg := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul c1 a.2)
    (Nat.mul c2 (Nat.add b.2 a.1)))
    (Nat.mul c3 (Nat.add (Nat.add c.2 (Nat.mul 2 b.1)) a.2)))
    (Nat.mul c4 (Nat.add (Nat.add (Nat.add d.2 (Nat.mul 3 c.1)) (Nat.mul 3 b.2)) a.1)))
    (Nat.mul c5 (Nat.add (Nat.add (Nat.add (Nat.add e.2 (Nat.mul 4 d.1)) (Nat.mul 6 c.2)) (Nat.mul 4 b.1)) a.2)))
    (Nat.mul p6 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add f.2 (Nat.mul 5 e.1)) (Nat.mul 10 d.2)) (Nat.mul 10 c.1)) (Nat.mul 5 b.2)) a.1))
  (pos, neg)

theorem newton6Sign_eq (n : ℕ) (a b c d e f : ℕ × ℕ) :
    ((newton6Sign n a b c d e f).1 : ℤ) - (newton6Sign n a b c d e f).2 =
    newton6 n ((a.1 : ℤ) - a.2) ((b.1 : ℤ) - b.2) ((c.1 : ℤ) - c.2)
              ((d.1 : ℤ) - d.2) ((e.1 : ℤ) - e.2) ((f.1 : ℤ) - f.2) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := fall_cast n
  unfold newton6Sign newton6 newtonSum
  dsimp only
  simp only [pn_add, pn_mul, pn_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [h6, h5, h4, h3, h2]
  ring

def fifthPanelSign (f : ℕ → ℕ × ℕ) (i j : ℕ) : ℕ × ℕ :=
  let d := Nat.sub j i
  let n0 := Nat.div (Nat.add d 1) 2
  let n1 := Nat.div d 2
  let i1 := Nat.add i 1
  let r0 := newton6Sign n0 (f i) (f (Nat.add i 2)) (f (Nat.add i 4))
              (f (Nat.add i 6)) (f (Nat.add i 8)) (f (Nat.add i 10))
  let r1 := newton6Sign n1 (f i1) (f (Nat.add i1 2)) (f (Nat.add i1 4))
              (f (Nat.add i1 6)) (f (Nat.add i1 8)) (f (Nat.add i1 10))
  (Nat.add r0.1 r1.1, Nat.add r0.2 r1.2)

theorem fifthPanelSign_eq (f : ℕ → ℕ × ℕ) (i j : ℕ) :
    ((fifthPanelSign f i j).1 : ℤ) - (fifthPanelSign f i j).2 =
    fifthPanel (fun k => ((f k).1 : ℤ) - (f k).2) i j := by
  unfold fifthPanelSign fifthPanel
  rw [iSum_two]
  dsimp only [sample6, many]
  simp only [pn_add, pn_sub, pn_div, Nat.cast_add]
  have hn0 : (j - i + 1) / 2 = (j - i + 2 - 1 - 0) / 2 := by omega
  have hn1 : (j - i) / 2 = (j - i + 2 - 1 - 1) / 2 := by omega
  rw [hn0, hn1]
  have e0 := newton6Sign_eq ((j - i + 2 - 1 - 0) / 2)
    (f i) (f (i + 2)) (f (i + 4)) (f (i + 6)) (f (i + 8)) (f (i + 10))
  have e1 := newton6Sign_eq ((j - i + 2 - 1 - 1) / 2)
    (f (i + 1)) (f (i + 1 + 2)) (f (i + 1 + 4)) (f (i + 1 + 6)) (f (i + 1 + 8)) (f (i + 1 + 10))
  simp only [show i + 0 + 2 * 0 = i by omega, show i + 0 + 2 * 1 = i + 2 by omega,
    show i + 0 + 2 * 2 = i + 4 by omega, show i + 0 + 2 * 3 = i + 6 by omega,
    show i + 0 + 2 * 4 = i + 8 by omega, show i + 0 + 2 * 5 = i + 10 by omega,
    show i + 1 + 2 * 0 = i + 1 by omega, show i + 1 + 2 * 1 = i + 1 + 2 by omega,
    show i + 1 + 2 * 2 = i + 1 + 4 by omega, show i + 1 + 2 * 3 = i + 1 + 6 by omega,
    show i + 1 + 2 * 4 = i + 1 + 8 by omega, show i + 1 + 2 * 5 = i + 1 + 10 by omega]
  linarith

end Aster71.Swell
end
end PureNatNewton

section PureNatTilt
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Swell

private theorem pt_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem pt_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem pt_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem pt_div (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem min_ble (a b : ℕ) :
    (match Nat.ble a b with | true => a | false => b) = min a b := by
  cases hq : Nat.ble a b
  · have hlt : ¬ a ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at hq; exact Bool.false_ne_true hq.symm
    exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp hq)).symm

namespace Four

def rapidFullNat (a w z p R c d h e : ℕ) : ℕ :=
  let f := valueAt a w z p R c d h e
  let r1 := fifthPanelNat f 0 z
  let r2 := fifthPanelNat f z p
  let r3 := fifthPanelNat f p (Nat.sub w R)
  let r4 := fifthPanelNat f (Nat.sub w R) (Nat.sub (Nat.add w 1) p)
  let r5 := fifthPanelNat f (Nat.sub (Nat.add w 1) p) (Nat.add w 1)
  let pos := Nat.add (Nat.add (Nat.add (Nat.add r1.1 r2.1) r3.1) r4.1) r5.1
  let neg := Nat.add (Nat.add (Nat.add (Nat.add r1.2 r2.2) r3.2) r4.2) r5.2
  Nat.div (Nat.sub pos neg) 720

private theorem fifthPanel_mul12 (f : ℕ → ℕ) (i j : ℕ) :
    fifthPanel (fun g => 12 * (f g : ℤ)) i j = 12 * fifthPanel (fun g => (f g : ℤ)) i j := by
  simp only [fifthPanel, iSum, sample6, newton6, newtonSum]
  ring

theorem rapidFullNat_eq (a w z p R c d h e : ℕ) :
    rapidFullNat a w z p R c d h e = rapidFull a w z p R c d h e := by
  unfold rapidFullNat rapidFull token
  dsimp only
  simp only [pt_add, pt_sub, pt_div]
  have e1 := fifthPanelNat_eq (valueAt a w z p R c d h e) 0 z
  have e2 := fifthPanelNat_eq (valueAt a w z p R c d h e) z p
  have e3 := fifthPanelNat_eq (valueAt a w z p R c d h e) p (w - R)
  have e4 := fifthPanelNat_eq (valueAt a w z p R c d h e) (w - R) (w + 1 - p)
  have e5 := fifthPanelNat_eq (valueAt a w z p R c d h e) (w + 1 - p) (w + 1)
  rw [fifthPanel_mul12, fifthPanel_mul12, fifthPanel_mul12, fifthPanel_mul12, fifthPanel_mul12]
  set P := (fifthPanelNat (valueAt a w z p R c d h e) 0 z).1 +
    (fifthPanelNat (valueAt a w z p R c d h e) z p).1 +
    (fifthPanelNat (valueAt a w z p R c d h e) p (w - R)).1 +
    (fifthPanelNat (valueAt a w z p R c d h e) (w - R) (w + 1 - p)).1 +
    (fifthPanelNat (valueAt a w z p R c d h e) (w + 1 - p) (w + 1)).1
  set N := (fifthPanelNat (valueAt a w z p R c d h e) 0 z).2 +
    (fifthPanelNat (valueAt a w z p R c d h e) z p).2 +
    (fifthPanelNat (valueAt a w z p R c d h e) p (w - R)).2 +
    (fifthPanelNat (valueAt a w z p R c d h e) (w - R) (w + 1 - p)).2 +
    (fifthPanelNat (valueAt a w z p R c d h e) (w + 1 - p) (w + 1)).2
  have hsum :
      12 * fifthPanel (fun k => (valueAt a w z p R c d h e k : ℤ)) 0 z +
      12 * fifthPanel (fun k => (valueAt a w z p R c d h e k : ℤ)) z p +
      12 * fifthPanel (fun k => (valueAt a w z p R c d h e k : ℤ)) p (w - R) +
      12 * fifthPanel (fun k => (valueAt a w z p R c d h e k : ℤ)) (w - R) (w + 1 - p) +
      12 * fifthPanel (fun k => (valueAt a w z p R c d h e k : ℤ)) (w + 1 - p) (w + 1) =
      12 * ((P : ℤ) - (N : ℤ)) := by
    simp only [P, N, Nat.cast_add]; linarith
  rw [hsum]
  omega

end Four

def slab36Nat (m D x n : ℕ) : ℕ × ℕ :=
  match n with
  | 0 => (0, 0)
  | n =>
    let x1 := Nat.add x 1
    let n1 := Nat.sub n 1
    let n2 := Nat.sub (Nat.mul 2 n) 1
    let Ap := Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mul 3 m) (Nat.add m 1))
      (Nat.mul 6 (Nat.mul D D)))
      (Nat.mul (Nat.mul 3 D) x))
      (Nat.mul x (Nat.add (Nat.mul 2 x) 1))
    let An := Nat.add (Nat.mul (Nat.mul 6 m) D) (Nat.mul (Nat.mul 3 m) x)
    let c6x := Nat.mul 6 x1
    let c6n := Nat.mul 6 n1
    let pos := Nat.mul n (Nat.add (Nat.add
      (Nat.mul c6x Ap)
      (Nat.mul c6n An))
      (Nat.mul (Nat.mul (Nat.add (Nat.mul 18 x) 12) n1) n2))
    let neg := Nat.mul n (Nat.add (Nat.add (Nat.add
      (Nat.mul c6x An)
      (Nat.mul c6n Ap))
      (Nat.mul (Nat.mul (Nat.mul 3 x1) (Nat.add (Nat.mul 5 x) 2)) n1))
      (Nat.mul (Nat.mul 24 n) (Nat.mul n1 n1)))
    (pos, neg)

theorem slab36Nat_eq (m D x n : ℕ) :
    ((slab36Nat m D x n).1 : ℤ) - (slab36Nat m D x n).2 =
    slab36 m D x n := by
  cases n with
  | zero => simp [slab36Nat, slab36]
  | succ k =>
    unfold slab36Nat slab36
    dsimp only
    simp only [pt_add, pt_mul, pt_sub]
    have h1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2]
    push_cast
    ring

def slabAtNat (m G B Z₀ j : ℕ) : ℕ × ℕ :=
  let bj := Nat.sub B j
  let a := Nat.div bj 2
  let b := Nat.sub Z₀ j
  let mn := match Nat.ble a b with | true => a | false => b
  slab36Nat m (Nat.add G j) bj (Nat.add mn 1)

theorem slabAtNat_eq (m G B Z₀ j : ℕ) :
    ((slabAtNat m G B Z₀ j).1 : ℤ) - (slabAtNat m G B Z₀ j).2 =
    slabAt m G B Z₀ j := by
  unfold slabAtNat slabAt
  dsimp only
  simp only [pt_add, pt_sub, pt_div, min_ble]
  exact slab36Nat_eq ..

private def div720Sign (pos neg : ℕ) : ℕ × ℕ :=
  match Nat.ble neg pos with
  | true => (Nat.div (Nat.sub pos neg) 720, 0)
  | false => (0, Nat.div (Nat.sub neg pos) 720)

private theorem div720Sign_eq {pos neg : ℕ} {q : ℤ} (h : (pos : ℤ) - neg = 720 * q) :
    ((div720Sign pos neg).1 : ℤ) - (div720Sign pos neg).2 = q := by
  unfold div720Sign
  cases hc : Nat.ble neg pos
  · have hlt : ¬ neg ≤ pos := fun hh => by rw [Nat.ble_eq.mpr hh] at hc; exact Bool.false_ne_true hc.symm
    simp only [pt_sub, pt_div]; omega
  · have hle : neg ≤ pos := Nat.ble_eq.mp hc
    simp only [pt_sub, pt_div]; omega

def quick36Nat (w z p R m : ℕ) : ℕ × ℕ :=
  let B := Nat.sub (Nat.add w z) (Nat.add (Nat.mul 2 R) 2)
  let Z₀ := Nat.sub (Nat.add p z) (Nat.add R 1)
  let n := Nat.add (match Nat.ble B Z₀ with | true => B | false => Z₀) 1
  let lim := Nat.sub (Nat.add (Nat.mul 2 Z₀) 2) B
  let l := match Nat.ble n lim with | true => n | false => lim
  let f := slabAtNat m (Nat.sub (Nat.add R 1) z) B Z₀
  let r1 := fifthPanelSign f 0 l
  let r2 := fifthPanelSign f l n
  div720Sign (Nat.add r1.1 r2.1) (Nat.add r1.2 r2.2)

theorem quick36Nat_eq (w z p R m : ℕ) :
    ((quick36Nat w z p R m).1 : ℤ) - (quick36Nat w z p R m).2 =
    quick36 w z p R m := by
  unfold quick36Nat quick36
  dsimp only
  simp only [pt_add, pt_mul, pt_sub, pt_div, min_ble]
  set B := w + z - (2 * R + 2)
  set Z₀ := p + z - (R + 1)
  set n := min B Z₀ + 1
  set l := min n (2 * Z₀ + 2 - B)
  have hln : l ≤ n := min_le_left ..
  have hsum : fifthPanel (slabAt m (R + 1 - z) B Z₀) 0 l +
      fifthPanel (slabAt m (R + 1 - z) B Z₀) l n =
      720 * ((∑ t ∈ Finset.Ico 0 l, slabAt m (R + 1 - z) B Z₀ t) +
             (∑ t ∈ Finset.Ico l n, slabAt m (R + 1 - z) B Z₀ t)) := by
    rw [slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) hln (Or.inl (min_le_right ..)),
      slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by omega)]
    ring
  set q := (∑ t ∈ Finset.Ico 0 l, slabAt m (R + 1 - z) B Z₀ t) +
           (∑ t ∈ Finset.Ico l n, slabAt m (R + 1 - z) B Z₀ t)
  have e1 := fifthPanelSign_eq (slabAtNat m (R + 1 - z) B Z₀) 0 l
  have e2 := fifthPanelSign_eq (slabAtNat m (R + 1 - z) B Z₀) l n
  have hfun : (fun k => ((slabAtNat m (R + 1 - z) B Z₀ k).1 : ℤ) - (slabAtNat m (R + 1 - z) B Z₀ k).2) =
      slabAt m (R + 1 - z) B Z₀ := funext (fun k => slabAtNat_eq m (R + 1 - z) B Z₀ k)
  rw [hfun] at e1 e2
  have hPN : (( (fifthPanelSign (slabAtNat m (R + 1 - z) B Z₀) 0 l).1 +
                (fifthPanelSign (slabAtNat m (R + 1 - z) B Z₀) l n).1 : ℕ) : ℤ) -
             (( (fifthPanelSign (slabAtNat m (R + 1 - z) B Z₀) 0 l).2 +
                (fifthPanelSign (slabAtNat m (R + 1 - z) B Z₀) l n).2 : ℕ) : ℤ) = 720 * q := by
    push_cast; linarith
  rw [hsum, show (720 * q) / 720 = q by omega]
  exact div720Sign_eq hPN

namespace Four

structure QuadraticNat where
  lPos : ℕ
  lNeg : ℕ
  mPos : ℕ
  mNeg : ℕ
  rPos : ℕ
  rNeg : ℕ

def samplesNat (w z p R : ℕ) : QuadraticNat :=
  let q0 := quick36Nat w z p R 0
  let q1 := quick36Nat w z p R 1
  let q2 := quick36Nat w z p R 2
  ⟨q0.1, q0.2, q1.1, q1.2, q2.1, q2.2⟩

def QuadraticNat.eval (Q : QuadraticNat) (m : ℕ) : ℕ × ℕ :=
  match m with
  | 0 => (Nat.mul 2 Q.lPos, Nat.mul 2 Q.lNeg)
  | 1 => (Nat.mul 2 Q.mPos, Nat.mul 2 Q.mNeg)
  | m =>
    let m1 := Nat.sub m 1
    let m2 := Nat.sub m 2
    let a := Nat.mul m1 m2
    let b := Nat.mul (Nat.mul 2 m) m2
    let c := Nat.mul m m1
    (Nat.add (Nat.add (Nat.mul a Q.lPos) (Nat.mul b Q.mNeg)) (Nat.mul c Q.rPos),
     Nat.add (Nat.add (Nat.mul a Q.lNeg) (Nat.mul b Q.mPos)) (Nat.mul c Q.rNeg))

theorem QuadraticNat.eval_eq {Q : QuadraticNat} {Q' : Quadratic}
    (hl : (Q.lPos : ℤ) - Q.lNeg = Q'.left)
    (hm : (Q.mPos : ℤ) - Q.mNeg = Q'.mid)
    (hr : (Q.rPos : ℤ) - Q.rNeg = Q'.right) (m : ℕ) :
    ((Q.eval m).1 : ℤ) - (Q.eval m).2 = Q'.cost (m : ℤ) := by
  match m with
  | 0 =>
    unfold QuadraticNat.eval Quadratic.cost
    simp only [pt_mul, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat]
    linarith
  | 1 =>
    unfold QuadraticNat.eval Quadratic.cost
    simp only [pt_mul, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith
  | k + 2 =>
    unfold QuadraticNat.eval Quadratic.cost
    dsimp only
    simp only [pt_add, pt_mul, pt_sub]
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 2 - 2 = k := by omega
    rw [h1, h2]
    push_cast
    rw [← hl, ← hm, ← hr]
    ring

theorem samplesNat_eval (w z p R m : ℕ) :
    (((samplesNat w z p R).eval m).1 : ℤ) - ((samplesNat w z p R).eval m).2 =
    (samples w z p R).cost (m : ℤ) :=
  QuadraticNat.eval_eq (quick36Nat_eq w z p R 0) (quick36Nat_eq w z p R 1) (quick36Nat_eq w z p R 2) m

end Four
end Aster71.Bevel.Tilt
end
end PureNatTilt

noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
private theorem fl_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fl_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fl_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fl_div (a b : ℕ) : Nat.div a b = a / b := rfl

private def flRowNum (a b c d e f n : ℕ) : ℕ :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  let t1 := Nat.mul (Nat.mul (Nat.mul 60 n) a) d
  let t2 := Nat.mul (Nat.mul (Nat.mul 30 s) b) d
  let t3 := Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))
  let t4 := Nat.mul (Nat.mul g b) f
  let t5 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f
  let pos := Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5
  let neg := Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c))
  Nat.sub pos neg

private theorem flRowNum_eq (a b c d e f n : ℕ) :
    flRowNum a b c d e f n = rowNumerator a b c d e f n := rfl

private def flTicketRow (n v f2 a b x r : ℕ) : ℕ :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  let m1 := Nat.div (Nat.sub (Nat.add n 3) r) 4
  let m2 := Nat.add (Nat.div q v) 1
  let k := match Nat.ble m1 m2 with | true => m1 | false => m2
  flRowNum a b 4 (Nat.mul q1 d) (Nat.mul v (Nat.add d (Nat.mul 2 q1))) f2 k

private theorem flTicketRow_eq (n v x r : ℕ) :
    flTicketRow n v (2 * v ^ 2) ((r / 2 + 1) * ((r + 1) / 2 + 1)) (2 * (r / 2 + 1 + ((r + 1) / 2 + 1))) x r =
    ticketRow n v x r := by
  unfold flTicketRow ticketRow
  dsimp only
  rw [flRowNum_eq]
  simp only [fl_add, fl_mul, fl_sub, fl_div]
  congr 1
  cases hq : Nat.ble ((n + 3 - r) / 4) ((x - v * r) / 4 / v + 1)
  · have hlt : ¬ (n + 3 - r) / 4 ≤ (x - v * r) / 4 / v + 1 := fun h => by
      rw [Nat.ble_eq.mpr h] at hq; exact Bool.false_ne_true hq.symm
    exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp hq)).symm

private def flSpan (n v f2 x : ℕ) : ℕ :=
  Nat.div
    (Nat.add
      (Nat.add (flTicketRow n v f2 1 4 x 0) (flTicketRow n v f2 4 8 x 2))
      (Nat.add (flTicketRow n v f2 2 6 x 1) (flTicketRow n v f2 6 10 x 3)))
    60

private theorem flSpan_eq2 (n x : ℕ) : flSpan n 2 8 x = fastSpan n 2 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 2 x 0, ← flTicketRow_eq n 2 x 1, ← flTicketRow_eq n 2 x 2, ← flTicketRow_eq n 2 x 3]
  rfl

private theorem flSpan_eq1 (n x : ℕ) : flSpan n 1 2 x = fastSpan n 1 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 1 x 0, ← flTicketRow_eq n 1 x 1, ← flTicketRow_eq n 1 x 2, ← flTicketRow_eq n 1 x 3]
  rfl

def nfastLine (a w y m : ℕ) :=
  let base := Nat.add m w
  let a1 := Nat.add a 1
  Nat.sub (flSpan y 2 8 (Nat.sub (Nat.add base y) a1)) (flSpan y 1 2 (Nat.sub base a1))

def nchecksFit (a w z p Y₀ m : ℕ) :=
  Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 Y₀) w &&
  Nat.ble Y₀ (Nat.mul 2 z) && Nat.ble Y₀ p &&
  Nat.ble (Nat.add m Y₀) a &&
  Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
  Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))

def nbulkTest (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  match Nat.ble w z with
  | true =>
    Nat.ble w a && Nat.ble (Nat.sub w u) (Nat.sub a b) &&
    Nat.ble w (Nat.add (Nat.mul 2 p) 1) &&
    Nat.ble (Nat.sub w u) (Nat.add (Nat.mul 2 (Nat.sub p r₀)) 1) &&
    Nat.ble (Nat.sub w u) (Nat.sub z t₀) &&
    Nat.ble (costFast a w m) (Nat.add δ (costFast (Nat.sub a b) (Nat.sub w u) (Nat.sub m j)))
  | false =>
    match Nat.ble w (Nat.add (Nat.mul 2 p) 1) with
    | true =>
      Nat.ble (Nat.sub w u) (Nat.add (Nat.mul 2 (Nat.sub p r₀)) 1) &&
      Trim.testStepAt t₀ a w z b u m 0 δ j
    | false =>
      match Nat.beq t₀ 2 && Nat.beq u 6 with
      | true =>
        Nat.ble (Nat.mul 3 z) w && Nat.ble (Nat.mul 3 (Nat.sub z 2)) (Nat.sub w 6) &&
        Hinge.approvedN a w z p b r₀ m δ j
      | false =>
        Nat.ble (Nat.mul 3 z) w && Nat.ble (Nat.mul 3 (Nat.sub z t₀)) (Nat.sub w u) &&
        Hinge.pairApprovedN a w z p b u t₀ r₀ m δ j

def nrebateTest (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) :=
  let out := Nat.add (nfastLine (Nat.sub a b) (Nat.sub w u) Y₁ (Nat.sub m j))
    (shock a w z Y₀ m (Nat.sub a b) (Nat.sub w u) (Nat.sub z t₀) Y₁ (Nat.sub m j))
  let income := Nat.add (nfastLine a w Y₀ m) δ
  Nat.ble out income && nbulkTest b u a w z p t₀ r₀ m j (Nat.sub income out)

namespace Flat
def nstep (b u a w Y₀ Y₁ m j δ : ℕ) :=
  let out := nfastLine (Nat.sub a b) (Nat.sub w u) Y₁ (Nat.sub m j)
  let income := Nat.add (nfastLine a w Y₀ m) δ
  Nat.ble out income && bulkTest b u a w m j (Nat.sub income out)

def ntestOrder (b u a w y l t j δ : ℕ) :=
  let z := localTrim b u a w y t
  let v := Nat.sub (Nat.add z l) (Nat.add b u)
  Nat.ble (Nat.add b u) (Nat.add l z) && easy a w z t && easy (Nat.sub a b) (Nat.sub w u) v (Nat.sub t j) &&
    nstep b u a w z v t j δ
end Flat

def nadjustedTest (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  let trim := adjust b u a w z p t₀ r₀ L₁ (Nat.sub (Nat.add a w) L₀) t j
  let U := Nat.sub (Nat.add a w) trim
  let v := Nat.sub (Nat.add (Nat.sub a b) (Nat.sub w u)) (Nat.sub U L₁)
  Nat.ble L₀ U && Nat.ble (Nat.sub U L₁) (Nat.add (Nat.sub a b) (Nat.sub w u)) && Nat.ble v trim &&
    nchecksFit a w z p trim t && nchecksFit (Nat.sub a b) (Nat.sub w u) (Nat.sub z t₀) (Nat.sub p r₀) v (Nat.sub t j) &&
    nrebateTest b u a w z p t₀ r₀ trim v t j c

def nmeterAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  match Nat.beq z w && Nat.beq p w && Nat.beq t₀ u && Nat.beq r₀ u with
  | true => Flat.ntestOrder b u a w (Nat.sub (Nat.add a w) L₀) L₁ t j c
  | false => nadjustedTest b u a w z p t₀ r₀ L₀ L₁ t j c

def nfeeAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  match Nat.ble (Nat.add a w) L₀ with
  | true => Nat.ble (Nat.add (Nat.sub a b) (Nat.sub w u)) (Nat.sub L₀ L₁) && nbulkTest b u a w z p t₀ r₀ t j c
  | false => nmeterAt b u a w z p t₀ r₀ L₀ L₁ t j c

def nvaultCheck (b u a w z p t r g y m e δ M B C : ℕ) :=
  Nat.ble b a && Nat.ble u w && Nat.ble t z && Nat.ble r p &&
  Nat.ble (Nat.add b g) (Nat.sub (Nat.add a w) y) &&
  hotTest (Nat.sub a b) (Nat.sub w u) (Nat.sub z t) (Nat.sub p r) m &&
  Tests.check (fun j =>
    let θ := payAt m e 0 j
    let U := Nat.sub (Nat.add a w) (trimAt b u a w z p 0 t r 0 g y θ j)
    let cost := Nat.mul B (Nat.sub M j)
    let cap := Nat.add δ C
    Nat.ble (Nat.sub (Nat.add a w) y) U && Nat.ble cost cap &&
    nfeeAt b u a w z p t r U (Nat.add b g) θ j (Nat.sub cap cost)) (Nat.add (Nat.add b u) 1)

namespace Tilt.Four

def nrimCheck (a w z p R m : ℕ) : Bool :=
  Nat.ble (Nat.add m w) (Nat.add a R) &&
  Nat.ble (Nat.mul 2 w) (Nat.add m R) &&
  Nat.ble (Nat.mul 2 z) R &&
  Nat.ble p R &&
  Nat.ble (Nat.mul 3 z) w &&
  Nat.ble (Nat.add R 1) (Nat.add p z) &&
  Nat.ble (Nat.add (Nat.mul 2 R) 2) (Nat.add w z)

def nfourthTest (X₀ Y₀ : QuadraticNat) (b u A w z p R r G y θ j δ : ℕ) : Bool :=
  let U := Nat.sub (Nat.add A w) y
  let A' := Nat.sub A b
  let w' := Nat.sub w u
  let v := Nat.sub (Nat.add A' w') (Nat.sub U (Nat.add b G))
  let x := X₀.eval θ
  let yv := Y₀.eval (Nat.sub θ j)
  let allowPos := Nat.add (Nat.add (Nat.mul 72 δ) x.1) yv.2
  let allowNeg := Nat.add x.2 yv.1
  Nat.ble y (Nat.add A w) &&
  Nat.ble (Nat.add b G) U &&
  Nat.ble (Nat.sub U (Nat.add b G)) (Nat.add A' w') &&
  Nat.ble v y && Nat.ble y R && Nat.ble v (Nat.sub R 4) &&
  Nat.ble allowNeg allowPos &&
  nrimCheck A w z p R θ &&
  nrimCheck A' w' (Nat.sub z 2) (Nat.sub p r) (Nat.sub R 4) (Nat.sub θ j) &&
  nchecksFit A w z p y θ &&
  nchecksFit A' w' (Nat.sub z 2) (Nat.sub p r) v (Nat.sub θ j) &&
  nrebateTest b u A w z p 2 r y v θ j (Nat.div (Nat.sub allowPos allowNeg) 72)

def nbarTest (X₀ Y₀ : QuadraticNat) (b u a w z p R r g y m e δ M B C j : ℕ) : Bool :=
  let t := payAt m e 0 j
  let θ := anchor w u R t j
  let A := raisedDegree a w b u R θ j
  let f := tightened b u a w z p R r g y θ j
  let cost := Nat.mul B (Nat.sub M j)
  let cap := Nat.add δ C
  Nat.ble a A && Nat.ble (Nat.sub (Nat.add a w) y) (Nat.sub (Nat.add A w) f) &&
  Nat.ble t θ && Nat.ble θ m && Nat.ble cost cap &&
  hotTest (Nat.sub A b) (Nat.sub w u) (Nat.sub z 2) (Nat.sub p r) m &&
  nfourthTest X₀ Y₀ b u A w z p R r g f θ j (Nat.sub cap cost)

def nbarsWith (X₀ Y₀ : QuadraticNat) (b u a w z p R r g y m e δ M B C : ℕ) : Bool :=
  Nat.ble b a && Nat.ble u w && Nat.ble 2 z && Nat.ble r p && Nat.ble 4 R &&
  Nat.ble (Nat.add b g) (Nat.sub (Nat.add a w) y) &&
  Tests.check (nbarTest X₀ Y₀ b u a w z p R r g y m e δ M B C) (Nat.add (Nat.add b u) 1)

structure QuadCache where
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  q4 : ℕ
  X₀ : QuadraticNat
  Y₀ : QuadraticNat

def makeQuadCache (b u r a w z p R : ℕ) : QuadCache :=
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z 2
  let p' := Nat.sub p r
  let R' := Nat.sub R 4
  ⟨rapidFullNat a w z p R 1 0 0 0,
   rapidFullNat a w z p R 0 1 0 0,
   rapidFullNat a w z p R 0 0 1 0,
   rapidFullNat a w z p R 0 0 0 1,
   rapidFullNat a' w' z' p' R' 1 0 0 0,
   rapidFullNat a' w' z' p' R' 0 1 0 0,
   rapidFullNat a' w' z' p' R' 0 0 1 0,
   rapidFullNat a' w' z' p' R' 0 0 0 1,
   samplesNat w z p R,
   samplesNat w' z' p' R'⟩

def cornerFast (e1 e2 e3 e4 f1 f2 f3 f4 l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (Nat.add 131071 h) L m e
  let l1 := Nat.add l 1
  let lhs := Nat.add
    (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul n f1) (Nat.mul 131071 e2)) (Nat.mul h e3)) (Nat.mul 262144 δ)) c))
    (Nat.mul h e4)
  let rhs := Nat.add
    (Nat.mul l1 (Nat.add (Nat.add (Nat.add
      (Nat.mul n e1) (Nat.mul L f1)) (Nat.mul 131071 f2)) (Nat.mul h f3)))
    (Nat.mul h f4)
  Nat.ble (Nat.add lhs 1) rhs

def nlocalOK (a w z p R₀ L : ℕ) : Bool :=
  nchecksFit a w z p (Nat.sub (Nat.add a w) L) 0 &&
  Nat.ble (Nat.sub (Nat.add a w) L) R₀ && Nat.ble w a &&
  Nat.beq R₀ (Nat.mul 2 z) && Nat.ble z p && Nat.ble p R₀ && Nat.ble (Nat.mul 2 R₀) w

end Tilt.Four

def basicCornerFast (e1 e2 e3 e4 f1 f2 f3 f4 l m e δ c L h : ℕ) : Bool :=
  let n := limitAt (Nat.add 131071 h) L m e
  let l1 := Nat.add l 1
  let lhs := Nat.add
    (Nat.mul l1 (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul n f1) (Nat.mul 131071 e2)) (Nat.mul h e3)) (Nat.mul 262144 δ)) c))
    (Nat.mul h e4)
  let rhs := Nat.add
    (Nat.mul l1 (Nat.add (Nat.add (Nat.add
      (Nat.mul n e1) (Nat.mul L f1)) (Nat.mul 131071 f2)) (Nat.mul h f3)))
    (Nat.mul h f4)
  Nat.ble (Nat.add lhs 1) rhs

end Aster71.Bevel
end

noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable {a b c d e f g h i j l m n p q r s t u v w y z L δ M B C Z₀ R : ℕ}

theorem nfast_eq (a w y m : ℕ) : nfastLine a w y m = fastLine a w y m := by
  unfold nfastLine fastLine
  simp only [fl_add, fl_sub, flSpan_eq2, flSpan_eq1]

theorem nfit_eq (a w z p y m : ℕ) : nchecksFit a w z p y m = checksFit a w z p y m := by
  apply Bool.eq_iff_iff.mpr
  simp only [nchecksFit, checksFit, decide_eq_true_eq, Bool.and_eq_true, Nat.ble_eq, fl_add, fl_mul, and_assoc]

theorem nbulk_ok (h : nbulkTest b u a w z p t r m j δ = true) :
    bulkTest b u a w z p t r m j δ = true := by
  unfold nbulkTest at h
  unfold bulkTest
  cases hwz : Nat.ble w z
  · have hnz : ¬ w ≤ z := fun hc => by rw [Nat.ble_eq.mpr hc] at hwz; exact Bool.false_ne_true hwz.symm
    rw [hwz] at h; rw [if_neg hnz]
    cases hwp : Nat.ble w (Nat.add (Nat.mul 2 p) 1)
    · have hnp : ¬ w ≤ 2 * p + 1 := fun hc => by
        rw [fl_add, fl_mul] at hwp; rw [Nat.ble_eq.mpr hc] at hwp; exact Bool.false_ne_true hwp.symm
      rw [hwp] at h; rw [if_neg hnp]
      cases htu : (Nat.beq t 2 && Nat.beq u 6)
      · have hntu : ¬ (t = 2 ∧ u = 6) := fun hc => by
          have : (Nat.beq t 2 && Nat.beq u 6) = true := by
            rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; exact hc
          rw [this] at htu; exact Bool.false_ne_true htu.symm
        rw [htu] at h; rw [if_neg hntu]
        simp only [Bool.and_eq_true, Nat.ble_eq, fl_mul, fl_sub, decide_eq_true_eq] at h ⊢
        exact ⟨⟨h.1.1, h.1.2⟩, Hinge.pairApprovedN_sound h.2⟩
      · have htu' : t = 2 ∧ u = 6 := by
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at htu; exact htu
        rw [htu] at h; rw [if_pos htu']
        simp only [Bool.and_eq_true, Nat.ble_eq, fl_mul, fl_sub, decide_eq_true_eq] at h ⊢
        exact ⟨⟨htu'.1, htu'.2, h.1.1, h.1.2⟩, Hinge.approvedN_sound h.2⟩
    · have hwp' : w ≤ 2 * p + 1 := Nat.ble_eq.mp hwp
      rw [hwp] at h; rw [if_pos hwp']
      simp only [Bool.and_eq_true, Nat.ble_eq, fl_add, fl_mul, fl_sub, decide_eq_true_eq] at h ⊢
      exact h
  · have hwz' : w ≤ z := Nat.ble_eq.mp hwz
    rw [hwz] at h; rw [if_pos hwz']
    simp only [Bool.and_eq_true, Nat.ble_eq, fl_add, fl_mul, fl_sub, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem nrebate_ok (h : nrebateTest b u a w z p t r i l m j δ = true) :
    rebateTest b u a w z p t r i l m j δ = true := by
  simp only [nrebateTest, rebateTest, nfast_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq,
    fl_add, fl_sub] at h ⊢
  exact ⟨h.1, nbulk_ok h.2⟩

theorem nfee_ok (h : nfeeAt b u a w z p t r i l m j δ = true) :
    feeAt b u a w z p t r i l m j δ = true := by
  unfold nfeeAt at h; unfold feeAt
  cases haw : Nat.ble (Nat.add a w) i
  · have hn : ¬ a + w ≤ i := fun hc => by rw [fl_add] at haw; rw [Nat.ble_eq.mpr hc] at haw; exact Bool.false_ne_true haw.symm
    rw [haw] at h; rw [if_neg hn]
    unfold nmeterAt at h; unfold meterAt
    cases hfl : (Nat.beq z w && Nat.beq p w && Nat.beq t u && Nat.beq r u)
    · have hnf : ¬ (z = w ∧ p = w ∧ t = u ∧ r = u) := fun hc => by
        have : (Nat.beq z w && Nat.beq p w && Nat.beq t u && Nat.beq r u) = true := by
          simp only [Bool.and_eq_true, Nat.beq_eq]; exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2⟩
        rw [this] at hfl; exact Bool.false_ne_true hfl.symm
      rw [hfl] at h; rw [if_neg hnf]
      simp only [nadjustedTest, adjustedTest, nfit_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq,
        fl_add, fl_sub] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, nrebate_ok h6⟩
    · have hf : z = w ∧ p = w ∧ t = u ∧ r = u := by
        simp only [Bool.and_eq_true, Nat.beq_eq] at hfl
        exact ⟨hfl.1.1.1, hfl.1.1.2, hfl.1.2, hfl.2⟩
      rw [hfl] at h; rw [if_pos hf]
      simp only [Flat.ntestOrder, Flat.testOrder, Flat.nstep, Flat.step, nfast_eq,
        Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub] at h ⊢
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
  · have hy : a + w ≤ i := Nat.ble_eq.mp haw
    rw [haw] at h; rw [if_pos hy]
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub] at h ⊢
    exact ⟨h.1, nbulk_ok h.2⟩

theorem liftTests {f g : ℕ → Bool} (hf : Tests.check f n = true)
    (h : ∀ j, f j = true → g j = true) : Tests.check g n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tests.check, Bool.and_eq_true] at hf ⊢
    exact ⟨h n hf.1, ih hf.2⟩

theorem nvault_ok (h : nvaultCheck b u a w z p t r g y m e δ M B C = true) :
    vaultCheck b u a w z p t r g y m e δ M B C = true := by
  simp only [nvaultCheck, vaultCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq,
    fl_add, fl_sub, fl_mul] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, liftTests h7 ?_⟩
  intro j hj
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub, fl_mul] at hj ⊢
  exact ⟨⟨hj.1.1, hj.1.2⟩, nfee_ok hj.2⟩

namespace Tilt.Four

theorem nrimCheck_eq (a w z p R m : ℕ) : nrimCheck a w z p R m = rimCheck a w z p R m := by
  apply Bool.eq_iff_iff.mpr
  simp only [nrimCheck, rimCheck, decide_eq_true_eq, Bool.and_eq_true, Nat.ble_eq, fl_add, fl_mul, and_assoc]

theorem nlocalOK_eq (a w z p R₀ L : ℕ) : nlocalOK a w z p R₀ L = localOK a w z p R₀ L := by
  apply Bool.eq_iff_iff.mpr
  simp only [nlocalOK, localOK, nfit_eq, decide_eq_true_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
    fl_add, fl_sub, fl_mul, and_assoc]

theorem nfourthTest_ok {b u A w z p R r G y θ j δ : ℕ}
    (h : nfourthTest (samplesNat w z p R) (samplesNat (w - u) (z - 2) (p - r) (R - 4))
      b u A w z p R r G y θ j δ = true) :
    fourthTest (samples w z p R) (samples (w - u) (z - 2) (p - r) (R - 4))
      b u A w z p R r G y θ j δ = true := by
  simp only [nfourthTest, fourthTest, nrimCheck_eq, nfit_eq, Bool.and_eq_true,
    Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub, fl_mul, fl_div] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have hx := samplesNat_eval w z p R θ
  have hy := samplesNat_eval (w - u) (z - 2) (p - r) (R - 4) (θ - j)
  have hallow : (72 * (δ : ℤ) + (samples w z p R).cost (θ : ℤ) -
      (samples (w - u) (z - 2) (p - r) (R - 4)).cost ((θ - j : ℕ) : ℤ)) =
      ((72 * δ + ((samplesNat w z p R).eval θ).1 +
        ((samplesNat (w - u) (z - 2) (p - r) (R - 4)).eval (θ - j)).2 : ℕ) : ℤ) -
      (((samplesNat w z p R).eval θ).2 +
        ((samplesNat (w - u) (z - 2) (p - r) (R - 4)).eval (θ - j)).1 : ℕ) := by
    push_cast; linarith
  have hnn : 0 ≤ 72 * (δ : ℤ) + (samples w z p R).cost (θ : ℤ) -
      (samples (w - u) (z - 2) (p - r) (R - 4)).cost ((θ - j : ℕ) : ℤ) := by
    rw [hallow]; omega
  have htoNat : (72 * (δ : ℤ) + (samples w z p R).cost (θ : ℤ) -
      (samples (w - u) (z - 2) (p - r) (R - 4)).cost ((θ - j : ℕ) : ℤ)).toNat =
      72 * δ + ((samplesNat w z p R).eval θ).1 +
        ((samplesNat (w - u) (z - 2) (p - r) (R - 4)).eval (θ - j)).2 -
      (((samplesNat w z p R).eval θ).2 +
        ((samplesNat (w - u) (z - 2) (p - r) (R - 4)).eval (θ - j)).1) := by
    rw [hallow]; omega
  rw [htoNat]
  exact ⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, hnn⟩, h8⟩, h9⟩, h10⟩, h11⟩, nrebate_ok h12⟩

theorem nbarsWith_ok {b u a w z p R r g y m e δ M B C : ℕ}
    (h : nbarsWith (samplesNat w z p R) (samplesNat (w - u) (z - 2) (p - r) (R - 4))
      b u a w z p R r g y m e δ M B C = true) :
    bars b u a w z p R r g y m e δ M B C = true := by
  simp only [nbarsWith, bars, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, liftTests h7 ?_⟩
  intro j hj
  simp only [nbarTest, barTest, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub, fl_mul] at hj ⊢
  rcases hj with ⟨⟨⟨⟨⟨⟨j1, j2⟩, j3⟩, j4⟩, j5⟩, j6⟩, j7⟩
  exact ⟨⟨⟨j1, j2, j3, j4, j5⟩, j6⟩, nfourthTest_ok j7⟩

theorem cornerFast_eq {b u a w z p R L₀ r L₁ l m e δ c L h : ℕ} :
    cornerFast
      (rapidFullNat a w z p R 1 0 0 0 - fastRows a w (a + w - L₀) 1 0 0 0)
      (rapidFullNat a w z p R 0 1 0 0 - fastRows a w (a + w - L₀) 0 1 0 0)
      (rapidFullNat a w z p R 0 0 1 0 - fastRows a w (a + w - L₀) 0 0 1 0)
      (rapidFullNat a w z p R 0 0 0 1 - fastRows a w (a + w - L₀) 0 0 0 1)
      (rapidFullNat (a - b) (w - u) (z - 2) (p - r) (R - 4) 1 0 0 0 -
        fastRows (a - b) (w - u) (a - b + (w - u) - (L₀ - L₁)) 1 0 0 0)
      (rapidFullNat (a - b) (w - u) (z - 2) (p - r) (R - 4) 0 1 0 0 -
        fastRows (a - b) (w - u) (a - b + (w - u) - (L₀ - L₁)) 0 1 0 0)
      (rapidFullNat (a - b) (w - u) (z - 2) (p - r) (R - 4) 0 0 1 0 -
        fastRows (a - b) (w - u) (a - b + (w - u) - (L₀ - L₁)) 0 0 1 0)
      (rapidFullNat (a - b) (w - u) (z - 2) (p - r) (R - 4) 0 0 0 1 -
        fastRows (a - b) (w - u) (a - b + (w - u) - (L₀ - L₁)) 0 0 0 1)
      l m e δ c L h =
    cornerB b u a w z p R L₀ 2 r 4 L₁ l m e δ c L h := by
  apply Bool.eq_iff_iff.mpr
  unfold cornerFast cornerB economic
  dsimp only
  simp only [rapidFullNat_eq, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_mul]
  exact Nat.succ_le_iff

end Tilt.Four

theorem basicCornerFast_eq {b u a w z p L₀ t r L₁ l m e δ c L h : ℕ} :
    basicCornerFast
      (valueCount a w z p L₀) (valueDegree a w z p L₀) (valueDepth a w z p L₀) (valuePoles a w z p L₀)
      (valueCount (a - b) (w - u) (z - t) (p - r) (L₀ - L₁))
      (valueDegree (a - b) (w - u) (z - t) (p - r) (L₀ - L₁))
      (valueDepth (a - b) (w - u) (z - t) (p - r) (L₀ - L₁))
      (valuePoles (a - b) (w - u) (z - t) (p - r) (L₀ - L₁))
      l m e δ c L h =
    cornerB b u a w z p L₀ t r L₁ l m e δ c L h := by
  apply Bool.eq_iff_iff.mpr
  simp only [basicCornerFast, cornerB, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_mul]
  exact Nat.succ_le_iff

def Window.nbasic (x : Window) (T : Stipend) (b u g a w z p t r l d c : ℕ) : Bool :=
  let L₀ := Nat.sub (Nat.add a w) x.trim
  let L₁ := Nat.add b g
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z t
  let p' := Nat.sub p r
  let L₀' := Nat.sub L₀ L₁
  x.guard T b a d &&
  Nat.ble a l && Nat.ble a L₀ && Nat.ble a' L₀' &&
  ready a w z p L₀ && ready a' w' z' p' L₀' &&
  (let e1 := valueCount a w z p L₀
   let e2 := valueDegree a w z p L₀
   let e3 := valueDepth a w z p L₀
   let e4 := valuePoles a w z p L₀
   let f1 := valueCount a' w' z' p' L₀'
   let f2 := valueDegree a' w' z' p' L₀'
   let f3 := valueDepth a' w' z' p' L₀'
   let f4 := valuePoles a' w' z' p' L₀'
   let lo1 := match Nat.ble x.lower (Nat.mul 132078 b) with | true => Nat.mul 132078 b | false => x.lower
   let b0 := x.bound 0
   basicCornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride b0 c x.lower 0 &&
   basicCornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride x.charge c lo1 1007 &&
   basicCornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride b0 c x.upper 0 &&
   basicCornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride x.charge c x.upper 1007) &&
  nvaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.nbasic_ok {x : Window} {T : Stipend}
    (h : x.nbasic T b u g a w z p t r l d c = true) :
    x.basic T b u g a w z p t r l d c = true := by
  have hmax : (match Nat.ble x.lower (132078 * b) with | true => 132078 * b | false => x.lower) =
      max x.lower (132078 * b) := by
    cases hq : Nat.ble x.lower (132078 * b)
    · have hlt : ¬ x.lower ≤ 132078 * b := fun hc => by rw [Nat.ble_eq.mpr hc] at hq; exact Bool.false_ne_true hq.symm
      exact (Nat.max_eq_left (Nat.le_of_not_ge hlt)).symm
    · exact (Nat.max_eq_right (Nat.ble_eq.mp hq)).symm
  simp only [nbasic, basic, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq,
    fl_add, fl_sub, fl_mul] at h ⊢
  rw [hmax, basicCornerFast_eq, basicCornerFast_eq, basicCornerFast_eq, basicCornerFast_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩⟩, hv⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, ⟨h2, h3, h4⟩⟩, h5⟩, h6⟩, c1⟩, c2⟩, c3⟩, c4⟩, nvault_ok hv⟩

def Window.nquadWith (C : Tilt.Four.QuadCache) (x : Window) (T : Stipend)
    (b u g a w z p R r l d c : ℕ) : Bool :=
  let L₀ := Nat.sub (Nat.add a w) x.trim
  let L₁ := Nat.add b g
  let a' := Nat.sub a b
  let w' := Nat.sub w u
  let z' := Nat.sub z 2
  let p' := Nat.sub p r
  let R' := Nat.sub R 4
  let L₀' := Nat.sub L₀ L₁
  x.guard T b a d &&
  Nat.ble a l && Nat.ble a L₀ && Nat.ble a' L₀' &&
  Tilt.Four.nlocalOK a w z p R L₀ && Tilt.Four.nlocalOK a' w' z' p' R' L₀' &&
  (let y0 := Nat.sub (Nat.add a w) L₀
   let y1 := Nat.sub (Nat.add a' w') L₀'
   let e1 := Nat.sub C.r1 (fastRows a w y0 1 0 0 0)
   let e2 := Nat.sub C.r2 (fastRows a w y0 0 1 0 0)
   let e3 := Nat.sub C.r3 (fastRows a w y0 0 0 1 0)
   let e4 := Nat.sub C.r4 (fastRows a w y0 0 0 0 1)
   let f1 := Nat.sub C.q1 (fastRows a' w' y1 1 0 0 0)
   let f2 := Nat.sub C.q2 (fastRows a' w' y1 0 1 0 0)
   let f3 := Nat.sub C.q3 (fastRows a' w' y1 0 0 1 0)
   let f4 := Nat.sub C.q4 (fastRows a' w' y1 0 0 0 1)
   let lo1 := match Nat.ble x.lower (Nat.mul 132078 b) with | true => Nat.mul 132078 b | false => x.lower
   let b0 := x.bound 0
   Tilt.Four.cornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride b0 c x.lower 0 &&
   Tilt.Four.cornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride x.charge c lo1 1007 &&
   Tilt.Four.cornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride b0 c x.upper 0 &&
   Tilt.Four.cornerFast e1 e2 e3 e4 f1 f2 f3 f4 l x.level x.stride x.charge c x.upper 1007) &&
  Tilt.Four.nbarsWith C.X₀ C.Y₀ b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.nquadWith_ok {x : Window} {T : Stipend}
    (h : x.nquadWith (Tilt.Four.makeQuadCache b u r a w z p R) T b u g a w z p R r l d c = true) :
    x.quad T b u g a w z p R r l d c = true := by
  have hmax : (match Nat.ble x.lower (132078 * b) with | true => 132078 * b | false => x.lower) =
      max x.lower (132078 * b) := by
    cases hq : Nat.ble x.lower (132078 * b)
    · have hlt : ¬ x.lower ≤ 132078 * b := fun hc => by rw [Nat.ble_eq.mpr hc] at hq; exact Bool.false_ne_true hq.symm
      exact (Nat.max_eq_left (Nat.le_of_not_ge hlt)).symm
    · exact (Nat.max_eq_right (Nat.ble_eq.mp hq)).symm
  simp only [nquadWith, Tilt.Four.makeQuadCache, quad, Tilt.Four.nlocalOK_eq,
    Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, fl_add, fl_sub, fl_mul] at h ⊢
  rw [hmax, Tilt.Four.cornerFast_eq, Tilt.Four.cornerFast_eq,
    Tilt.Four.cornerFast_eq, Tilt.Four.cornerFast_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩⟩, hv⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, ⟨h2, h3, h4⟩⟩, h5⟩, h6⟩, c1⟩, c2⟩, c3⟩, c4⟩, Tilt.Four.nbarsWith_ok hv⟩

end Aster71.Bevel

namespace Aster71.Step14
open Bevel Swell
variable {k : Info} {g i j : ℕ}

def nscanWQuad (C : Tilt.Four.QuadCache) (s : Sheet) (k : Info) (g : ℕ) :
    ℕ → List Window → Option ℕ
  | i, [] => some i
  | i, x::rest =>
    if Nat.ble x.lower i && Nat.ble s.cut x.trim &&
       (!(Nat.beq s.z s.w) || Nat.beq s.p s.w) &&
       x.nquadWith C (k.fundFor g x) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
    then nscanWQuad C s k g (x.upper + 1) rest else none

def nscanWBasic (s : Sheet) (k : Info) (g : ℕ) :
    ℕ → List Window → Option ℕ
  | i, [] => some i
  | i, x::rest =>
    if Nat.ble x.lower i && Nat.ble s.cut x.trim &&
       (!(Nat.beq s.z s.w) || Nat.beq s.p s.w) &&
       x.nbasic (k.fundFor g x) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c
    then nscanWBasic s k g (x.upper + 1) rest else none

def nscanW (s : Sheet) (k : Info) (g : ℕ) (i : ℕ) (ws : List Window) : Option ℕ :=
  match Nat.beq k.family 2 with
  | true =>
    let C := Tilt.Four.makeQuadCache k.b k.u k.r s.a s.w s.z s.p s.R
    nscanWQuad C s k g i ws
  | false =>
    nscanWBasic s k g i ws

def nscanG (k : Info) (g : ℕ) : ℕ → ℕ → List (Sheet × List Window) → Bool
  | i, j, [] => Nat.ble j i
  | i, j, (s, ws)::rest =>
    if s.test k g then
      match nscanW s k g i ws with
      | some i' => nscanG k g i' j rest
      | none => false
    else false

private theorem zeq_ok {s : Sheet}
    (h : (!(Nat.beq s.z s.w) || Nat.beq s.p s.w) = true) : s.z = s.w → s.p = s.w := by
  intro hz
  rw [hz, Nat.beq_refl] at h
  cases hq : Nat.beq s.p s.w <;> simp_all [Nat.beq_eq]

theorem nscanWQuad_sound {s : Sheet} {k : Info} {g i i' : ℕ} {ws : List Window}
    (hf : k.family = 2) (ht : s.test k g = true)
    (hw : nscanWQuad (Tilt.Four.makeQuadCache k.b k.u k.r s.a s.w s.z s.p s.R) s k g i ws = some i') :
    ∀ L, i ≤ L → L < i' → ∃ x : Window, x.lower ≤ L ∧ L ≤ x.upper ∧ s.check k g x = true := by
  induction ws generalizing i with
  | nil =>
    simp only [nscanWQuad, Option.some.injEq] at hw
    intro L hl hr; omega
  | cons x rest ih =>
    simp only [nscanWQuad] at hw
    split at hw
    · rename_i hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      rcases hok with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      intro L hl hr
      by_cases hu : L ≤ x.upper
      · refine ⟨x, Nat.le_trans h1 hl, hu, ?_⟩
        unfold Sheet.check
        rw [Bool.and_assoc]
        change (s.test k g && s.checkWin k g x) = true
        rw [ht, Bool.true_and]
        simp only [Sheet.checkWin, Bool.and_eq_true, decide_eq_true_eq, hf, ite_true]
        exact ⟨⟨h2, zeq_ok h3⟩, Window.nquadWith_ok h4⟩
      · exact ih hw L (by omega) hr
    · contradiction

theorem nscanWBasic_sound {s : Sheet} {k : Info} {g i i' : ℕ} {ws : List Window}
    (hf : k.family ≠ 2) (ht : s.test k g = true)
    (hw : nscanWBasic s k g i ws = some i') :
    ∀ L, i ≤ L → L < i' → ∃ x : Window, x.lower ≤ L ∧ L ≤ x.upper ∧ s.check k g x = true := by
  induction ws generalizing i with
  | nil =>
    simp only [nscanWBasic, Option.some.injEq] at hw
    intro L hl hr; omega
  | cons x rest ih =>
    simp only [nscanWBasic] at hw
    split at hw
    · rename_i hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      rcases hok with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      intro L hl hr
      by_cases hu : L ≤ x.upper
      · refine ⟨x, Nat.le_trans h1 hl, hu, ?_⟩
        unfold Sheet.check
        rw [Bool.and_assoc]
        change (s.test k g && s.checkWin k g x) = true
        rw [ht, Bool.true_and]
        simp only [Sheet.checkWin, Bool.and_eq_true, decide_eq_true_eq, hf, ite_false]
        exact ⟨⟨h2, zeq_ok h3⟩, Window.nbasic_ok h4⟩
      · exact ih hw L (by omega) hr
    · contradiction

theorem nscanW_sound {s : Sheet} {k : Info} {g i i' : ℕ} {ws : List Window}
    (ht : s.test k g = true) (hw : nscanW s k g i ws = some i') :
    ∀ L, i ≤ L → L < i' → ∃ x : Window, x.lower ≤ L ∧ L ≤ x.upper ∧ s.check k g x = true := by
  unfold nscanW at hw
  cases hq : Nat.beq k.family 2
  · have hne : k.family ≠ 2 := fun h => by rw [h, Nat.beq_refl] at hq; exact Bool.false_ne_true hq.symm
    rw [hq] at hw
    exact nscanWBasic_sound hne ht hw
  · have heq : k.family = 2 := Nat.beq_eq.mp hq
    rw [hq] at hw
    exact nscanWQuad_sound heq ht hw

theorem nscannedG {gs : List (Sheet × List Window)} (hx : nscanG k g i j gs = true) :
    Covered k g i j := by
  intro L hl hr
  induction gs generalizing i with
  | nil =>
    simp only [nscanG, Nat.ble_eq] at hx
    omega
  | cons p rest ih =>
    obtain ⟨s, ws⟩ := p
    simp only [nscanG] at hx
    split at hx
    · rename_i ht
      cases hw : nscanW s k g i ws with
      | none => rw [hw] at hx; contradiction
      | some i' =>
        rw [hw] at hx
        by_cases hL : L < i'
        · obtain ⟨x, h1, h2, h3⟩ := nscanW_sound ht hw L hl hL
          exact ⟨s, x, h1, h2, h3⟩
        · exact ih hx (by omega)
    · contradiction


-- COVER_PACK_V3 (ndd, shc, decWinStream, expandGP, nscannedGP)

def ndd (n xb yb p : ℕ) : Nodes :=
  let origin := p &&& 0xfffffff
  match n with
  | 0 => ⟨origin, []⟩
  | m + 1 =>
    let q1 := p >>> 28
    let x0 := q1 &&& 0xfffff
    let y0 := (q1 >>> 20) &&& 0x3fffffff
    let q2 := q1 >>> 50
    let xm := (1 <<< xb) - 1
    let ym := (1 <<< yb) - 1
    let step := Nat.add xb yb
    let rec go (q x y : ℕ) : ℕ → List Node → List Node
      | 0, acc => acc.reverse
      | r + 1, acc =>
        let nx := Nat.add x (q &&& xm)
        let ny := Nat.add y ((q >>> xb) &&& ym)
        go (q >>> step) nx ny r (⟨nx, ny⟩ :: acc)
    ⟨origin, go q2 x0 y0 m [⟨x0, y0⟩]⟩

def shc (p : ℕ) (fast slow : Nodes) : Sheet :=
  let flags := p &&& 0xf
  let q1 := p >>> 4
  let a := q1 &&& 0xffffff
  let q2 := q1 >>> 24
  let w := q2 &&& 0xffffff
  let q3 := q2 >>> 24
  let (z, p_, q4) :=
    if Nat.beq (flags &&& 1) 0 then
      (q3 &&& 0xffffff, (q3 >>> 24) &&& 0xffffff, q3 >>> 48)
    else (w, w, q3)
  let R := if Nat.beq (flags &&& 2) 0 then 0 else Nat.mul 2 z
  let l := q4 &&& 0xffffffff
  let q5 := q4 >>> 32
  let d := q5 &&& 0xffff
  let q6 := q5 >>> 16
  let (alt, q7) :=
    if Nat.beq (flags &&& 4) 0 then (q6 &&& 0xffffff, q6 >>> 24) else (0, q6)
  let (cut, q8) :=
    if Nat.beq (flags &&& 8) 0 then (q7 &&& 0xfffff, q7 >>> 20) else (0, q7)
  ⟨a, w, z, p_, R, l, d, q8, alt, cut, fast, slow⟩

def fundById (k : Info) (g fid : ℕ) : Stipend :=
  match fid with
  | 0 => k.fund0 g
  | 1 => k.fundH g
  | 2 => k.fund1 g
  | 3 => k.fundTensor g
  | _ => k.fundCube

def decWinStream (k : Info) (g : ℕ) (s : Sheet) (i0 n p : ℕ) : List Window × ℕ :=
  let dub := p &&& 0x1f
  let ch0b := (p >>> 5) &&& 0x7f
  let dchb := (p >>> 12) &&& 0x7f
  let wg0b := (p >>> 19) &&& 0x7f
  let dwgb := (p >>> 26) &&& 0x7f
  let q0 := p >>> 33
  let dum := (1 <<< dub) - 1
  let ch0m := (1 <<< ch0b) - 1
  let dchm := (1 <<< dchb) - 1
  let wg0m := (1 <<< wg0b) - 1
  let dwgm := (1 <<< dwgb) - 1
  let dchStep := Nat.add dchb 1
  let dwgStep := Nat.add dwgb 1
  let ab131 := Nat.mul 131071 (Nat.sub s.a k.b)
  let rec go (q cur prevTr prevSt prevCh prevOrd prevWg : ℕ) (firstCh seenWg : Bool) :
      ℕ → List Window → List Window × ℕ
    | 0, acc => (acc.reverse, cur)
    | r + 1, acc =>
      let du := q &&& dum
      let q1 := q >>> dub
      let up := Nat.add cur du
      let (tr, q2) :=
        if Nat.beq (q1 &&& 1) 1 then (prevTr, q1 >>> 1)
        else ((q1 >>> 1) &&& 0xfffff, q1 >>> 21)
      let (st, q3) :=
        if Nat.beq (q2 &&& 1) 1 then (prevSt, q2 >>> 1)
        else ((q2 >>> 1) &&& 0xffff, q2 >>> 17)
      let minLv := Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul st (Nat.add up 47253)) up) ab131) 178323) 178324
      let (lv, q4) :=
        if Nat.beq (q3 &&& 1) 1 then (minLv, q3 >>> 1)
        else (Nat.add minLv ((q3 >>> 1) &&& 0xffff), q3 >>> 17)
      let (ch, q5) :=
        if firstCh then (q4 &&& ch0m, q4 >>> ch0b)
        else
          let sgn := q4 &&& 1
          let mag := (q4 >>> 1) &&& dchm
          ((if Nat.beq sgn 0 then Nat.add prevCh mag else Nat.sub prevCh mag), q4 >>> dchStep)
      if Nat.beq (q5 &&& 1) 0 then
        let win : Window := ⟨cur, up, tr, lv, st, ch, 0, 0, 0, 0⟩
        go (q5 >>> 1) (Nat.add up 1) tr st ch prevOrd prevWg false seenWg r (win :: acc)
      else
        let q6 := q5 >>> 1
        let fid := q6 &&& 7
        let q7 := q6 >>> 3
        let (ord_, q8) :=
          if Nat.beq (q7 &&& 1) 1 then (prevOrd, q7 >>> 1)
          else ((q7 >>> 1) &&& 0xf, q7 >>> 5)
        let (wg, q9) :=
          if !seenWg then (q8 &&& wg0m, q8 >>> wg0b)
          else
            let sgn := q8 &&& 1
            let mag := (q8 >>> 1) &&& dwgm
            ((if Nat.beq sgn 0 then Nat.add prevWg mag else Nat.sub prevWg mag), q8 >>> dwgStep)
        let T := fundById k g fid
        let reb := Nat.div (Nat.mul wg (Nat.sub (T.floorAt ord_) up)) 262144
        let dec_ := Nat.div (Nat.add (Nat.mul wg (T.depthAt ord_)) 262143) 262144
        let win : Window := ⟨cur, up, tr, lv, st, ch, ord_, wg, reb, dec_⟩
        go q9 (Nat.add up 1) tr st ch ord_ wg false true r (win :: acc)
  go q0 i0 s.cut 0 0 0 0 true false n []

def expandGP (k : Info) (g i : ℕ) : List (Sheet × ℕ × ℕ) → List (Sheet × List Window)
  | [] => []
  | (s, n, p) :: rest =>
    let (ws, i') := decWinStream k g s i n p
    (s, ws) :: expandGP k g i' rest

theorem nscannedGP {k : Info} {g i j : ℕ} {gs : List (Sheet × ℕ × ℕ)}
    (hx : nscanG k g i j (expandGP k g i gs) = true) :
    Covered k g i j := nscannedG hx


end Aster71.Step14
end
