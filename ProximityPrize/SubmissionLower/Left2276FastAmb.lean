import ProximityPrize.SubmissionLower.Left2276ExactAmb

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-!
# Strict-CBV Pure-Nat Exact Ambient Box Column Counts (`ambCount12S`, `ambCount4S`)

Rewrites `Left2276ExactAmb.ambCount12Exact` and `ambCount4Exact` in pure `Nat` with explicit
strict evaluation (`strictN`) so Lean 4's kernel uses C++ GMP primitives without call-by-name
`let` duplication or `Int` overhead (`~12x` faster and `~7x` less memory than `ambCount12Exact`).
Proves bit-exact equality with `Left2276Bank12072.ambCount12` and `Low6969GateBox.ambCount`.
-/

namespace Koala6974.Left2276FastAmb

open Low6969GateCell (denN dg cumP cumQ cappedN capped_eq)
open Koala6974.Left2276ExactAmb (sumDenClass2 sumDenClassTerm sumDenAP sumDgInc sumDgDec
  sumCumAP sumCappedAP sumCappedAP_eq cappedN_of_ge)
open scoped BigOperators

def strictN {α : Sort _} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | Nat.succ n => f (Nat.add n 1)

theorem strictN_eq {α : Sort _} (x : ℕ) (f : ℕ → α) : strictN x f = f x := by
  cases x <;> rfl

@[inline] def mn2 (a b : ℕ) : ℕ := bif Nat.ble a b then a else b
@[inline] def mx2 (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

private theorem mn2_eq (a b : ℕ) : mn2 a b = min a b := by
  unfold mn2
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
  · have hb : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hb, min_eq_right (by omega)]; rfl

private theorem mx2_eq (a b : ℕ) : mx2 a b = max a b := by
  unfold mx2
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, max_eq_right h]; rfl
  · have hb : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hb, max_eq_left (by omega)]; rfl

private theorem ble_false_of_not_le {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) h

private theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

def sumDenClass2S (r q0 s cnt : ℕ) : ℕ :=
  strictN q0 fun q0 => strictN cnt fun cnt =>
  let k0 := match r with | 0 => 2 | 1 => 4 | 2 => 8 | 3 => 14 | 4 => 22 | _ => 32
  let k1 := match r with | 0 => 11 | 1 => 19 | 2 => 29 | 3 => 41 | 4 => 55 | _ => 71
  let k2 := match r with | 0 => 21 | 1 => 27 | 2 => 33 | 3 => 39 | 4 => 45 | _ => 51
  strictN (Nat.div (Nat.mul cnt (Nat.sub cnt 1)) 2) fun p1 =>
  strictN (Nat.div (Nat.mul (Nat.mul cnt (Nat.sub cnt 1)) (Nat.sub (Nat.mul 2 cnt) 1)) 6) fun p2 =>
  strictN (Nat.mul q0 q0) fun q2 =>
  strictN (Nat.mul s s) fun s2 =>
  let b0 := Nat.add (Nat.add (Nat.add k0 (Nat.mul k1 q0)) (Nat.mul k2 q2)) (Nat.mul 12 (Nat.mul q2 q0))
  let b1 := Nat.mul (Nat.add (Nat.add k1 (Nat.mul (Nat.mul 2 k2) q0)) (Nat.mul 36 q2)) s
  let b2 := Nat.mul (Nat.add k2 (Nat.mul 36 q0)) s2
  let b3 := Nat.mul 12 (Nat.mul s2 s)
  Nat.add (Nat.add (Nat.add (Nat.mul b0 cnt) (Nat.mul b1 p1)) (Nat.mul b2 p2)) (Nat.mul b3 (Nat.mul p1 p1))

private theorem sumDenClass2S_eq (r q0 s cnt : ℕ) :
    sumDenClass2S r q0 s cnt = sumDenClass2 r q0 s cnt := by
  rcases r with _ | _ | _ | _ | _ | r <;> (
    unfold sumDenClass2S sumDenClass2 Left2276ExactAmb.denCoeffs
    simp only [strictN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    ring
  )

def sumDenClassTermS (a s n m : ℕ) : ℕ :=
  bif Nat.ble (Nat.add m 1) n then
    strictN (Nat.add a (Nat.mul s m)) fun v =>
    sumDenClass2S (Nat.mod v 6) (Nat.div v 6) s (Nat.add (Nat.div (Nat.sub (Nat.sub n 1) m) 6) 1)
  else 0

private theorem sumDenClassTermS_eq (a s n m : ℕ) :
    sumDenClassTermS a s n m = sumDenClassTerm a s n m := by
  unfold sumDenClassTermS sumDenClassTerm
  simp only [strictN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, nat_mod_eq, sumDenClass2S_eq]
  by_cases h : m < n
  · rw [Nat.ble_eq_true_of_le (by omega), ite_eq_left h]; rfl
  · rw [ble_false_of_not_le (by omega), ite_eq_right h]; rfl

def sumDenAPS (a s n : ℕ) : ℕ :=
  strictN a fun a => strictN n fun n =>
  Nat.div
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (sumDenClassTermS a s n 0) (sumDenClassTermS a s n 1))
      (sumDenClassTermS a s n 2)) (sumDenClassTermS a s n 3))
      (sumDenClassTermS a s n 4)) (sumDenClassTermS a s n 5)) 2

private theorem sumDenAPS_eq (a s n : ℕ) : sumDenAPS a s n = sumDenAP a s n := by
  unfold sumDenAPS sumDenAP Left2276ExactAmb.sumDenAP2
  simp only [strictN_eq, sumDenClassTermS_eq]
  rfl

def sumDgIncS (v0 c0 s n : ℕ) : ℕ :=
  bif Nat.beq n 0 then 0
  else bif Nat.ble c0 v0 then sumDenAPS (Nat.sub v0 c0) s n
  else bif Nat.beq s 0 then 0
  else
    strictN (Nat.div (Nat.sub (Nat.add (Nat.sub c0 v0) s) 1) s) fun k0 =>
    bif Nat.ble n k0 then 0
    else sumDenAPS (Nat.sub (Nat.add v0 (Nat.mul s k0)) c0) s (Nat.sub n k0)

private theorem sumDgIncS_eq (v0 c0 s n : ℕ) : sumDgIncS v0 c0 s n = sumDgInc v0 c0 s n := by
  unfold sumDgIncS sumDgInc
  simp only [strictN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, sumDenAPS_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [beq_false_of_ne hn, ite_eq_right hn]; simp only [Bool.cond_false]
    by_cases hle : c0 ≤ v0
    · rw [Nat.ble_eq_true_of_le hle, ite_eq_left hle]; rfl
    · rw [ble_false_of_not_le hle, ite_eq_right hle]; simp only [Bool.cond_false]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [beq_false_of_ne hs, ite_eq_right hs]; simp only [Bool.cond_false]
        set k0 := (c0 - v0 + s - 1) / s
        by_cases hnk : n ≤ k0
        · rw [Nat.ble_eq_true_of_le hnk, ite_eq_left hnk]; rfl
        · rw [ble_false_of_not_le hnk, ite_eq_right hnk]; rfl

def sumDgDecS (v0 c0 s n : ℕ) : ℕ :=
  bif Nat.beq n 0 || Nat.ble (Nat.add v0 1) c0 then 0
  else bif Nat.beq s 0 then Nat.mul n (denN (Nat.sub v0 c0))
  else
    strictN (mn2 n (Nat.add (Nat.div (Nat.sub v0 c0) s) 1)) fun cnt =>
    sumDenAPS (Nat.sub (Nat.sub v0 c0) (Nat.mul s (Nat.sub cnt 1))) s cnt

private theorem sumDgDecS_eq (v0 c0 s n : ℕ) : sumDgDecS v0 c0 s n = sumDgDec v0 c0 s n := by
  unfold sumDgDecS sumDgDec
  simp only [strictN_eq, mn2_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, sumDenAPS_eq]
  by_cases h0 : n = 0 ∨ v0 < c0
  · rw [ite_eq_left h0]
    rcases h0 with rfl | hlt
    · simp
    · rw [Nat.ble_eq_true_of_le (by omega : v0 + 1 ≤ c0), Bool.or_true]; rfl
  · push Not at h0
    rw [ite_eq_right (by omega), beq_false_of_ne h0.1, ble_false_of_not_le (by omega : ¬ v0 + 1 ≤ c0)]
    simp only [Bool.false_or, Bool.cond_false]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [beq_false_of_ne hs, ite_eq_right hs]; rfl

def sumCumAPPosS (a s n u : ℕ) : ℕ :=
  strictN a fun a => strictN n fun n =>
  bif Nat.beq n 0 then 0
  else
    strictN (bif Nat.ble (Nat.add u 1) (Nat.mul 3 a) then 0
             else mn2 n (Nat.add (Nat.div (Nat.sub u (Nat.mul 3 a)) (Nat.mul 3 s)) 1)) fun kLo =>
    let p1 := bif Nat.beq kLo 0 then 0 else
      Nat.add (Nat.add (Nat.add
        (sumDenAPS (Nat.mul 3 a) (Nat.mul 3 s) kLo)
        (sumDgIncS a 3 s kLo)) (sumDgIncS a 4 s kLo)) (sumDgIncS a 5 s kLo)
    strictN (Nat.sub n kLo) fun n2 =>
    strictN (Nat.add a (Nat.mul s kLo)) fun a2 =>
    let p2 := bif Nat.beq n2 0 then 0 else
      Nat.add (Nat.add (Nat.add
        (Nat.mul n2 (denN u))
        (sumDgDecS u (Nat.add (Nat.mul 2 a2) 3) (Nat.mul 2 s) n2))
        (sumDgDecS u (Nat.add (Nat.mul 2 a2) 4) (Nat.mul 2 s) n2))
        (sumDgDecS u (Nat.add (Nat.mul 2 a2) 5) (Nat.mul 2 s) n2)
    Nat.add p1 p2

def sumCumAPNegS (a s n u : ℕ) : ℕ :=
  strictN a fun a => strictN n fun n =>
  bif Nat.beq n 0 then 0
  else
    strictN (bif Nat.ble (Nat.add u 1) (Nat.mul 3 a) then 0
             else mn2 n (Nat.add (Nat.div (Nat.sub u (Nat.mul 3 a)) (Nat.mul 3 s)) 1)) fun kLo =>
    let q1 := bif Nat.beq kLo 0 then 0 else
      Nat.add (Nat.add
        (sumDgIncS (Nat.mul 2 a) 1 (Nat.mul 2 s) kLo)
        (sumDgIncS (Nat.mul 2 a) 2 (Nat.mul 2 s) kLo))
        (sumDgIncS (Nat.mul 2 a) 3 (Nat.mul 2 s) kLo)
    strictN (Nat.sub n kLo) fun n2 =>
    strictN (Nat.add a (Nat.mul s kLo)) fun a2 =>
    let q2 := bif Nat.beq n2 0 then 0 else
      Nat.add (Nat.add (Nat.add
        (sumDgDecS u (Nat.add a2 1) s n2)
        (sumDgDecS u (Nat.add a2 2) s n2))
        (sumDgDecS u (Nat.add a2 3) s n2))
        (sumDgDecS u (Nat.add (Nat.mul 3 a2) 6) (Nat.mul 3 s) n2)
    Nat.add q1 q2

private theorem sumCumAPS_eq (a s n u : ℕ) :
    (sumCumAPPosS a s n u : ℤ) - (sumCumAPNegS a s n u : ℤ) = sumCumAP a s n u := by
  unfold sumCumAPPosS sumCumAPNegS sumCumAP
  simp only [strictN_eq, mn2_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq,
    sumDenAPS_eq, sumDgIncS_eq, sumDgDecS_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [beq_false_of_ne hn, ite_eq_right hn]; simp only [Bool.cond_false]
    have hk : (bif Nat.ble (u + 1) (3 * a) then 0 else min n ((u - 3 * a) / (3 * s) + 1)) =
        (if u < 3 * a then 0 else min n ((u - 3 * a) / (3 * s) + 1)) := by
      by_cases hlt : u < 3 * a
      · rw [Nat.ble_eq_true_of_le (by omega), ite_eq_left hlt]; rfl
      · rw [ble_false_of_not_le (by omega), ite_eq_right hlt]; rfl
    rw [hk]
    set kLo := if u < 3 * a then 0 else min n ((u - 3 * a) / (3 * s) + 1)
    have hp1 : ((bif Nat.beq kLo 0 then 0 else
        sumDenAP (3 * a) (3 * s) kLo + sumDgInc a 3 s kLo + sumDgInc a 4 s kLo + sumDgInc a 5 s kLo : ℕ) : ℤ) -
        ((bif Nat.beq kLo 0 then 0 else
        sumDgInc (2 * a) 1 (2 * s) kLo + sumDgInc (2 * a) 2 (2 * s) kLo + sumDgInc (2 * a) 3 (2 * s) kLo : ℕ) : ℤ) =
        if kLo = 0 then 0 else
          ((sumDenAP (3 * a) (3 * s) kLo + sumDgInc a 3 s kLo +
            sumDgInc a 4 s kLo + sumDgInc a 5 s kLo : ℕ) : ℤ) -
          ((sumDgInc (2 * a) 1 (2 * s) kLo + sumDgInc (2 * a) 2 (2 * s) kLo +
            sumDgInc (2 * a) 3 (2 * s) kLo : ℕ) : ℤ) := by
      by_cases h : kLo = 0
      · rw [h]; simp
      · rw [beq_false_of_ne h, ite_eq_right h]; rfl
    have hp2 : ((bif Nat.beq (n - kLo) 0 then 0 else
        (n - kLo) * denN u + sumDgDec u (2 * (a + s * kLo) + 3) (2 * s) (n - kLo) +
          sumDgDec u (2 * (a + s * kLo) + 4) (2 * s) (n - kLo) +
          sumDgDec u (2 * (a + s * kLo) + 5) (2 * s) (n - kLo) : ℕ) : ℤ) -
        ((bif Nat.beq (n - kLo) 0 then 0 else
        sumDgDec u (a + s * kLo + 1) s (n - kLo) + sumDgDec u (a + s * kLo + 2) s (n - kLo) +
          sumDgDec u (a + s * kLo + 3) s (n - kLo) +
          sumDgDec u (3 * (a + s * kLo) + 6) (3 * s) (n - kLo) : ℕ) : ℤ) =
        if n - kLo = 0 then 0 else
          (((n - kLo) * denN u + sumDgDec u (2 * (a + s * kLo) + 3) (2 * s) (n - kLo) +
            sumDgDec u (2 * (a + s * kLo) + 4) (2 * s) (n - kLo) +
            sumDgDec u (2 * (a + s * kLo) + 5) (2 * s) (n - kLo) : ℕ) : ℤ) -
          ((sumDgDec u (a + s * kLo + 1) s (n - kLo) + sumDgDec u (a + s * kLo + 2) s (n - kLo) +
            sumDgDec u (a + s * kLo + 3) s (n - kLo) +
            sumDgDec u (3 * (a + s * kLo) + 6) (3 * s) (n - kLo) : ℕ) : ℤ) := by
      by_cases h : n - kLo = 0
      · rw [h]; simp
      · rw [beq_false_of_ne h, ite_eq_right h]; rfl
    rw [Nat.cast_add, Nat.cast_add]
    linarith [hp1, hp2]

def sumCappedAPPosS (a s n u c : ℕ) : ℕ :=
  strictN a fun a => strictN n fun n =>
  bif Nat.beq n 0 then 0
  else
    let base := sumCumAPPosS a s n u
    bif Nat.ble (Nat.mul 3 (Nat.add c 1)) u then
      strictN (bif Nat.ble (Nat.add c 1) a then 0
               else Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.add c 1) a) s) 1) s) fun k0 =>
      bif Nat.ble n k0 then base
      else Nat.add base (sumCumAPNegS (Nat.sub (Nat.add a (Nat.mul s k0)) (Nat.add c 1)) s (Nat.sub n k0) (Nat.sub u (Nat.mul 3 (Nat.add c 1))))
    else base

def sumCappedAPNegS (a s n u c : ℕ) : ℕ :=
  strictN a fun a => strictN n fun n =>
  bif Nat.beq n 0 then 0
  else
    let base := sumCumAPNegS a s n u
    bif Nat.ble (Nat.mul 3 (Nat.add c 1)) u then
      strictN (bif Nat.ble (Nat.add c 1) a then 0
               else Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.add c 1) a) s) 1) s) fun k0 =>
      bif Nat.ble n k0 then base
      else Nat.add base (sumCumAPPosS (Nat.sub (Nat.add a (Nat.mul s k0)) (Nat.add c 1)) s (Nat.sub n k0) (Nat.sub u (Nat.mul 3 (Nat.add c 1))))
    else base

private theorem sumCappedAPS_eq (a s n u c : ℕ) :
    (sumCappedAPPosS a s n u c : ℤ) - (sumCappedAPNegS a s n u c : ℤ) = sumCappedAP a s n u c := by
  unfold sumCappedAPPosS sumCappedAPNegS sumCappedAP
  simp only [strictN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [beq_false_of_ne hn, ite_eq_right hn]; simp only [Bool.cond_false]
    by_cases h3 : 3 * (c + 1) ≤ u
    · rw [Nat.ble_eq_true_of_le h3, ite_eq_left h3]; simp only [Bool.cond_true]
      have hk0 : (bif Nat.ble (c + 1) a then 0 else (c + 1 - a + s - 1) / s) =
          (if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s) := by
        by_cases hca : c + 1 ≤ a
        · rw [Nat.ble_eq_true_of_le hca, ite_eq_left hca]; rfl
        · rw [ble_false_of_not_le hca, ite_eq_right hca]; rfl
      rw [hk0]
      set k0 := if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s
      by_cases hnk : n ≤ k0
      · rw [Nat.ble_eq_true_of_le hnk, ite_eq_left hnk]; simp only [Bool.cond_true]
        exact sumCumAPS_eq a s n u
      · rw [ble_false_of_not_le hnk, ite_eq_right hnk]; simp only [Bool.cond_false]
        have h1 := sumCumAPS_eq a s n u
        have h2 := sumCumAPS_eq (a + s * k0 - (c + 1)) s (n - k0) (u - 3 * (c + 1))
        push_cast; linarith
    · rw [ble_false_of_not_le h3, ite_eq_right h3]; simp only [Bool.cond_false]
      exact sumCumAPS_eq a s n u

def taperPosS (num step e2 rem jc tc : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    strictN acc fun acc =>
    let acc' := bif Nat.ble (Nat.add r 1) rem then
      strictN (Nat.add (Nat.div (Nat.sub (Nat.sub rem 1) r) 25) 1) fun cnt =>
      strictN (Nat.add (Nat.add e2 r) (Nat.mul 25 (Nat.sub cnt 1))) fun qLast =>
      Nat.add acc (sumCappedAPPosS (Nat.div (Nat.sub num (Nat.mul step qLast)) 25) step cnt jc tc)
    else acc
    taperPosS num step e2 rem jc tc r acc'

def taperNegS (num step e2 rem jc tc : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    strictN acc fun acc =>
    let acc' := bif Nat.ble (Nat.add r 1) rem then
      strictN (Nat.add (Nat.div (Nat.sub (Nat.sub rem 1) r) 25) 1) fun cnt =>
      strictN (Nat.add (Nat.add e2 r) (Nat.mul 25 (Nat.sub cnt 1))) fun qLast =>
      Nat.add acc (sumCappedAPNegS (Nat.div (Nat.sub num (Nat.mul step qLast)) 25) step cnt jc tc)
    else acc
    taperNegS num step e2 rem jc tc r acc'

private def taperTermZ (num step e2 rem jc tc r : ℕ) : ℤ :=
  if r < rem then
    let cnt := (rem - 1 - r) / 25 + 1
    let qLast := e2 + r + 25 * (cnt - 1)
    sumCappedAP ((num - step * qLast) / 25) step cnt jc tc
  else 0

private theorem taperS_eq_sum (num step e2 rem jc tc : ℕ) :
    ∀ k p0 q0,
      (taperPosS num step e2 rem jc tc k p0 : ℤ) - (taperNegS num step e2 rem jc tc k q0 : ℤ) =
        (p0 : ℤ) - (q0 : ℤ) + ∑ r ∈ Finset.range k, taperTermZ num step e2 rem jc tc r := by
  intro k
  induction k with
  | zero => intro p0 q0; simp [taperPosS, taperNegS]
  | succ r ih =>
    intro p0 q0
    unfold taperPosS taperNegS
    simp only [strictN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    rw [ih, Finset.sum_range_succ]
    unfold taperTermZ
    by_cases hlt : r < rem
    · rw [Nat.ble_eq_true_of_le (by omega : r + 1 ≤ rem), ite_eq_left hlt]
      simp only [Bool.cond_true]
      set cnt := (rem - 1 - r) / 25 + 1
      set qLast := e2 + r + 25 * (cnt - 1)
      have hc := sumCappedAPS_eq ((num - step * qLast) / 25) step cnt jc tc
      push_cast; linarith
    · rw [ble_false_of_not_le (by omega : ¬ r + 1 ≤ rem), ite_eq_right hlt]
      simp only [Bool.cond_false, add_zero]

private theorem taperTermZ_step_eq (num step e2 rem jc tc r : ℕ) (hs : 0 < step) (hr : r < 25)
    (hrem : rem % 25 = r) (hfit : step * (e2 + rem) ≤ num) :
    taperTermZ num step e2 (rem + 1) jc tc r =
      taperTermZ num step e2 rem jc tc r + cappedN ((num - step * (e2 + rem)) / 25) jc tc := by
  unfold taperTermZ
  rw [ite_eq_left (by omega)]
  dsimp only
  have hcnt : (rem + 1 - 1 - r) / 25 = rem / 25 := by omega
  have hqLast : e2 + r + 25 * (rem / 25) = e2 + rem := by omega
  rw [hcnt, Nat.add_sub_cancel, hqLast]
  by_cases hrm : r < rem
  · rw [ite_eq_left hrm]
    have hprev : (rem - 1 - r) / 25 + 1 = rem / 25 := by omega
    set k := rem / 25
    have hk_pos : 1 ≤ k := by omega
    rw [hprev, sumCappedAP_eq _ step (k + 1) jc tc hs, sumCappedAP_eq _ step k jc tc hs,
        Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hqprev : e2 + r + 25 * (k - 1) = e2 + rem - 25 := by omega
    rw [hqprev]
    have hstep_le : step * (e2 + rem - 25) + 25 * step = step * (e2 + rem) := by
      have h25 : 25 ≤ e2 + rem := by omega
      have hmul : step * 25 ≤ step * (e2 + rem) := Nat.mul_le_mul_left step h25
      rw [Nat.mul_sub_left_distrib]
      have : 25 * step = step * 25 := Nat.mul_comm 25 step
      omega
    have hnum_eq : num - step * (e2 + rem - 25) = (num - step * (e2 + rem)) + 25 * step := by omega
    rw [hnum_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 25)]
    ring
  · rw [ite_eq_right hrm, zero_add]
    have hk0 : rem / 25 = 0 := by omega
    rw [hk0, zero_add, sumCappedAP_eq _ step 1 jc tc hs]
    simp

private theorem taperTermZ_step_ne (num step e2 rem jc tc r : ℕ) (hr : r < 25)
    (hrem : rem % 25 ≠ r) :
    taperTermZ num step e2 (rem + 1) jc tc r = taperTermZ num step e2 rem jc tc r := by
  unfold taperTermZ
  by_cases hrm : r < rem
  · rw [ite_eq_left (by omega), ite_eq_left hrm]
    have hcnt : (rem + 1 - 1 - r) / 25 = (rem - 1 - r) / 25 := by omega
    rw [hcnt]
  · rw [ite_eq_right (by omega), ite_eq_right hrm]

private theorem sum_taperTermZ_eq (num step e2 rem jc tc : ℕ) (hs : 0 < step)
    (hfit : ∀ m < rem, step * (e2 + m) ≤ num) :
    ∑ r ∈ Finset.range 25, taperTermZ num step e2 rem jc tc r =
      ∑ m ∈ Finset.range rem, cappedN ((num - step * (e2 + m)) / 25) jc tc := by
  induction rem with
  | zero => simp [taperTermZ]
  | succ m ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← ih (fun j hj => hfit j (Nat.lt_succ_of_lt hj))]
    set r0 := m % 25
    have hr0 : r0 ∈ Finset.range 25 := Finset.mem_range.mpr (Nat.mod_lt m (by decide))
    rw [← Finset.add_sum_erase _ _ hr0, ← Finset.add_sum_erase _ _ hr0]
    have hrest :
        ∑ r ∈ (Finset.range 25).erase r0, taperTermZ num step e2 (m + 1) jc tc r =
        ∑ r ∈ (Finset.range 25).erase r0, taperTermZ num step e2 m jc tc r := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
      exact taperTermZ_step_ne num step e2 m jc tc r (Finset.mem_range.mp hmem) (Ne.symm hne)
    rw [hrest, taperTermZ_step_eq num step e2 m jc tc r0 hs (Nat.mod_lt m (by decide)) rfl
      (hfit m (Nat.lt_succ_self m))]
    ring

private def cappedPosS (d u c : ℕ) : ℕ :=
  bif Nat.ble (Nat.add c 1) d && Nat.ble (Nat.mul 3 (Nat.add c 1)) u then
    Nat.add (cumP d u) (cumQ (Nat.sub (Nat.sub d c) 1) (Nat.sub u (Nat.mul 3 (Nat.add c 1))))
  else cumP d u

private def cappedNegS (d u c : ℕ) : ℕ :=
  bif Nat.ble (Nat.add c 1) d && Nat.ble (Nat.mul 3 (Nat.add c 1)) u then
    Nat.add (cumQ d u) (cumP (Nat.sub (Nat.sub d c) 1) (Nat.sub u (Nat.mul 3 (Nat.add c 1))))
  else cumQ d u

private theorem cappedS_eq (d u c : ℕ) :
    (cappedPosS d u c : ℤ) - (cappedNegS d u c : ℤ) = cappedN d u c := by
  unfold cappedPosS cappedNegS cappedN
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  cases h : (Nat.ble (c + 1) d && Nat.ble (3 * (c + 1)) u)
  · simp only [Bool.cond_false, sub_zero]
  · simp only [Bool.cond_true]; push_cast; ring

def ambCount12S (b j t : ℕ) : ℕ :=
  strictN (mn2 b 12072) fun bc =>
  strictN (mn2 j 5179) fun jc =>
  strictN (mn2 t 1726) fun tc =>
  strictN (Nat.add bc 1) fun N =>
  strictN (mn2 N jc) fun e1 =>
  strictN (mx2 10541 (mn2 12072 (Nat.div (Nat.sub 401808 (Nat.mul 25 jc)) 27))) fun qHi =>
  strictN (mx2 e1 (mn2 N (Nat.add qHi 1))) fun e2 =>
  strictN (bif Nat.beq e1 0 then 0 else sumCappedAPPosS 0 1 e1 jc tc) fun p1 =>
  strictN (bif Nat.beq e1 0 then 0 else sumCappedAPNegS 0 1 e1 jc tc) fun q1 =>
  strictN (bif Nat.ble e2 e1 then p1 else Nat.add p1 (Nat.mul (Nat.sub e2 e1) (cappedPosS jc jc tc))) fun p2 =>
  strictN (bif Nat.ble e2 e1 then q1 else Nat.add q1 (Nat.mul (Nat.sub e2 e1) (cappedNegS jc jc tc))) fun q2 =>
  strictN (bif Nat.ble N e2 then p2 else taperPosS 401808 27 e2 (Nat.sub N e2) jc tc 25 p2) fun p3 =>
  strictN (bif Nat.ble N e2 then q2 else taperNegS 401808 27 e2 (Nat.sub N e2) jc tc 25 q2) fun q3 =>
  Nat.sub p3 q3

theorem ambCount12S_eq (b j t : ℕ) :
    ambCount12S b j t = Left2276Bank12072.ambCount12 b j t := by
  have hclamp : Left2276Bank12072.ambCount12 b j t =
      Left2276Bank12072.ambCount12 (min b 12072) (min j 5179) (min t 1726) := by
    unfold Left2276Bank12072.ambCount12
    congr 1; apply Finset.filter_congr; intro m hm
    have hexp := Left2276Bank12072.jetExponents12_finite.mem_toFinset.mp hm
    simp only [Left2276Bank12072.fitsBox12]
    constructor
    · rintro ⟨a, c, d⟩; exact ⟨le_min a hexp.1, le_min c hexp.2.1, le_min d hexp.2.2.1⟩
    · rintro ⟨a, c, d⟩
      exact ⟨a.trans (min_le_left _ _), c.trans (min_le_left _ _), d.trans (min_le_left _ _)⟩
  have hbase := Koala6974.Left2276Base.ambCount12_eq (min b 12072) (min j 5179) (min t 1726)
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
  rw [← hclamp] at hbase
  unfold ambCount12S
  simp only [strictN_eq, mn2_eq, mx2_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  set bc := min b 12072
  set jc := min j 5179
  set tc := min t 1726
  have hbc : bc ≤ 12072 := min_le_right _ _
  have hjc : jc ≤ 5179 := min_le_right _ _
  set N := bc + 1
  set e1 := min N jc
  set qHi := max 10541 (min 12072 ((401808 - 25 * jc) / 27))
  set e2 := max e1 (min N (qHi + 1))
  have he1_le : e1 ≤ e2 := le_max_left _ _
  have he2_le : e2 ≤ N := max_le (min_le_left _ _) (min_le_left _ _)
  set p1 := bif Nat.beq e1 0 then 0 else sumCappedAPPosS 0 1 e1 jc tc
  set q1 := bif Nat.beq e1 0 then 0 else sumCappedAPNegS 0 1 e1 jc tc
  set p2 := bif Nat.ble e2 e1 then p1 else p1 + (e2 - e1) * cappedPosS jc jc tc
  set q2 := bif Nat.ble e2 e1 then q1 else q1 + (e2 - e1) * cappedNegS jc jc tc
  set p3 := bif Nat.ble N e2 then p2 else taperPosS 401808 27 e2 (N - e2) jc tc 25 p2
  set q3 := bif Nat.ble N e2 then q2 else taperNegS 401808 27 e2 (N - e2) jc tc 25 q2
  have hdiff1 : (p1 : ℤ) - (q1 : ℤ) =
      ∑ q ∈ Finset.range e1, cappedN (Left2276Bank12072.gradeCap12 q) jc tc := by
    dsimp only [p1, q1]
    by_cases h1 : e1 = 0
    · rw [h1]; simp
    · rw [beq_false_of_ne h1]; simp only [Bool.cond_false]
      rw [sumCappedAPS_eq, sumCappedAP_eq 0 1 e1 jc tc (by decide)]
      apply Finset.sum_congr rfl; intro q hq
      have hqjc : q < jc := lt_of_lt_of_le (Finset.mem_range.mp hq) (min_le_right _ _)
      have hgc : Left2276Bank12072.gradeCap12 q = q := by
        unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
        rw [ite_eq_left (by omega)]; omega
      rw [hgc, zero_add, one_mul]
  have hdiff2 : (p2 : ℤ) - (q2 : ℤ) = (p1 : ℤ) - (q1 : ℤ) +
      ∑ x ∈ Finset.range (e2 - e1), cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc := by
    dsimp only [p2, q2]
    by_cases h2 : e2 ≤ e1
    · rw [Nat.ble_eq_true_of_le h2]; simp only [Bool.cond_true]
      have : e2 - e1 = 0 := by omega
      rw [this]; simp
    · rw [ble_false_of_not_le h2]; simp only [Bool.cond_false]
      have hconst : ∑ x ∈ Finset.range (e2 - e1),
          cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc =
          ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc := by
        have hpt : ∑ x ∈ Finset.range (e2 - e1),
            cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc =
            ∑ _x ∈ Finset.range (e2 - e1), cappedN jc jc tc := by
          apply Finset.sum_congr rfl; intro x hx
          have hxlt : x < e2 - e1 := Finset.mem_range.mp hx
          have hqlo : jc ≤ e1 + x := by
            have he1_lt_N : e1 < N := lt_of_lt_of_le (by omega) he2_le
            have : e1 = jc := by have := min_choice N jc; omega
            omega
          have hqhi : e1 + x ≤ qHi := by
            have : e2 = min N (qHi + 1) := by have := max_choice e1 (min N (qHi + 1)); omega
            have : e1 + x < qHi + 1 := lt_of_lt_of_le (by omega) (this ▸ min_le_right N (qHi + 1))
            omega
          have hgc_ge : jc ≤ Left2276Bank12072.gradeCap12 (e1 + x) := by
            unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
            split_ifs with h105
            · omega
            · have : e1 + x ≤ (401808 - 25 * jc) / 27 := by
                have hqmax : qHi = min 12072 ((401808 - 25 * jc) / 27) := by
                  have := max_choice 10541 (min 12072 ((401808 - 25 * jc) / 27)); omega
                exact (hqmax ▸ hqhi).trans (min_le_right _ _)
              have hle := (Nat.mul_le_mul_left 27 this).trans (Nat.mul_div_le (401808 - 25 * jc) 27)
              omega
          exact cappedN_of_ge _ _ _ hgc_ge
        rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst, ← cappedS_eq jc jc tc]
      push_cast; ring
  have hdiff3 : (p3 : ℤ) - (q3 : ℤ) = (p2 : ℤ) - (q2 : ℤ) +
      ∑ m ∈ Finset.range (N - e2), cappedN (Left2276Bank12072.gradeCap12 (e2 + m)) jc tc := by
    dsimp only [p3, q3]
    by_cases h3 : N ≤ e2
    · rw [Nat.ble_eq_true_of_le h3]; simp only [Bool.cond_true]
      have : N - e2 = 0 := by omega
      rw [this]; simp
    · rw [ble_false_of_not_le h3]; simp only [Bool.cond_false]
      rw [taperS_eq_sum, sum_taperTermZ_eq 401808 27 e2 (N - e2) jc tc (by decide) (fun m hm => by omega)]
      congr 1; apply Finset.sum_congr rfl; intro m hm
      have hmlt : m < N - e2 := Finset.mem_range.mp hm
      have he2_eq : e2 = qHi + 1 := by
        have h2 : min N (qHi + 1) = qHi + 1 := by
          have h1 : min N (qHi + 1) ≤ e2 := le_max_right _ _
          have := min_choice N (qHi + 1); omega
        have h3' : e1 ≤ qHi + 1 := by
          have : e1 ≤ 5179 := (min_le_right _ _).trans hjc
          have : 10541 ≤ qHi := le_max_left _ _
          omega
        omega
      have hqge : 10542 ≤ e2 + m := by have : 10541 ≤ qHi := le_max_left _ _; omega
      have hgc : Left2276Bank12072.gradeCap12 (e2 + m) = (401808 - 27 * (e2 + m)) / 25 := by
        unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
        rw [ite_eq_right (by omega)]; omega
      rw [hgc]
  have hsplit : ∑ q ∈ Finset.range N, cappedN (Left2276Bank12072.gradeCap12 q) jc tc =
      (∑ q ∈ Finset.range e1, cappedN (Left2276Bank12072.gradeCap12 q) jc tc) +
      (∑ x ∈ Finset.range (e2 - e1), cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc) +
      (∑ m ∈ Finset.range (N - e2), cappedN (Left2276Bank12072.gradeCap12 (e2 + m)) jc tc) := by
    conv_lhs => rw [← Nat.add_sub_of_le he2_le]
    rw [Finset.sum_range_add]
    congr 1
    conv_lhs => rw [← Nat.add_sub_of_le he1_le]
    rw [Finset.sum_range_add]
  have htot : (p3 : ℤ) - (q3 : ℤ) = (Left2276Bank12072.ambCount12 b j t : ℤ) := by
    rw [hbase]
    simp_rw [capped_eq]
    change _ = ∑ q ∈ Finset.range N, cappedN (Left2276Bank12072.gradeCap12 q) jc tc
    rw [hsplit]; linarith [hdiff1, hdiff2, hdiff3]
  omega

def ambCount4S (b j t : ℕ) : ℕ :=
  strictN (mn2 b 4024) fun bc =>
  strictN (mn2 j 1679) fun jc =>
  strictN (mn2 t 500) fun tc =>
  strictN (Nat.add bc 1) fun N =>
  strictN (mn2 N jc) fun e1 =>
  strictN (mx2 3513 (mn2 4024 (Nat.div (Nat.sub 131312 (Nat.mul 25 jc)) 26))) fun qHi =>
  strictN (mx2 e1 (mn2 N (Nat.add qHi 1))) fun e2 =>
  strictN (bif Nat.beq e1 0 then 0 else sumCappedAPPosS 0 1 e1 jc tc) fun p1 =>
  strictN (bif Nat.beq e1 0 then 0 else sumCappedAPNegS 0 1 e1 jc tc) fun q1 =>
  strictN (bif Nat.ble e2 e1 then p1 else Nat.add p1 (Nat.mul (Nat.sub e2 e1) (cappedPosS jc jc tc))) fun p2 =>
  strictN (bif Nat.ble e2 e1 then q1 else Nat.add q1 (Nat.mul (Nat.sub e2 e1) (cappedNegS jc jc tc))) fun q2 =>
  strictN (bif Nat.ble N e2 then p2 else taperPosS 131312 26 e2 (Nat.sub N e2) jc tc 25 p2) fun p3 =>
  strictN (bif Nat.ble N e2 then q2 else taperNegS 131312 26 e2 (Nat.sub N e2) jc tc 25 q2) fun q3 =>
  Nat.sub p3 q3

theorem ambCount4S_eq (b j t : ℕ) :
    ambCount4S b j t = Low6969GateBox.ambCount b j t := by
  have hbase : (Low6969GateBox.ambCount b j t : ℤ) =
      ∑ q ∈ Finset.range (min b 4024 + 1),
        cappedN (ExpandedColumns6970.gradeCap q) (min j 1679) (min t 500) := by
    have h4eq : Low6969GateBox.ambCount b j t = ExpandedGateBox6970.ambCount b j t := rfl
    rw [h4eq, ← ExpandedExactAmbient6970.count_eq b j t]
    unfold ExpandedExactAmbient6970.count ExpandedExactAmbient6970.bound ExpandedExactAmbient6970.index
    rw [Low6969GateCell.sumUpTo_eq]
    have hN : min 4025 (b + 1) = min b 4024 + 1 := by omega
    rw [hN, min_comm 1679 j, min_comm 500 t]
  unfold ambCount4S
  simp only [strictN_eq, mn2_eq, mx2_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  set bc := min b 4024
  set jc := min j 1679
  set tc := min t 500
  have hbc : bc ≤ 4024 := min_le_right _ _
  have hjc : jc ≤ 1679 := min_le_right _ _
  set N := bc + 1
  set e1 := min N jc
  set qHi := max 3513 (min 4024 ((131312 - 25 * jc) / 26))
  set e2 := max e1 (min N (qHi + 1))
  have he1_le : e1 ≤ e2 := le_max_left _ _
  have he2_le : e2 ≤ N := max_le (min_le_left _ _) (min_le_left _ _)
  set p1 := bif Nat.beq e1 0 then 0 else sumCappedAPPosS 0 1 e1 jc tc
  set q1 := bif Nat.beq e1 0 then 0 else sumCappedAPNegS 0 1 e1 jc tc
  set p2 := bif Nat.ble e2 e1 then p1 else p1 + (e2 - e1) * cappedPosS jc jc tc
  set q2 := bif Nat.ble e2 e1 then q1 else q1 + (e2 - e1) * cappedNegS jc jc tc
  set p3 := bif Nat.ble N e2 then p2 else taperPosS 131312 26 e2 (N - e2) jc tc 25 p2
  set q3 := bif Nat.ble N e2 then q2 else taperNegS 131312 26 e2 (N - e2) jc tc 25 q2
  have hdiff1 : (p1 : ℤ) - (q1 : ℤ) =
      ∑ q ∈ Finset.range e1, cappedN (ExpandedColumns6970.gradeCap q) jc tc := by
    dsimp only [p1, q1]
    by_cases h1 : e1 = 0
    · rw [h1]; simp
    · rw [beq_false_of_ne h1]; simp only [Bool.cond_false]
      rw [sumCappedAPS_eq, sumCappedAP_eq 0 1 e1 jc tc (by decide)]
      apply Finset.sum_congr rfl; intro q hq
      have hqjc : q < jc := lt_of_lt_of_le (Finset.mem_range.mp hq) (min_le_right _ _)
      have hgc : ExpandedColumns6970.gradeCap q = q := by
        unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
        rw [ite_eq_left (by omega)]; omega
      rw [hgc, zero_add, one_mul]
  have hdiff2 : (p2 : ℤ) - (q2 : ℤ) = (p1 : ℤ) - (q1 : ℤ) +
      ∑ x ∈ Finset.range (e2 - e1), cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc := by
    dsimp only [p2, q2]
    by_cases h2 : e2 ≤ e1
    · rw [Nat.ble_eq_true_of_le h2]; simp only [Bool.cond_true]
      have : e2 - e1 = 0 := by omega
      rw [this]; simp
    · rw [ble_false_of_not_le h2]; simp only [Bool.cond_false]
      have hconst : ∑ x ∈ Finset.range (e2 - e1),
          cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc =
          ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc := by
        have hpt : ∑ x ∈ Finset.range (e2 - e1),
            cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc =
            ∑ _x ∈ Finset.range (e2 - e1), cappedN jc jc tc := by
          apply Finset.sum_congr rfl; intro x hx
          have hxlt : x < e2 - e1 := Finset.mem_range.mp hx
          have hqlo : jc ≤ e1 + x := by
            have he1_lt_N : e1 < N := lt_of_lt_of_le (by omega) he2_le
            have : e1 = jc := by have := min_choice N jc; omega
            omega
          have hqhi : e1 + x ≤ qHi := by
            have : e2 = min N (qHi + 1) := by have := max_choice e1 (min N (qHi + 1)); omega
            have : e1 + x < qHi + 1 := lt_of_lt_of_le (by omega) (this ▸ min_le_right N (qHi + 1))
            omega
          have hgc_ge : jc ≤ ExpandedColumns6970.gradeCap (e1 + x) := by
            unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
            split_ifs with h3514
            · omega
            · have : e1 + x ≤ (131312 - 25 * jc) / 26 := by
                have hqmax : qHi = min 4024 ((131312 - 25 * jc) / 26) := by
                  have := max_choice 3513 (min 4024 ((131312 - 25 * jc) / 26)); omega
                exact (hqmax ▸ hqhi).trans (min_le_right _ _)
              have hle := (Nat.mul_le_mul_left 26 this).trans (Nat.mul_div_le (131312 - 25 * jc) 26)
              omega
          exact cappedN_of_ge _ _ _ hgc_ge
        rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst, ← cappedS_eq jc jc tc]
      push_cast; ring
  have hdiff3 : (p3 : ℤ) - (q3 : ℤ) = (p2 : ℤ) - (q2 : ℤ) +
      ∑ m ∈ Finset.range (N - e2), cappedN (ExpandedColumns6970.gradeCap (e2 + m)) jc tc := by
    dsimp only [p3, q3]
    by_cases h3 : N ≤ e2
    · rw [Nat.ble_eq_true_of_le h3]; simp only [Bool.cond_true]
      have : N - e2 = 0 := by omega
      rw [this]; simp
    · rw [ble_false_of_not_le h3]; simp only [Bool.cond_false]
      rw [taperS_eq_sum, sum_taperTermZ_eq 131312 26 e2 (N - e2) jc tc (by decide) (fun m hm => by omega)]
      congr 1; apply Finset.sum_congr rfl; intro m hm
      have hmlt : m < N - e2 := Finset.mem_range.mp hm
      have he2_eq : e2 = qHi + 1 := by
        have h2 : min N (qHi + 1) = qHi + 1 := by
          have h1 : min N (qHi + 1) ≤ e2 := le_max_right _ _
          have := min_choice N (qHi + 1); omega
        have h3' : e1 ≤ qHi + 1 := by
          have : e1 ≤ 1679 := (min_le_right _ _).trans hjc
          have : 3513 ≤ qHi := le_max_left _ _
          omega
        omega
      have hqge : 3514 ≤ e2 + m := by have : 3513 ≤ qHi := le_max_left _ _; omega
      have hgc : ExpandedColumns6970.gradeCap (e2 + m) = (131312 - 26 * (e2 + m)) / 25 := by
        unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
        rw [ite_eq_right (by omega)]; omega
      rw [hgc]
  have hsplit : ∑ q ∈ Finset.range N, cappedN (ExpandedColumns6970.gradeCap q) jc tc =
      (∑ q ∈ Finset.range e1, cappedN (ExpandedColumns6970.gradeCap q) jc tc) +
      (∑ x ∈ Finset.range (e2 - e1), cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc) +
      (∑ m ∈ Finset.range (N - e2), cappedN (ExpandedColumns6970.gradeCap (e2 + m)) jc tc) := by
    conv_lhs => rw [← Nat.add_sub_of_le he2_le]
    rw [Finset.sum_range_add]
    congr 1
    conv_lhs => rw [← Nat.add_sub_of_le he1_le]
    rw [Finset.sum_range_add]
  have htot : (p3 : ℤ) - (q3 : ℤ) = (Low6969GateBox.ambCount b j t : ℤ) := by
    rw [hbase]
    rw [hsplit]; linarith [hdiff1, hdiff2, hdiff3]
  omega

end Koala6974.Left2276FastAmb
