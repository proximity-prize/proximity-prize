import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.FQ
/- Jet price rows can have much larger coefficients than the initial family.
   The same no-carry test checks every chunk at this larger base. -/
def radix73 (_n : Nat) : Int := 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336

noncomputable def okay73 (n : Nat) (c : C) : Bool :=
  @C.casesOn (fun _ => Bool) c (fun rs ws =>
    fin (radix73 n) (run (geoList (radix73 n) n (radix73 n)) rs ws))

noncomputable def allOkay73 (n : Nat) (cs : List C) : Bool :=
  @List.rec C (fun _ => Bool) true (fun c _ ih => okay73 n c && ih) cs

theorem okayDefault73 (n : Nat) : okay73 n dflt = true := by
  show fin (radix73 n) (run (geoList (radix73 n) n (radix73 n)) [.le (.k 1) (.k 0)] [1]) = true
  generalize geoList (radix73 n) n (radix73 n) = l
  rfl

theorem okayAt73 (n : Nat) : ∀ (cs : List C) (i : Nat), allOkay73 n cs = true → okay73 n (getC cs i) = true
  | [], _, _ => okayDefault73 n
  | c :: cs, i, h => by
    have h' : (okay73 n c && allOkay73 n cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact okayAt73 n cs j h'.2

theorem refuteStep73 (env : List Int) (n : Nat) (B : Int) (rs : List R) (ws : List Int)
    (hs : All env rs) (hlen : env.length = n)
    (hc : fin B (run (geoList B n B) rs ws) = true) : False := by
  apply proveG_false env n B rs ws hs hlen
  rw [checkB_eq, geoList_valid]
  exact hc

theorem refute73 (env : List Int) (n : Nat) (cs : List C) (h : allOkay73 n cs = true) (i : Nat)
    (hs : All env (getC cs i).rs) (hlen : env.length = n) : False := by
  have hc := okayAt73 n cs i h
  revert hs hc
  cases getC cs i with
  | mk rs ws =>
    intro hs hc
    exact refuteStep73 env n (radix73 n) rs ws hs hlen hc


theorem apply73 (env : List Int) (n : Nat) (cs : List C) (h : allOkay73 n cs = true) (i : Nat)
    (hlen : env.length = n) : ApplyRows env (getC cs i).rs :=
  curryRows env _ (fun hs => refute73 env n cs h i hs hlen)

theorem f1 {x0 : Int} {cs : List C} (h : allOkay73 1 cs = true) (i : Nat) :
    ApplyRows [x0] (getC cs i).rs :=
  apply73 [x0] 1 cs h i rfl

theorem f2 {x0 x1 : Int} {cs : List C} (h : allOkay73 2 cs = true) (i : Nat) :
    ApplyRows [x0, x1] (getC cs i).rs :=
  apply73 [x0, x1] 2 cs h i rfl

theorem f3 {x0 x1 x2 : Int} {cs : List C} (h : allOkay73 3 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2] (getC cs i).rs :=
  apply73 [x0, x1, x2] 3 cs h i rfl

theorem f4 {x0 x1 x2 x3 : Int} {cs : List C} (h : allOkay73 4 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3] 4 cs h i rfl

theorem f5 {x0 x1 x2 x3 x4 : Int} {cs : List C} (h : allOkay73 5 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4] 5 cs h i rfl

theorem f6 {x0 x1 x2 x3 x4 x5 : Int} {cs : List C} (h : allOkay73 6 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5] 6 cs h i rfl

theorem f7 {x0 x1 x2 x3 x4 x5 x6 : Int} {cs : List C} (h : allOkay73 7 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6] 7 cs h i rfl

theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7 : Int} {cs : List C} (h : allOkay73 8 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7] 8 cs h i rfl

theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int} {cs : List C} (h : allOkay73 9 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8] 9 cs h i rfl

theorem f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Int} {cs : List C} (h : allOkay73 10 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] 10 cs h i rfl

theorem f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Int} {cs : List C} (h : allOkay73 11 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] 11 cs h i rfl

theorem f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int} {cs : List C} (h : allOkay73 12 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] 12 cs h i rfl

theorem f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Int} {cs : List C} (h : allOkay73 13 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] 13 cs h i rfl

theorem f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Int} {cs : List C} (h : allOkay73 14 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] 14 cs h i rfl

theorem f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Int} {cs : List C} (h : allOkay73 15 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] 15 cs h i rfl

theorem f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Int} {cs : List C} (h : allOkay73 16 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 16 cs h i rfl

theorem f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Int} {cs : List C} (h : allOkay73 17 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] 17 cs h i rfl

theorem f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Int} {cs : List C} (h : allOkay73 18 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] 18 cs h i rfl

theorem f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Int} {cs : List C} (h : allOkay73 19 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] 19 cs h i rfl

theorem f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Int} {cs : List C} (h : allOkay73 20 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] 20 cs h i rfl

theorem f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : Int} {cs : List C} (h : allOkay73 21 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] 21 cs h i rfl

theorem f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : Int} {cs : List C} (h : allOkay73 22 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] 22 cs h i rfl

theorem f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : Int} {cs : List C} (h : allOkay73 23 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] 23 cs h i rfl

theorem f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Int} {cs : List C} (h : allOkay73 24 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] 24 cs h i rfl

theorem f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : Int} {cs : List C} (h : allOkay73 25 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] 25 cs h i rfl

theorem f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Int} {cs : List C} (h : allOkay73 26 cs = true) (i : Nat) :
    ApplyRows [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] (getC cs i).rs :=
  apply73 [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] 26 cs h i rfl

end ProximityPrize.SubmissionBinaryLower.WidePrice73
