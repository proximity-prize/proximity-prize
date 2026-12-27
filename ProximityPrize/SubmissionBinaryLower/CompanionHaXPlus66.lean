import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Data.Rat.Lemmas
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.RationalRows
open FQ
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/- A single positive denominator works for every atom. The extra coordinate
   records this denominator. Every affine comparison is homogeneous after
   constants are expressed using that coordinate. -/
noncomputable def coord (xs : List ℚ) : Nat → ℚ :=
  @List.rec ℚ (fun _ => Nat → ℚ) (fun _ => 0)
    (fun x _ ih i => @Nat.casesOn (fun _ => ℚ) i x (fun j => ih j)) xs

private theorem scale_get (d : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    get (xs.map (d * ·)) i = d * get xs i
  | [], _ => (mul_zero d).symm
  | _ :: _, 0 => rfl
  | _ :: xs, i+1 => scale_get d xs i

private theorem common : ∀ xs : List ℚ, ∃ (d : ℤ) (ys : List ℤ),
    0 < d ∧ ys.length = xs.length ∧ ∀ i, (get ys i : ℚ) = d * coord xs i
  | [] => ⟨1, [], by decide, rfl, fun i => by
      change ((0 : ℤ) : ℚ) = _ * 0
      simp⟩
  | x :: xs => by
    obtain ⟨d,ys,hd,hl,h⟩ := common xs
    have hn : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
    refine ⟨d*x.den, d*x.num :: ys.map ((x.den : ℤ) * ·), mul_pos hd hn, by simp [hl], ?_⟩
    intro i
    cases i with
    | zero =>
      change ((d*x.num : ℤ) : ℚ) = _ * x
      have hx : (x.num : ℚ) = (x.den : ℚ)*x := by
        rw [mul_comm, ← div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)]
        exact x.num_div_den
      push_cast
      rw [hx, mul_assoc]
    | succ i =>
      change (get (ys.map ((x.den : ℤ) * ·)) i : ℚ) = _ * coord xs i
      rw [scale_get, Int.cast_mul, h, Int.cast_mul]
      ring

noncomputable def qval (xs : List ℚ) (e : E) : ℚ :=
  @E.rec (fun _ => ℚ) (coord xs) (fun c => c) (fun _ _ a b => a+b)
    (fun _ _ a b => a-b) (fun c _ a => c*a) (fun _ c a => a*c) (fun _ a => -a) e

noncomputable def hom (e : E) : E :=
  @E.rec (fun _ => E) (fun i => .v (i+1)) (fun c => .mul c (.v 0))
    (fun _ _ a b => .add a b) (fun _ _ a b => .sub a b)
    (fun c _ a => .mul c a) (fun _ c a => .mulr a c) (fun _ a => .neg a) e

private theorem transport {xs : List ℚ} {ys : List ℤ} {d : ℤ}
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) (e : E) :
    (den (d :: ys) (hom e) : ℚ) = d * qval xs e := by
  induction e with
  | v i => exact h i
  | k c =>
    change ((c*d : ℤ) : ℚ) = d * (c : ℚ)
    rw [Int.cast_mul, mul_comm]
  | add a b ia ib =>
    change ((den _ (hom a) + den _ (hom b) : ℤ) : ℚ) = _ * (qval xs a + qval xs b)
    rw [Int.cast_add, ia, ib, mul_add]
  | sub a b ia ib =>
    change ((den _ (hom a) - den _ (hom b) : ℤ) : ℚ) = _ * (qval xs a - qval xs b)
    rw [Int.cast_sub, ia, ib, mul_sub]
  | mul c a ia =>
    change ((c * den _ (hom a) : ℤ) : ℚ) = _ * ((c : ℚ) * qval xs a)
    rw [Int.cast_mul, ia, mul_left_comm]
  | mulr a c ia =>
    change ((den _ (hom a) * c : ℤ) : ℚ) = _ * (qval xs a * (c : ℚ))
    rw [Int.cast_mul, ia, mul_assoc]
  | neg a ia =>
    change ((-den _ (hom a) : ℤ) : ℚ) = _ * (-qval xs a)
    rw [Int.cast_neg, ia, mul_neg]

noncomputable def holds (xs : List ℚ) (r : R) : Prop :=
  @R.casesOn (fun _ => Prop) r (fun a b => qval xs a ≤ qval xs b)
    (fun a b => qval xs a < qval xs b) (fun a b => qval xs a ≥ qval xs b)
    (fun a b => qval xs a > qval xs b) (fun a b => qval xs a = qval xs b)
noncomputable def liftRow (r : R) : R :=
  @R.casesOn (fun _ => R) r (fun a b => .le (hom a) (hom b))
    (fun a b => .lt (hom a) (hom b)) (fun a b => .ge (hom a) (hom b))
    (fun a b => .gt (hom a) (hom b)) (fun a b => .eq (hom a) (hom b))
noncomputable def liftRows (rs : List R) : List R :=
  @List.rec R (fun _ => List R) [] (fun r _ ih => liftRow r :: ih) rs
@[reducible] noncomputable def AllQ (xs : List ℚ) (rs : List R) : Prop :=
  @List.rec R (fun _ => Prop) True (fun r _ ih => holds xs r ∧ ih) rs

private theorem transportRow {xs : List ℚ} {ys : List ℤ} {d : ℤ} (hd : 0 < d)
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) (r : R) :
    holds xs r → rden (d :: ys) (liftRow r) := by
  have hp : (0:ℚ) < d := by exact_mod_cast hd
  have le (a b : E) (u : qval xs a ≤ qval xs b) :
      den (d :: ys) (hom a) ≤ den (d :: ys) (hom b) := by
    have hz := mul_le_mul_of_nonneg_left u hp.le
    rw [← transport h a, ← transport h b] at hz
    exact_mod_cast hz
  have lt (a b : E) (u : qval xs a < qval xs b) :
      den (d :: ys) (hom a) < den (d :: ys) (hom b) := by
    have hz := mul_lt_mul_of_pos_left u hp
    rw [← transport h a, ← transport h b] at hz
    exact_mod_cast hz
  cases r with
  | le a b => exact le a b
  | lt a b => exact lt a b
  | ge a b => exact le b a
  | gt a b => exact lt b a
  | eq a b =>
    intro u
    have eq : qval xs a = qval xs b := u
    exact le_antisymm (le a b eq.le) (le b a eq.ge)

private theorem transportRows {xs : List ℚ} {ys : List ℤ} {d : ℤ} (hd : 0 < d)
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) :
    ∀ rs : List R, AllQ xs rs → All (d :: ys) (liftRows rs)
  | [], _ => trivial
  | r::rs, u => by
    have hu : holds xs r ∧ AllQ xs rs := u
    exact And.intro (transportRow hd h r hu.1) (transportRows hd h rs hu.2)

noncomputable def verified (n : ℕ) (base : ℤ) (rows : List R) (w : List ℤ) : Bool :=
  fin base (run (geoList base (n+1) base) (.le (.k 1) (.v 0) :: liftRows rows) w)

theorem reject (xs : List ℚ) (n : ℕ) (base : ℤ) (rows : List R) (w : List ℤ)
    (hlen : xs.length = n) (ok : verified n base rows w = true) (h : AllQ xs rows) : False := by
  obtain ⟨d,ys,hd,hl,he⟩ := common xs
  have ok' : checkB (geoList base (n+1) base) base (.le (.k 1) (.v 0) :: liftRows rows) w = true := by
    rw [checkB_eq, geoList_valid]; exact ok
  apply proveG_false (d::ys) (n+1) base (.le (.k 1) (.v 0) :: liftRows rows) w _ _ ok'
  · exact And.intro (show (1:ℤ) ≤ d from hd) (transportRows hd he rows h)
  · simp [hl, hlen]
end ProximityPrize.SubmissionBinaryLower.RationalRows
