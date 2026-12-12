import ProximityPrize.SubmissionBinaryLower.R3LocatorBase6416
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option Elab.async false
def joinNine : List BF64 → List BF64 → List BF64
  | [], ys => ys
  | xs, [] => xs
  | a::xs,b::ys => (a+b)::joinNine xs ys
def twistNine (ls : List BF64) : ℕ → List BF64
  | 0 => ls
  | k+1 => 0::(twistNine ls k).map (fun a => a*a)
theorem lin_joinNine {F : Type*} [CommSemiring F] (f : BF64 →+* F) (xs ys : List BF64) (z : F) :
    lin f (joinNine xs ys) z=lin f xs z + lin f ys z := by
  induction xs generalizing ys z with
  | nil => simp [joinNine,lin]
  | cons a xs ih => cases ys with
    | nil => simp [joinNine,lin]
    | cons b ys => simp only [joinNine,lin,map_add,ih];ring
theorem lin_scaleNine {F : Type*} [CommSemiring F] (f : BF64 →+* F) (b : BF64) (xs : List BF64) (z : F) :
    lin f (xs.map (fun c => b*c)) z=f b*lin f xs z := by
  induction xs generalizing z with
  | nil => simp [lin]
  | cons a xs ih => simp only [List.map_cons,lin,map_mul,ih];ring
theorem lin_sqrNine {F : Type*} [CommSemiring F] [CharP F 2] (f : BF64 →+* F) (xs : List BF64) (z : F) :
    lin f (xs.map (fun c => c*c)) (z*z)=(lin f xs z)^2 := by
  induction xs generalizing z with
  | nil => simp [lin]
  | cons a xs ih => simp only [List.map_cons,lin,map_mul,ih,addSq];ring
theorem lin_twistNine {F : Type*} [CommSemiring F] [CharP F 2] (f : BF64 →+* F) (xs : List BF64) (k : ℕ) (z : F) :
    lin f (twistNine xs k) z=(lin f xs z)^(2^k) := by
  induction k with
  | zero => simp [twistNine]
  | succ k ih =>
    simp only [twistNine,lin,map_zero,zero_mul,zero_add,lin_sqrNine,ih,Nat.pow_succ,pow_mul]
theorem lin_padNine {F : Type*} [CommSemiring F] (f : BF64 →+* F) (xs : List BF64) (n : ℕ) (z : F) :
    lin f (xs++List.replicate n 0) z=lin f xs z := by
  induction xs generalizing z with
  | nil =>
    simp only [List.nil_append,lin]
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,lin,ih]
  | cons a xs ih => simp only [List.cons_append,lin,ih]
theorem cancelNine {F : Type*} [Field F] [CharP F 2] (f : BF64 →+* F) (z : F)
    (xs ys next : List BF64) (k pads : ℕ) (b : BF64)
    (step : joinNine xs ((twistNine ys k).map (fun c => b*c))=next++List.replicate pads 0)
    (hx : lin f xs z=0) (hy : lin f ys z=0) : lin f next z=0 := by
  have h := congrArg (fun t => lin f t z) step
  change lin f (joinNine xs ((twistNine ys k).map (fun c => b*c))) z=lin f (next++List.replicate pads 0) z at h
  rw [lin_joinNine,lin_scaleNine,lin_twistNine,lin_padNine,hx,hy,zero_pow (by positivity),mul_zero,add_zero] at h
  exact h.symm
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
