import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Jet4_Low77Bank

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low.Sums

open Finset

structure Line where
  intercept : ℤ
  slope : ℤ
deriving Inhabited

def Line.atN (l : Line) (d : ℕ) : ℤ := l.intercept + l.slope * (d : ℤ)

/-- Six times the sum of the product of two lines. The factor six is shared
across pieces and divides out once at the end. -/
def prodSum6 (l u : Line) (lo n : ℕ) : ℤ :=
  let a := l.atN lo
  let b := u.atN lo
  let k : ℤ := n
  6*k*a*b + 3*k*(k-1)*(a*u.slope+b*l.slope) +
    k*(k-1)*(2*k-1)*l.slope*u.slope

theorem prodSum6_eq (l u : Line) (lo n : ℕ) :
    prodSum6 l u lo n = 6*(∑ i ∈ range n, l.atN (lo+i)*u.atN (lo+i)) := by
  induction n with
  | zero => simp [prodSum6]
  | succ n ih =>
    rw [sum_range_succ,mul_add,← ih]
    simp [prodSum6,Line.atN]
    ring

end Koala6977.Low.Sums
namespace Koala6977.Low.Bank

open Finset Koala6977.Low.Sums

/-- First excluded d=Y₁+Y₂. The positive part of the inverse taper changes
at most once after its flat part. -/
def endSlice (off qs bs js : ℕ) : ℕ :=
  min (min (13921-off) (13921-js)) (min (min (32161-bs) (32161-qs))
    (max (28800-qs) ((1041151-26*qs-25*off)/51)))

theorem below_end_iff {off qs bs js d : ℕ} : d < endSlice off qs bs js ↔
    d+off ≤ 13920 ∧ d+js ≤ 13920 ∧ d+bs ≤ 32160 ∧ d+qs ≤ maxTotal (off+d) := by
  unfold endSlice maxTotal
  omega

def kinkSlice (off qs bs : ℕ) :=
  let a := 32160-bs+qs
  if bs < qs then 0 else if a ≤ 28799 then 13921 else (1041125-26*a-25*off)/25

theorem below_kink_iff {off qs bs js d : ℕ} (hd : d < endSlice off qs bs js) :
    d < kinkSlice off qs bs ↔ 32160-bs+qs ≤ maxTotal (off+d) := by
  have := below_end_iff.mp hd
  unfold kinkSlice maxTotal at *
  dsimp only
  split_ifs <;> omega

def midSlice (js : ℕ) := (13922-js)/2

def xLine (plain : Bool) (qs bs : ℕ) : Line :=
  ⟨if plain then 32161-(bs : ℤ) else 1-(qs : ℤ),-1⟩

def zLine (rising : Bool) (js : ℕ) : Line :=
  ⟨if rising then 1 else 13921-(js : ℤ),if rising then 1 else -1⟩

private theorem xline_eq {off qs bs js d : ℕ} {plain : Bool} (hd : d < endSlice off qs bs js)
    (hp : plain = decide (d < kinkSlice off qs bs)) :
    (xLength off qs bs d : ℤ) =
      (xLine plain qs bs).atN d + (if plain then 0 else (maxTotal (off+d) : ℤ)) := by
  have he := below_end_iff.mp hd
  simp only [hp,decide_eq_true_eq,xLength,xLine,Line.atN]
  split_ifs with h <;> have := (below_kink_iff (js:=js) hd) <;> omega

private theorem zline_eq {off qs bs js d : ℕ} {rising : Bool} (hd : d < endSlice off qs bs js)
    (hr : rising = decide (d < midSlice js)) : (zLength js d : ℤ) = (zLine rising js).atN d := by
  have he := below_end_iff.mp hd
  cases rising with
  | false =>
    have hm : ¬d < midSlice js := by simpa using hr.symm
    unfold midSlice at hm
    have hx : 13921-(js+d) ≤ d+1 := by omega
    simp only [zLength,min_eq_right hx,zLine,Bool.false_eq_true,↓reduceIte,Line.atN,
      neg_one_mul]
    omega
  | true =>
    have hm : d < midSlice js := by simpa using hr.symm
    unfold midSlice at hm
    have hx : d+1 ≤ 13921-(js+d) := by omega
    simp [zLength,min_eq_left hx,zLine,Line.atN,add_comm]

private theorem zero_past {off qs bs js d : ℕ} (hd : endSlice off qs bs js ≤ d)
    (hJ : d < 13921-off) : zLength js d * xLength off qs bs d = 0 := by
  have h := mt (below_end_iff (off:=off) (qs:=qs) (bs:=bs) (js:=js) (d:=d)).mpr (Nat.not_lt.mpr hd)
  unfold zLength xLength
  apply Nat.mul_eq_zero.mpr
  omega

/-- Two shared prefix sums suffice for all taper evaluations. -/
structure Prefix where
  capSum : ℕ → ℤ
  capMoment : ℕ → ℤ

noncomputable def exactPrefix : Prefix :=
  ⟨fun n => ∑ i ∈ range n, (maxTotal i : ℤ),
   fun n => ∑ i ∈ range n, (i : ℤ)*(maxTotal i : ℤ)⟩

def strip6 (p : Prefix) (off qs bs js lo hi : ℕ) (plain rising : Bool) : ℤ :=
  let u := zLine rising js
  let v := prodSum6 (xLine plain qs bs) u lo (hi-lo)
  if plain then v else
    let s := p.capSum (off+hi) - p.capSum (off+lo)
    let m := p.capMoment (off+hi) - p.capMoment (off+lo)
    v+6*(u.intercept*s+u.slope*(m-(off : ℤ)*s))

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank

open Finset Koala6977.Low.Sums

private theorem prefix_step (f : ℕ → ℤ) (base len : ℕ) :
    (∑ i ∈ range (base+len), f i) - (∑ i ∈ range base, f i) =
    ∑ i ∈ range len, f (base+i) := by
  rw [sum_range_add]
  abel

private theorem strip6_eq (off qs bs js lo hi : ℕ) (plain rising : Bool)
    (hl : lo ≤ hi) (he : hi ≤ endSlice off qs bs js)
    (hp : ∀ d, lo ≤ d → d < hi → plain = decide (d < kinkSlice off qs bs))
    (hr : ∀ d, lo ≤ d → d < hi → rising = decide (d < midSlice js)) :
    strip6 exactPrefix off qs bs js lo hi plain rising =
    6*(∑ d ∈ Ico lo hi, (zLength js d : ℤ) * (xLength off qs bs d : ℤ)) := by
  let n := hi-lo
  have shift : off+hi = (off+lo)+n := by dsimp [n]; omega
  have evals : ∀ (i : ℕ), i ∈ range n →
      (zLength js (lo+i) : ℤ)*(xLength off qs bs (lo+i) : ℤ) =
      (xLine plain qs bs).atN (lo+i) * (zLine rising js).atN (lo+i) +
      (if plain then 0 else (maxTotal (off+lo+i) : ℤ) * (zLine rising js).atN (lo+i)) := by
    intro i hi'
    have hi'' := mem_range.mp hi'
    have hdi : lo+i < hi := by dsimp [n] at hi''; omega
    rw [xline_eq (lt_of_lt_of_le hdi he) (hp _ (by omega) hdi),
      zline_eq (lt_of_lt_of_le hdi he) (hr _ (by omega) hdi)]
    cases plain <;> simp [Nat.add_assoc] <;> ring
  rw [sum_Ico_eq_sum_range]
  change _ = 6*(∑ i ∈ range n, (zLength js (lo+i) : ℤ)*(xLength off qs bs (lo+i) : ℤ))
  rw [sum_congr rfl evals,sum_add_distrib]
  unfold strip6
  simp only
  cases plain with
  | true => simp [prodSum6_eq,n]
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,prodSum6_eq]
    change _ + 6*(_ * ((∑ i ∈ range (off+hi), (maxTotal i : ℤ)) - _) +
      _ * (((∑ i ∈ range (off+hi), (i:ℤ)*(maxTotal i : ℤ)) - _) - _)) = _
    simp only [exactPrefix,shift,prefix_step]
    simp only [Line.atN,Nat.cast_add,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    simp only [n] at ⊢
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

/-- Six times the exact number of quotient columns, evaluated on four strips. -/
def slice6 (p : Prefix) (off qs bs js : ℕ) : ℤ :=
  let e := endSlice off qs bs js
  let k := min e (kinkSlice off qs bs)
  let m := min e (midSlice js)
  let s := strip6 p off qs bs js
  s 0 (min k m) true true + s (min k m) k true false +
    s k (max k m) false true + s (max k m) e false false

theorem slice6_eq (off qs bs js : ℕ) :
    slice6 exactPrefix off qs bs js = 6*(countSlice off qs bs js : ℤ) := by
  let e := endSlice off qs bs js
  let k := min e (kinkSlice off qs bs)
  let m := min e (midSlice js)
  let f (d : ℕ) := (zLength js d : ℤ)*(xLength off qs bs d : ℤ)
  have he : e ≤ 13921-off := by dsimp [e,endSlice]; omega
  have tail : ∑ d ∈ Ico e (13921-off), f d = 0 := by
    apply sum_eq_zero
    intro d hd
    dsimp only [f]
    exact_mod_cast zero_past (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  have tot : (countSlice off qs bs js : ℤ) = ∑ d ∈ range e, f d := by
    unfold countSlice
    push_cast
    have h := sum_range_add_sum_Ico f he
    rw [tail,add_zero] at h
    exact h.symm
  rw [tot]
  unfold slice6
  change strip6 _ _ _ _ _ 0 (min k m) true true + strip6 _ _ _ _ _ (min k m) k true false +
    strip6 _ _ _ _ _ k (max k m) false true + strip6 _ _ _ _ _ (max k m) e false false = _
  repeat' rw [strip6_eq]
  all_goals try (intro d hlo hhi; simp; dsimp [k,m] at *; omega)
  all_goals try (dsimp [k,m,e]; omega)
  simp only [← mul_add]
  congr 1
  change (∑ d ∈ Ico 0 (min k m), f d) + (∑ d ∈ Ico (min k m) k, f d) +
    (∑ d ∈ Ico k (max k m), f d) + (∑ d ∈ Ico (max k m) e, f d) = _
  simp only [sum_Ico_eq_sub f (Nat.zero_le _),sum_Ico_eq_sub f (min_le_left k m),
    sum_Ico_eq_sub f (le_max_left k m),sum_Ico_eq_sub f (show max k m ≤ e by dsimp [k,m];omega),
    range_zero,sum_empty,sub_zero]
  abel

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank

open Finset

private def tri6 (n : ℕ) : ℤ := let x : ℤ := n; 3*x*(x-1)
private def sq6 (n : ℕ) : ℤ := let x : ℤ := n; x*(x-1)*(2*x-1)
private def stair6 (n : ℕ) : ℤ :=
  let q : ℤ := n/26
  let r : ℤ := n%26
  78*q*(q-1)+6*q*r
private def stairM6 (n : ℕ) : ℤ :=
  let q : ℤ := n/26
  let r : ℤ := n%26
  676*q*(q-1)*(2*q-1)+975*q*(q-1)+156*r*q^2+3*q*r*(r-1)

private theorem stair_steps (n : ℕ) :
    stair6 (n+1) = stair6 n + 6*(n/26 : ℕ) ∧
    stairM6 (n+1) = stairM6 n + 6*(n : ℤ)*(n/26 : ℕ) := by
  have hrep : (n:ℤ) = 26*(n/26 : ℕ)+(n%26 : ℕ) := by omega
  unfold stair6 stairM6
  dsimp only
  push_cast
  by_cases h : n%26 = 25
  · have hq : ((n:ℤ)+1)/26 = (n:ℤ)/26+1 := by omega
    have hr : ((n:ℤ)+1)%26 = 0 := by omega
    have hr' : (n:ℤ)%26 = 25 := by omega
    rw [hq,hr,hr']
    push_cast at hrep
    rw [hr'] at hrep
    constructor <;> nlinarith only [hrep,congrArg (fun x : ℤ => x*((n:ℤ)/26)) hrep]
  · have hq : ((n:ℤ)+1)/26 = (n:ℤ)/26 := by omega
    have hr : ((n:ℤ)+1)%26 = (n:ℤ)%26+1 := by omega
    rw [hq,hr]
    push_cast at hrep
    constructor <;> nlinarith only [hrep,congrArg (fun x : ℤ => x*((n:ℤ)/26)) hrep]

private def midSum6 (n : ℕ) : ℤ :=
  let x := n+8
  6*40050*(x : ℤ)-tri6 x+stair6 x
private def midMoment6 (n : ℕ) : ℤ :=
  let x := n+8
  40050*tri6 x-sq6 x+stairM6 x-8*midSum6 n

private theorem middle_steps (n : ℕ) (h₁ : 8198 ≤ n) (h₂ : n < 11693) :
    midSum6 (n+1) = midSum6 n + 6*maxTotal n ∧
    midMoment6 (n+1) = midMoment6 n + 6*(n : ℤ)*maxTotal n := by
  have hval : (maxTotal n : ℤ) = 40050-((n:ℤ)+8)+((n+8)/26 : ℕ) := by unfold maxTotal; omega
  have ⟨hs,hm⟩ := stair_steps (n+8)
  have he : n+1+8=n+8+1 := by omega
  simp only [midSum6,midMoment6,he,hs,hm,tri6,sq6,hval]
  push_cast
  constructor <;> ring

/-- The taper is constant, then linear with a period-26 floor correction,
then constant again. Both primitives are scaled by six. -/
def closedSum6 (n : ℕ) : ℤ :=
  let a := min n 8198
  let b := min n 11693
  6*32160*(a:ℤ)+midSum6 b-midSum6 a+6*28799*((n:ℤ)-b)

def closedMoment6 (n : ℕ) : ℤ :=
  let a := min n 8198
  let b := min n 11693
  32160*tri6 a+midMoment6 b-midMoment6 a+28799*(tri6 n-tri6 b)

private theorem closed_steps (n : ℕ) :
    closedSum6 (n+1) = closedSum6 n + 6*maxTotal n ∧
    closedMoment6 (n+1) = closedMoment6 n + 6*(n : ℤ)*maxTotal n := by
  unfold closedSum6 closedMoment6
  dsimp only
  by_cases h : n < 8198
  · have hc : maxTotal n = 32160 := by unfold maxTotal; omega
    simp only [min_eq_left (show n+1 ≤ 8198 by omega),min_eq_left (show n+1 ≤ 11693 by omega),
      min_eq_left (show n ≤ 8198 by omega),min_eq_left (show n ≤ 11693 by omega),hc,tri6]
    push_cast
    constructor <;> ring
  · by_cases h' : n < 11693
    · have ⟨hs,hm⟩ := middle_steps n (by omega) h'
      simp only [min_eq_right (show 8198 ≤ n+1 by omega),min_eq_left (show n+1 ≤ 11693 by omega),
        min_eq_right (show 8198 ≤ n by omega), min_eq_left (show n ≤ 11693 by omega),hs,hm]
      push_cast
      constructor <;> ring
    · have hc : maxTotal n = 28799 := by unfold maxTotal; omega
      simp only [min_eq_right (show 8198 ≤ n+1 by omega),min_eq_right (show 11693 ≤ n+1 by omega),
        min_eq_right (show 8198 ≤ n by omega),min_eq_right (show 11693 ≤ n by omega),hc,tri6]
      push_cast
      constructor <;> ring

def closedPrefix : Prefix := ⟨fun n => closedSum6 n / 6,fun n => closedMoment6 n / 6⟩

theorem closedPrefix_eq : closedPrefix = exactPrefix := by
  have H (n : ℕ) : closedSum6 n = 6 * exactPrefix.capSum n ∧
      closedMoment6 n = 6 * exactPrefix.capMoment n := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have ⟨h₁,h₂⟩ := closed_steps n
      simp only [h₁,h₂,ih.1,ih.2,exactPrefix,sum_range_succ]
      constructor <;> ring
  have hs : closedPrefix.capSum = exactPrefix.capSum := funext fun n => by
    change closedSum6 n / 6 = _
    rw [(H n).1]; omega
  have hm : closedPrefix.capMoment = exactPrefix.capMoment := funext fun n => by
    change closedMoment6 n / 6 = _
    rw [(H n).2]; omega
  have he (a b : Prefix) (hs : a.capSum = b.capSum) (hm : a.capMoment = b.capMoment) : a = b := by
    cases a; cases b; congr
  exact he _ _ hs hm

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank

open Finset Koala6977.Low.Sums

def flatEnd (bs js : ℕ) := min (13921-js) (32161-bs)
def flatCount (bs js : ℕ) :=
  ∑ d ∈ range (flatEnd bs js), zLength js d * (32161-(bs+d))

def flat6 (bs js : ℕ) : ℤ :=
  let e := flatEnd bs js
  let m := min e (midSlice js)
  let x := xLine true 0 bs
  prodSum6 x (zLine true js) 0 m + prodSum6 x (zLine false js) m (e-m)

/-- Dropping the taper leaves a two-piece quadratic in differentiated degree. -/
theorem flat6_eq (bs js : ℕ) : flat6 bs js = 6*(flatCount bs js : ℤ) := by
  let e := flatEnd bs js
  let m := min e (midSlice js)
  let v (d : ℕ) := (zLength js d : ℤ)*(32161-(bs+d) : ℕ)
  have hx {d : ℕ} (hd : d < e) : (xLine true 0 bs).atN d = ((32161-(bs+d) : ℕ) : ℤ) := by
    dsimp [xLine,Line.atN,flatEnd,e] at *
    omega
  have hz {d : ℕ} (hd : d < e) (b : Bool) (h : b = decide (d < midSlice js)) :
      (zLine b js).atN d = (zLength js d : ℤ) := by
    cases b with
    | true =>
      have h' : d < midSlice js := by simpa using h.symm
      unfold midSlice at h'
      dsimp [e,flatEnd] at hd
      have hmin : d+1 ≤ 13921-(js+d) := by omega
      simp [zLength,min_eq_left hmin,zLine,Line.atN,add_comm]
    | false =>
      have h' : ¬d < midSlice js := by simpa using h.symm
      unfold midSlice at h'
      dsimp [e,flatEnd] at hd
      have hmin : 13921-(js+d) ≤ d+1 := by omega
      simp [zLength,min_eq_right hmin,zLine,Line.atN]
      omega
  have prim (a b : ℕ) (h : a ≤ b) (h' : b ≤ e) (z : Bool)
      (hz' : ∀ d, a ≤ d → d < b → z = decide (d < midSlice js)) :
      prodSum6 (xLine true 0 bs) (zLine z js) a (b-a) = 6*(∑ d ∈ Ico a b, v d) := by
    rw [prodSum6_eq,sum_Ico_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hdi : a+i < b := by have := mem_range.mp hi;omega
    rw [hx (lt_of_lt_of_le hdi h'),hz (lt_of_lt_of_le hdi h') _ (hz' _ (by omega) hdi)]
    exact mul_comm _ _
  have ha := prim 0 m (Nat.zero_le _) (by dsimp [m];omega) true (by intros;simp;dsimp [m] at *;omega)
  have hb := prim m e (by dsimp [m];omega) le_rfl false (by intros;simp;dsimp [m] at *;omega)
  simp only [Nat.sub_zero] at ha
  unfold flat6 flatCount
  dsimp only
  change _ + _ = 6 * (↑(∑ d ∈ range e, zLength js d*(32161-(bs+d))) : ℤ)
  rw [ha,hb,← mul_add,sum_Ico_eq_sub v (Nat.zero_le _),sum_Ico_eq_sub v (show m ≤ e by dsimp [m];omega)]
  simp only [range_zero,sum_empty,sub_zero]
  push_cast
  dsimp [v]
  abel

theorem countSlice_le_flat {off qs bs js lb lj : ℕ} (hb : lb ≤ bs) (hj : lj ≤ js) :
    countSlice off qs bs js ≤ flatCount lb lj := by
  classical
  unfold countSlice flatCount
  let f (d : ℕ) := zLength js d*xLength off qs bs d
  have he : ∑ d ∈ range (13921-off), f d =
      ∑ d ∈ (range (13921-off)).filter (· < flatEnd lb lj), f d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have hn' : flatEnd lb lj ≤ d := by simpa [hd] using hn
    dsimp [flatEnd] at hn'
    dsimp [f,zLength,xLength]
    apply Nat.mul_eq_zero.mpr
    omega
  rw [show (∑ d ∈ range (13921-off), zLength js d * xLength off qs bs d) = _ from he]
  apply (sum_le_sum_of_subset (t := range (flatEnd lb lj)) (f := f) (fun d hd => mem_range.mpr (mem_filter.mp hd).2)).trans
  apply sum_le_sum
  intro d _
  apply Nat.mul_le_mul
  · unfold zLength;omega
  · unfold xLength;omega

/-- The least affine charge over a block occurs at an endpoint. -/
theorem block_charge {r d l h : ℕ} (hl : l ≤ d) (hd : d ≤ h) (hhr : h ≤ r) (a b : ℕ) :
    min (a*l+(r-l)*b) (a*h+(r-h)*b) ≤ a*d+(r-d)*b := by
  have step (x y : ℕ) (hxy : x ≤ y) (hyr : y ≤ r) :
      a*y+(r-y)*b + (y-x)*b = a*x+(r-x)*b+a*(y-x) := by
    have u : y=x+(y-x) := by omega
    have v : r-x=r-y+(y-x) := by omega
    nlinarith only [congrArg (a*·) u,congrArg (·*b) v]
  by_cases hab : b ≤ a
  · apply (min_le_left _ _).trans
    have h := Nat.mul_le_mul_left (d-l) hab
    have := step l d hl (hd.trans hhr)
    nlinarith only [h,this]
  · apply (min_le_right _ _).trans
    have h := Nat.mul_le_mul_left (h-d) (Nat.le_of_not_ge hab)
    have := step d _ hd hhr
    nlinarith only [h,this]

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank
open Finset

def flatFast (b j : ℕ) := (flat6 b j / 6).toNat

theorem flatFast_eq (b j : ℕ) : flatFast b j = flatCount b j := by
  unfold flatFast
  rw [flat6_eq]
  omega

def cutCharge (a b r lo hi : ℕ) := min (a*lo+(r-lo)*b) (a*hi+(r-hi)*b)

def projPart (b j r lo hi : ℕ) := (hi-lo)*
  flatFast (cutCharge 1 b r lo (hi-1)) (cutCharge 3 j r lo (hi-1))

def projStrips (b j r step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, lo =>
    if lo < r then
      let hi := min r (lo+step)
      projPart b j r lo hi + projStrips b j r step fuel hi
    else 0

def projCol (b j r t : ℕ) :=
  countSlice t (t+(r-t)*b) (t+(r-t)*b) (3*t+(r-t)*j)

theorem projPart_bound (b j r lo hi : ℕ) (hd : hi ≤ r) :
    (∑ t ∈ Ico lo hi, projCol b j r t) ≤ projPart b j r lo hi := by
  unfold projPart
  rw [flatFast_eq]
  calc (∑ t ∈ Ico lo hi, projCol b j r t) ≤
      ∑ _ ∈ Ico lo hi, flatCount (cutCharge 1 b r lo (hi-1)) (cutCharge 3 j r lo (hi-1)) := by
        apply sum_le_sum
        intro t ht
        have ⟨hl,hu⟩ := mem_Ico.mp ht
        apply countSlice_le_flat
        · simpa only [one_mul,cutCharge] using block_charge (r:=r) hl
            (show t ≤ hi-1 by omega) (by omega : hi-1 ≤ r) 1 b
        · exact block_charge hl (show t ≤ hi-1 by omega) (by omega : hi-1 ≤ r) 3 j
    _ = _ := by simp

theorem projStrips_bound (b j r step fuel lo : ℕ) (hs : 0 < step) (hc : r ≤ lo+fuel*step) :
    (∑ t ∈ Ico lo r, projCol b j r t) ≤ projStrips b j r step fuel lo := by
  induction fuel generalizing lo with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at hc
    simp [projStrips,Ico_eq_empty_of_le hc]
  | succ n ih =>
    by_cases hl : lo < r
    · rw [projStrips,if_pos hl]
      set hi := min r (lo+step)
      have hh : hi ≤ r := min_le_left _ _
      have h0 : lo ≤ hi := by dsimp [hi];omega
      have ht : r ≤ hi+n*step := by
        rw [Nat.succ_mul] at hc;dsimp [hi];omega
      rw [← sum_Ico_consecutive (f:=projCol b j r) h0 hh]
      exact Nat.add_le_add (projPart_bound _ _ _ _ _ hh) (ih hi ht)
    · simp [projStrips,hl,Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]

/-- An initial prefix is subdivided into blocks. Above order r the divisor
has exponent zero and each coefficient has its full physical slice. -/
theorem projected_count {b j r tail : ℕ} (hr : r ≤ 4321)
    (htail : (∑ t ∈ Ico r 4321, fullSlice t) ≤ tail) (step fuel : ℕ)
    (hs : 0 < step) (hc : r ≤ fuel*step) :
    (∑ t : Fin 4321, projCol b j r t) ≤ tail + projStrips b j r step fuel 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  rw [← sum_range_add_sum_Ico (projCol b j r) hr]
  have hfull : (∑ t ∈ Ico r 4321, projCol b j r t) = ∑ t ∈ Ico r 4321, fullSlice t := by
    apply sum_congr rfl
    intro t ht
    simp [projCol,fullSlice,Nat.sub_eq_zero_of_le (mem_Ico.mp ht).1]
  rw [hfull]
  have h0 := projStrips_bound b j r step fuel 0 hs (by simpa using hc)
  rw [Nat.Ico_zero_eq_range] at h0
  omega

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank
open Finset MvPolynomial Koala6977.Low.Last

def exactSlice (o q b j : Nat) := (slice6 closedPrefix o q b j / 6).toNat

theorem exactSlice_eq (o q b j : Nat) : exactSlice o q b j = countSlice o q b j := by
  unfold exactSlice
  rw [closedPrefix_eq,slice6_eq]
  omega

def twoCol (b j r t : Nat) :=
  let s := r-t
  min (countSlice t (t+s*b) (t+s*b) (3*t+s*j))
    (countSlice (t+s*((j+1)/2)) (t+s*((j+1)/2)) (t+s*b) (3*t+s*j))

theorem two_rank {k : Type*} [Field k] (V : Submodule k (Row k)) (phys : ∀ f ∈ V, ∀ n ∈ f.support, Physical n)
    (a : Coeff k) (ha : a ≠ 0) (r b j : Nat) (hb : b ≤ a.weightedTotalDegree wB) (hj : j ≤ a.weightedTotalDegree wJ)
    (hdiv : ∀ f ∈ V, f ≠ 0 → a^(r-f.degreeOf 3) ∣ (pres f).leadingCoeff) :
    Module.finrank k V ≤ ∑ t : Fin 4321, twoCol b j r t := by
  let bcol t := countSlice t (t+(r-t)*b) (t+(r-t)*b) (3*t+(r-t)*j)
  let jcol t := countSlice (t+(r-t)*((j+1)/2)) (t+(r-t)*((j+1)/2)) (t+(r-t)*b) (3*t+(r-t)*j)
  apply (rank_bound V phys a ha r b j hb hj hdiv (fun t => decide (jcol t ≤ bcol t))).trans
  apply sum_le_sum
  intro t _
  by_cases h : jcol t ≤ bcol t
  · simp only [h,decide_true,offset,shift,ite_true]
    change jcol t ≤ min (bcol t) (jcol t)
    exact le_min h le_rfl
  · simp only [h,decide_false,offset,shift,Bool.false_eq_true,ite_false]
    change bcol t ≤ min (bcol t) (jcol t)
    exact le_min le_rfl (Nat.le_of_not_ge h)

def blockFee (b j r l h : Nat) :=
  let bc := cutCharge 1 b r l (h-1)
  let jc := cutCharge 3 j r l (h-1)
  let uc := cutCharge 1 ((j+1)/2) r l (h-1)
  (h-l)*min (exactSlice l bc bc jc) (exactSlice uc uc bc jc)

theorem blockFee_sound {b j r l h : Nat} (hr : h ≤ r) :
    ∑ t ∈ Ico l h, twoCol b j r t ≤ blockFee b j r l h := by
  unfold blockFee
  simp only [exactSlice_eq]
  let bc0 := cutCharge 1 b r l (h-1)
  let jc0 := cutCharge 3 j r l (h-1)
  let uc0 := cutCharge 1 ((j+1)/2) r l (h-1)
  let cap := min (countSlice l bc0 bc0 jc0) (countSlice uc0 uc0 bc0 jc0)
  change _ ≤ (h-l)*cap
  have ht : (h-l)*cap = ∑ _ ∈ Ico l h, cap := by simp
  rw [ht]
  apply sum_le_sum
  intro t ht
  obtain ⟨hl,hh⟩ := mem_Ico.mp ht
  have hh' : t≤h-1 := by omega
  have hh'' : h-1≤r := by omega
  have bc := block_charge hl hh' hh'' 1 b
  have jc := block_charge hl hh' hh'' 3 j
  have uc := block_charge hl hh' hh'' 1 ((j+1)/2)
  simp only [one_mul] at bc uc
  dsimp only [cap,bc0,jc0,uc0,twoCol]
  apply min_le_min
  · exact countSlice_anti hl (by simpa [cutCharge] using bc) (by simpa [cutCharge] using bc) jc
  · exact countSlice_anti (by simpa [cutCharge] using uc) (by simpa [cutCharge] using uc) (by simpa [cutCharge] using bc) jc

def twoBlocks (b j r step : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,l => if l<r then
      let h := min r (l+step)
      blockFee b j r l h + twoBlocks b j r step n h
    else 0

theorem twoBlocks_sound (b j r step n l : Nat) (hs : 0<step) (hn : r≤l+n*step) :
    (∑ t ∈ Ico l r, twoCol b j r t) ≤ twoBlocks b j r step n l := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at hn
    simp [twoBlocks,Ico_eq_empty_of_le hn]
  | succ n ih =>
    by_cases hd : l<r
    · rw [twoBlocks,if_pos hd]
      set h := min r (l+step)
      have h1 : h≤r := min_le_left _ _
      have h2 : l≤h := by dsimp [h];omega
      have h3 : r≤h+n*step := by rw [Nat.succ_mul] at hn;dsimp [h];omega
      rw [← sum_Ico_consecutive (f:=twoCol b j r) h2 h1]
      exact Nat.add_le_add (blockFee_sound h1) (ih h h3)
    · simp [twoBlocks,hd,Ico_eq_empty_of_le (Nat.le_of_not_gt hd)]

theorem two_payment {b j r tail : Nat} (hr : r ≤ 4321) (ht : (∑ t ∈ Ico r 4321, fullSlice t) ≤ tail)
    (step n : Nat) (hs : 0<step) (hn : r≤n*step) :
    (∑ t : Fin 4321,twoCol b j r t) ≤ tail+twoBlocks b j r step n 0 := by
  rw [Fin.sum_univ_eq_sum_range,← sum_range_add_sum_Ico (twoCol b j r) hr]
  have hf : (∑ t ∈ Ico r 4321, twoCol b j r t) = ∑ t ∈ Ico r 4321,fullSlice t := by
    apply sum_congr rfl
    intro t ht'
    simp [twoCol,fullSlice,Nat.sub_eq_zero_of_le (mem_Ico.mp ht').1]
  rw [hf]
  have h0 := twoBlocks_sound b j r step n 0 hs (by simpa using hn)
  rw [Nat.Ico_zero_eq_range] at h0
  omega
end Koala6977.Low.Bank
