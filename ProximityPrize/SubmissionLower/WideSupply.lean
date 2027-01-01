import ProximityPrize.SubmissionLower.QuinticVertical
import ProximityPrize.SubmissionLower.QuinticSupply
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
section
open Finset
namespace SecantCost
open Finset
def quad(a b n:ℕ):=
 n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))
theorem quad_eq(a b n:ℕ):
  quad a b n=6*∑k∈range n,(a+b*k)*(a+b*k+1):=by
 induction n with
 | zero=>simp[quad,mul_assoc]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  cases n with
  | zero=>simp[quad,mul_assoc]
  | succ n=>
   unfold quad
   rw[show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
    show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
   ring
theorem sum_min(k v:ℕ):
  2*(∑j∈range k,min (j+1) v)+(k-v)*((k-v)+1)=k*(k+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,mul_add]
  by_cases hv:k<v
  · rw[min_eq_left (by omega:k+1≤v),show k+1-v=0 by omega]
    rw[show k-v=0 by omega] at ih
    nlinarith
  · rw[min_eq_right (by omega:v≤k+1),show k+1-v=k-v+1 by omega]
    have hm:k-v+v=k:=by omega
    nlinarith
def unit(d w j k:ℕ):ℕ:=
 if j≤k∧w-2*k+4≤d-k then min (4*j) (d-k+4*(w-2*k)+1) else 0
theorem one(d w L k:ℕ)(hl:k≤L)(hd:k≤d)(hw:2*k≤w)
  (ha:w+4-d≤k):
  4*(k*(k+1))≤2*(∑j∈range L,unit d w (j+1) k) +
   4*((4*k-(d+4*w+1)/4)*((4*k-(d+4*w+1)/4)+1)):=by
 let v:=(d+4*w+1)/4-3*k
 have h:4*(∑j∈range k,min (j+1) v)≤ ∑j∈range L,unit d w (j+1) k:=by
  rw[mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
  apply sum_le_sum
  intro j hj
  rw[mem_range] at hj
  unfold unit v
  rw[if_pos (by omega)]
  omega
 have hv:k-v≤4*k-(d+4*w+1)/4:=by unfold v;omega
 have hp:=Nat.mul_le_mul hv (Nat.add_le_add_right hv 1)
 have hs:=sum_min k v
 omega
def lower(d w:ℕ):ℕ:=
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 quad a 1 (U-a)-quad (4*b-T) 4 (U-b)
theorem lower_le(d w L:ℕ)(hl:min d (w/2)≤L):
  lower d w≤3*(∑k∈range (min d (w/2)+1), ∑j∈range L,unit d w (j+1) k):=by
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 let g (k:ℕ):= ∑j∈range L,unit d w (j+1) k
 have hq:quad a 1 (U-a)=6*(∑k∈Ico a U,k*(k+1)):=by
  simp[quad_eq,sum_Ico_eq_sum_range]
 have hb:quad (4*b-T) 4 (U-b)=6*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  have he: ∑k∈Ico b U,(4*k-T)*((4*k-T)+1) =
    ∑k∈Ico a U,(4*k-T)*((4*k-T)+1):=by
   apply sum_subset
   · intro k hk
     simp only[mem_Ico] at *
     unfold b at *
     omega
   · intro k hk hn
     have h:4*k-T=0:=by
      simp only[mem_Ico] at hk hn
      unfold b at hn
      omega
     rw[h,zero_mul]
  rw[←he,quad_eq,sum_Ico_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro k _
  rw[show 4*(b+k)-T=4*b-T+4*k by unfold b;omega]
 have hSum:4*(∑k∈Ico a U,k*(k+1))≤2*(∑k∈Ico a U,g k)
   + 4*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw[mem_Ico] at hk
  unfold U at hk
  exact one d w L k (by omega) (by omega) (by omega) hk.1
 have ht: ∑k∈Ico a U,g k≤ ∑k∈range U,g k:=by
  apply sum_le_sum_of_subset
  exact fun i hi=>mem_range.mpr (mem_Ico.mp hi).2
 change quad a 1 (U-a)-quad (4*b-T) 4 (U-b)≤3*(∑k∈range U,g k)
 rw[hq,hb]
 omega
theorem lower_discount(q:Tray)(i:ℕ):
  lower (q.depth i) (q.room i)*(q.A-q.a*i)*(q.B-q.b*i) ≤
   3*(∑j∈range (limit q 0),discount q i (j+1)):=by
 have hL:min (q.depth i) (q.room i/2)≤limit q 0:=by
  unfold limit Tray.depth Tray.room
  omega
 have h:=lower_le (q.depth i) (q.room i) (limit q 0) hL
 have he (j k:ℕ):cutWeight q i j k =
   unit (q.depth i) (q.room i) j k*(q.A-q.a*i)*(q.B-q.b*i):=by
  unfold cutWeight unit
  split<;>simp
 simp_rw [discount,he,←Finset.sum_mul]
 rw[Finset.sum_comm,←mul_assoc,←mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
end SecantCost
namespace SecantCost
section FastTallyW
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
private def diff (f : ℕ → ℤ) (k : ℕ) : ℤ := f (k + 1) - f k
private theorem sum_choose (m j : ℕ) : ∑ k ∈ range m, (Nat.choose k j : ℤ) = Nat.choose m (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
private theorem telescope (f : ℕ → ℤ) (k : ℕ) : f k = f 0 + ∑ t ∈ range k, diff f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← add_assoc, ← ih, diff]; ring
private theorem sum_newton (d : ℕ) : ∀ (f : ℕ → ℤ) (m : ℕ),
    (∀ k, k + d < m → (diff^[d] f) k = 0) →
    ∑ k ∈ range m, f k = ∑ j ∈ range d, (diff^[j] f) 0 * (Nat.choose m (j + 1) : ℤ) := by
  induction d with
  | zero =>
    intro f m h; simp only [range_zero, sum_empty]
    exact sum_eq_zero fun k hk => h k (by rw [mem_range] at hk; omega)
  | succ d ih =>
    intro f m h
    have hstep : ∀ k ∈ range m, f k = f 0 + ∑ j ∈ range d, (diff^[j + 1] f) 0 * (Nat.choose k (j + 1) : ℤ) := by
      intro k hk; rw [mem_range] at hk
      rw [telescope f k, ih (diff f) k (fun t ht => by rw [← Function.iterate_succ_apply]; exact h t (by omega))]
      simp only [← Function.iterate_succ_apply]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
    have hswap : ∑ j ∈ range d, ∑ k ∈ range m, (diff^[j + 1] f) 0 * (Nat.choose k (j + 1) : ℤ) =
        ∑ j ∈ range d, (diff^[j + 1] f) 0 * (Nat.choose m (j + 2) : ℤ) := by
      apply sum_congr rfl; intro j _; rw [← mul_sum, sum_choose]
    rw [hswap, sum_range_succ', Function.iterate_zero_apply, Nat.choose_one_right, mul_comm (m : ℤ), add_comm]
private def strictZ {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  Int.casesOn x (fun n => Nat.casesOn (Nat.add n 1) (f 0) (fun n => f (Int.ofNat n)))
    (fun n => Nat.casesOn (Nat.add n 1) (f (-1)) (fun n => f (Int.negSucc n)))
private theorem strictZ_eq {α : Type} (x : ℤ) (f : ℤ → α) : strictZ x f = f x := by cases x <;> rfl
private def strictN {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem strictN_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictN x f = f x := rfl
private def newton6 (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  strictZ (f 0) fun v0 => strictZ (f 1) fun v1 => strictZ (f 2) fun v2 =>
  strictZ (f 3) fun v3 => strictZ (f 4) fun v4 => strictZ (f 5) fun v5 =>
  strictN (m * (m - 1) / 2) fun c2 => strictN (c2 * (m - 2) / 3) fun c3 =>
  strictN (c3 * (m - 3) / 4) fun c4 => strictN (c4 * (m - 4) / 5) fun c5 =>
  strictN (c5 * (m - 5) / 6) fun c6 =>
  v0 * m + (v1 - v0) * c2 + (v2 - 2 * v1 + v0) * c3 +
  (v3 - 3 * v2 + 3 * v1 - v0) * c4 + (v4 - 4 * v3 + 6 * v2 - 4 * v1 + v0) * c5 +
  (v5 - 5 * v4 + 10 * v3 - 10 * v2 + 5 * v1 - v0) * c6
private theorem choose_step (m k : ℕ) : Nat.choose m k * (m - k) / (k + 1) = Nat.choose m (k + 1) := by
  have h := Nat.choose_succ_right_eq m k
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos k)]
private theorem newton6_eq (f : ℕ → ℤ) (m : ℕ) :
    newton6 f m = ∑ j ∈ range 6, (diff^[j] f) 0 * (Nat.choose m (j + 1) : ℤ) := by
  have hc1 : Nat.choose m 1 = m := Nat.choose_one_right m
  have hc2 : m * (m - 1) / 2 = Nat.choose m 2 := by have := choose_step m 1; rw [hc1] at this; exact this
  have hc3 : Nat.choose m 2 * (m - 2) / 3 = Nat.choose m 3 := choose_step m 2
  have hc4 : Nat.choose m 3 * (m - 3) / 4 = Nat.choose m 4 := choose_step m 3
  have hc5 : Nat.choose m 4 * (m - 4) / 5 = Nat.choose m 5 := choose_step m 4
  have hc6 : Nat.choose m 5 * (m - 5) / 6 = Nat.choose m 6 := choose_step m 5
  unfold newton6
  simp only [strictZ_eq, strictN_eq, hc2, hc3, hc4, hc5, hc6]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_succ_apply', Function.iterate_zero_apply, diff, hc1]
  ring
private def quadZ (a b n : ℤ) : ℤ :=
  n * (6 * a * (a + 1) + 3 * b * (2 * a + 1) * (n - 1) + b * b * (n - 1) * (2 * n - 1))
private theorem quad_coe (a b n : ℕ) : (quad a b n : ℤ) = quadZ a b n := by
  cases n with
  | zero => simp [quad, quadZ]
  | succ n =>
    unfold quad quadZ
    have h1 : ((n + 1 - 1 : ℕ) : ℤ) = (n : ℤ) := by omega
    have h2 : ((2 * (n + 1) - 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by omega
    push_cast [h1, h2]; ring
private theorem diff_iter_add (d : ℕ) (f g : ℕ → ℤ) (k : ℕ) :
    (diff^[d] (fun t => f t + g t)) k = (diff^[d] f) k + (diff^[d] g) k := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : diff (fun t => f t + g t) = fun t => diff f t + diff g t := by funext t; unfold diff; ring
    rw [this, ih]
private theorem diff_iter_const_mul (d : ℕ) (c : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    (diff^[d] (fun t => c * f t)) k = c * (diff^[d] f) k := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : diff (fun t => c * f t) = fun t => c * diff f t := by funext t; unfold diff; ring
    rw [this, ih]
private theorem diff6_deg5 (c0 c1 c2 c3 c4 c5 : ℤ) (k : ℕ) :
    (diff^[6] (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5)) k = 0 := by
  have h0 : ∀ t, (diff^[6] (fun _ : ℕ => (1 : ℤ))) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]
  have h1 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ))) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]
  have h2 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^2)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h3 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^3)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h4 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^4)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h5 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^5)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have hlin : (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5) =
      (fun t : ℕ => (((((c0 * 1 + c1 * (t:ℤ)) + c2 * (t:ℤ)^2) + c3 * (t:ℤ)^3) + c4 * (t:ℤ)^4) + c5 * (t:ℤ)^5)) := by
    funext t; ring
  rw [hlin]; simp only [diff_iter_add, diff_iter_const_mul, h0, h1, h2, h3, h4, h5, mul_zero, add_zero]
private theorem diff6_poly (a0 a1 u0 u1 b0 b1 v0 v1 A0 a16 B0 b16 : ℤ) (k : ℕ) :
    (diff^[6] (fun t : ℕ =>
      (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) *
      (A0 - a16 * t) * (B0 - b16 * t))) k = 0 := by
  have hex : ∃ c0 c1 c2 c3 c4 c5 : ℤ, ∀ x : ℤ,
      (quadZ (a0 + a1 * x) 1 (u0 + u1 * x) - quadZ (b0 + b1 * x) 4 (v0 + v1 * x)) * (A0 - a16 * x) * (B0 - b16 * x) =
      c0 + c1 * x + c2 * x^2 + c3 * x^3 + c4 * x^4 + c5 * x^5 := by
    have hq : ∀ p0 p1 s q0 q1 : ℤ, ∃ d0 d1 d2 d3 : ℤ, ∀ x : ℤ,
        quadZ (p0 + p1 * x) s (q0 + q1 * x) = d0 + d1 * x + d2 * x^2 + d3 * x^3 := by
      intro p0 p1 s q0 q1
      refine ⟨q0 * (6 * p0 * (p0 + 1) + 3 * s * (2 * p0 + 1) * (q0 - 1) + s * s * (q0 - 1) * (2 * q0 - 1)),
              q1 * (6 * p0 * (p0 + 1) + 3 * s * (2 * p0 + 1) * (q0 - 1) + s * s * (q0 - 1) * (2 * q0 - 1)) +
              q0 * (6 * p1 * (2 * p0 + 1) + 3 * s * (2 * p1 * (q0 - 1) + (2 * p0 + 1) * q1) + s * s * (4 * q0 - 3) * q1),
              q1 * (6 * p1 * (2 * p0 + 1) + 3 * s * (2 * p1 * (q0 - 1) + (2 * p0 + 1) * q1) + s * s * (4 * q0 - 3) * q1) +
              q0 * (6 * p1 * p1 + 6 * s * p1 * q1 + 2 * s * s * q1 * q1),
              q1 * (6 * p1 * p1 + 6 * s * p1 * q1 + 2 * s * s * q1 * q1), fun x => ?_⟩
      unfold quadZ; ring
    obtain ⟨d0, d1, d2, d3, hd⟩ := hq a0 a1 1 u0 u1
    obtain ⟨e0, e1, e2, e3, he⟩ := hq b0 b1 4 v0 v1
    let f0 := d0 - e0; let f1 := d1 - e1; let f2 := d2 - e2; let f3 := d3 - e3
    let g0 := A0 * B0; let g1 := -(A0 * b16 + a16 * B0); let g2 := a16 * b16
    refine ⟨f0 * g0, f0 * g1 + f1 * g0, f0 * g2 + f1 * g1 + f2 * g0,
            f1 * g2 + f2 * g1 + f3 * g0, f2 * g2 + f3 * g1, f3 * g2, fun x => ?_⟩
    rw [hd x, he x]; dsimp only [f0, f1, f2, f3, g0, g1, g2]; ring
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hex
  have hfn : (fun t : ℕ => (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) * (A0 - a16 * t) * (B0 - b16 * t)) =
      (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5) := by
    funext t; exact hc t
  rw [hfn]; exact diff6_deg5 c0 c1 c2 c3 c4 c5 k

private def lowerZ (d w : ℕ) : ℤ :=
  let a := w + 4 - d
  let T := (d + 4 * w + 1) / 4
  let b := max a (T / 4 + 1)
  let U := min d (w / 2) + 1
  (quad a 1 (U - a) : ℤ) - (quad (4 * b - T) 4 (U - b) : ℤ)
private theorem lowerZ_le (d w : ℕ) : lowerZ d w ≤ (lower d w : ℤ) := by
  unfold lowerZ lower; dsimp only; omega
private def segTerm (D W A B a b r q : ℕ) : ℕ :=
  let i := 16 * q + r
  lower (D - 5 * i) (W - i) * (A - a * i) * (B - b * i)
private def segTermZ (D W A B a b r q : ℕ) : ℤ :=
  let i := 16 * q + r
  lowerZ (D - 5 * i) (W - i) * ((A - a * i : ℕ) : ℤ) * ((B - b * i : ℕ) : ℤ)
private theorem segTermZ_le (D W A B a b r q : ℕ) : segTermZ D W A B a b r q ≤ (segTerm D W A B a b r q : ℤ) := by
  unfold segTermZ segTerm
  push_cast
  have h1 := lowerZ_le (D - 5 * (16 * q + r)) (W - (16 * q + r))
  have h2 : (0 : ℤ) ≤ ((A - a * (16 * q + r) : ℕ) : ℤ) := Nat.cast_nonneg _
  have h3 : (0 : ℤ) ≤ ((B - b * (16 * q + r) : ℕ) : ℤ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3

private def segOk (D W A B a b r q0 len : ℕ) : Bool :=
  let i1 := 16 * (q0 + len - 1) + r
  let i0 := 16 * q0 + r
  let d0 := D - 5 * i0; let w0 := W - i0
  let d1 := D - 5 * i1; let w1 := W - i1
  let a0 := w0 + 4 - d0; let a1 := w1 + 4 - d1
  let t0 := (d0 + 4 * w0 + 1) / 4 / 4 + 1; let t1 := (d1 + 4 * w1 + 1) / 4 / 4 + 1
  let u0 := min d0 (w0 / 2) + 1; let u1 := min d1 (w1 / 2) + 1
  let b0 := max a0 t0; let b1 := max a1 t1
  Nat.ble 6 len &&
  Nat.ble (5 * i1) D && Nat.ble i1 W && Nat.ble (a * i1) A && Nat.ble (b * i1) B &&
  ((Nat.ble (w0 + 4) d0 && Nat.ble (w1 + 4) d1) || (Nat.ble d0 (w0 + 4) && Nat.ble d1 (w1 + 4))) &&
  ((Nat.ble a0 t0 && Nat.ble a1 t1) || (Nat.ble t0 a0 && Nat.ble t1 a1)) &&
  ((Nat.ble d0 (w0 / 2) && Nat.ble d1 (w1 / 2)) || (Nat.ble (w0 / 2) d0 && Nat.ble (w1 / 2) d1)) &&
  ((Nat.ble a0 u0 && Nat.ble a1 u1) || (Nat.ble u0 a0 && Nat.ble u1 a1)) &&
  ((Nat.ble b0 u0 && Nat.ble b1 u1) || (Nat.ble u0 b0 && Nat.ble u1 b1))

private def sumRangeDirect (f : ℕ → ℕ) (q0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeDirect f q0 n + f (q0 + n)
private theorem sumRangeDirect_eq (f : ℕ → ℕ) (q0 n : ℕ) :
    sumRangeDirect f q0 n = ∑ k ∈ range n, f (q0 + k) := by
  induction n with
  | zero => simp [sumRangeDirect]
  | succ n ih => rw [sumRangeDirect, ih, sum_range_succ]
private theorem affine_le {c0 c1 d0 d1 : ℤ} {len k : ℕ} (hk : k < len)
    (h0 : c0 ≤ d0) (h1 : c0 + c1 * (len - 1 : ℕ) ≤ d0 + d1 * (len - 1 : ℕ)) :
    c0 + c1 * k ≤ d0 + d1 * k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · simpa using h0
  · have hpos : (0 : ℤ) < (len - 1 : ℕ) := by omega
    have hrem : (0 : ℤ) ≤ ((len - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith
private theorem affine_max {f g : ℕ → ℕ} {f0 f1 g0 g1 : ℤ} {len : ℕ} (hlen : 1 ≤ len)
    (hf : ∀ k < len, (f k : ℤ) = f0 + f1 * k) (hg : ∀ k < len, (g k : ℤ) = g0 + g1 * k)
    (hbr : (f 0 ≤ g 0 ∧ f (len - 1) ≤ g (len - 1)) ∨ (g 0 ≤ f 0 ∧ g (len - 1) ≤ f (len - 1))) :
    ∃ c0 c1 : ℤ, ∀ k < len, ((max (f k) (g k) : ℕ) : ℤ) = c0 + c1 * k := by
  have hf0 := hf 0 (by omega); have hf1 := hf (len - 1) (by omega)
  have hg0 := hg 0 (by omega); have hg1 := hg (len - 1) (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hf0 hg0
  rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨g0, g1, fun k hk => ?_⟩
    have hle := affine_le hk (show f0 ≤ g0 by omega) (show f0 + f1 * (len - 1 : ℕ) ≤ g0 + g1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [max_eq_right (by omega : f k ≤ g k)]; exact hgk
  · refine ⟨f0, f1, fun k hk => ?_⟩
    have hle := affine_le hk (show g0 ≤ f0 by omega) (show g0 + g1 * (len - 1 : ℕ) ≤ f0 + f1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [max_eq_left (by omega : g k ≤ f k)]; exact hfk
private theorem affine_sub {f g : ℕ → ℕ} {f0 f1 g0 g1 : ℤ} {len : ℕ} (hlen : 1 ≤ len)
    (hf : ∀ k < len, (f k : ℤ) = f0 + f1 * k) (hg : ∀ k < len, (g k : ℤ) = g0 + g1 * k)
    (hbr : (g 0 ≤ f 0 ∧ g (len - 1) ≤ f (len - 1)) ∨ (f 0 ≤ g 0 ∧ f (len - 1) ≤ g (len - 1))) :
    ∃ c0 c1 : ℤ, ∀ k < len, ((f k - g k : ℕ) : ℤ) = c0 + c1 * k := by
  have hf0 := hf 0 (by omega); have hf1 := hf (len - 1) (by omega)
  have hg0 := hg 0 (by omega); have hg1 := hg (len - 1) (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hf0 hg0
  rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨f0 - g0, f1 - g1, fun k hk => ?_⟩
    have hle := affine_le hk (show g0 ≤ f0 by omega) (show g0 + g1 * (len - 1 : ℕ) ≤ f0 + f1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [Nat.cast_sub (by omega : g k ≤ f k), hfk, hgk]; ring
  · refine ⟨0, 0, fun k hk => ?_⟩
    have hle := affine_le hk (show f0 ≤ g0 by omega) (show f0 + f1 * (len - 1 : ℕ) ≤ g0 + g1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [Nat.sub_eq_zero_of_le (by omega : f k ≤ g k)]; simp

private theorem segOk_poly {D W A B a b r q0 len : ℕ} (hok : segOk D W A B a b r q0 len = true) :
    ∃ a0 a1 u0 u1 b0 b1 v0 v1 A0 a16 B0 b16 : ℤ,
      ∀ k < len, segTermZ D W A B a b r (q0 + k) =
        (quadZ (a0 + a1 * k) 1 (u0 + u1 * k) - quadZ (b0 + b1 * k) 4 (v0 + v1 * k)) *
        (A0 - a16 * k) * (B0 - b16 * k) := by
  unfold segOk at hok; dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hD1⟩, hW1⟩, hA1⟩, hB1⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩ := hok
  have hlen1 : 1 ≤ len := by omega
  have hq1 : q0 + (len - 1) = q0 + len - 1 := by omega
  let dF (k : ℕ) := D - 5 * (16 * (q0 + k) + r)
  let wF (k : ℕ) := W - (16 * (q0 + k) + r)
  let aF (k : ℕ) := wF k + 4 - dF k
  let TF (k : ℕ) := (dF k + 4 * wF k + 1) / 4
  let tF (k : ℕ) := TF k / 4 + 1
  let bF (k : ℕ) := max (aF k) (tF k)
  let UF (k : ℕ) := min (dF k) (wF k / 2) + 1
  have hd : ∀ k < len, dF k = dF 0 - 80 * k ∧ 80 * k ≤ dF 0 := fun k hk => by
    dsimp only [dF]; clear hf1 hf2 hf3 hf4 hf5 hW1 hA1 hB1; omega
  have hw : ∀ k < len, wF k = wF 0 - 16 * k ∧ 16 * k ≤ wF 0 := fun k hk => by
    dsimp only [wF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hA1 hB1; omega
  have hT : ∀ k < len, TF k = TF 0 - 36 * k ∧ 36 * k ≤ TF 0 := fun k hk => by
    have := hd k hk; have := hw k hk; dsimp only [TF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1 hB1; omega
  have hA : ∀ k < len, ((A - a * (16 * (q0 + k) + r) : ℕ) : ℤ) = ((A - a * (16 * q0 + r) : ℕ) : ℤ) - (16 * a : ℤ) * k := by
    intro k hk; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hB1
    have hle : a * (16 * (q0 + k) + r) ≤ A := le_trans (Nat.mul_le_mul_left a (by omega)) hA1
    have hle0 : a * (16 * q0 + r) ≤ A := le_trans (Nat.mul_le_mul_left a (by omega)) hA1
    have hsub : a * (16 * (q0 + k) + r) = a * (16 * q0 + r) + 16 * a * k := by ring
    rw [hsub, Nat.cast_sub (hsub ▸ hle), Nat.cast_sub hle0]; push_cast; ring
  have hB : ∀ k < len, ((B - b * (16 * (q0 + k) + r) : ℕ) : ℤ) = ((B - b * (16 * q0 + r) : ℕ) : ℤ) - (16 * b : ℤ) * k := by
    intro k hk; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1
    have hle : b * (16 * (q0 + k) + r) ≤ B := le_trans (Nat.mul_le_mul_left b (by omega)) hB1
    have hle0 : b * (16 * q0 + r) ≤ B := le_trans (Nat.mul_le_mul_left b (by omega)) hB1
    have hsub : b * (16 * (q0 + k) + r) = b * (16 * q0 + r) + 16 * b * k := by ring
    rw [hsub, Nat.cast_sub (hsub ▸ hle), Nat.cast_sub hle0]; push_cast; ring
  have ha_aff : ∃ a0' a1' : ℤ, ∀ k < len, (aF k : ℤ) = a0' + a1' * k := by
    clear hf2 hf3 hf4 hf5 hA1 hB1
    rcases hf1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 0, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [aF, dF, wF] at *; omega
    · refine ⟨((wF 0 + 4 - dF 0 : ℕ) : ℤ), 64, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [aF, dF, wF] at *; omega
  obtain ⟨a0', a1', ha_aff⟩ := ha_aff
  have ht_aff : ∀ k < len, (tF k : ℤ) = (tF 0 : ℤ) + (-9) * k := fun k hk => by
    have := hT k hk; dsimp only [tF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1 hB1; omega
  have hb_br : (aF 0 ≤ tF 0 ∧ aF (len - 1) ≤ tF (len - 1)) ∨ (tF 0 ≤ aF 0 ∧ tF (len - 1) ≤ aF (len - 1)) := by
    dsimp only [aF, tF, TF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf2
  obtain ⟨b0', b1', hb_aff⟩ := affine_max hlen1 ha_aff ht_aff hb_br
  have hU_aff : ∃ U0' U1' : ℤ, ∀ k < len, (UF k : ℤ) = U0' + U1' * k := by
    clear hf1 hf2 hf4 hf5 hA1 hB1
    rcases hf3 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨((dF 0 + 1 : ℕ) : ℤ), -80, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [UF, dF, wF] at *; omega
    · refine ⟨((wF 0 / 2 + 1 : ℕ) : ℤ), -8, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [UF, dF, wF] at *; omega
  obtain ⟨U0', U1', hU_aff⟩ := hU_aff
  have hUa_br : (aF 0 ≤ UF 0 ∧ aF (len - 1) ≤ UF (len - 1)) ∨ (UF 0 ≤ aF 0 ∧ UF (len - 1) ≤ aF (len - 1)) := by
    dsimp only [aF, UF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf4
  obtain ⟨u0', u1', hUa_aff⟩ := affine_sub hlen1 hU_aff ha_aff hUa_br
  have hUb_br : (bF 0 ≤ UF 0 ∧ bF (len - 1) ≤ UF (len - 1)) ∨ (UF 0 ≤ bF 0 ∧ UF (len - 1) ≤ bF (len - 1)) := by
    dsimp only [bF, aF, tF, TF, UF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf5
  obtain ⟨v0', v1', hUb_aff⟩ := affine_sub hlen1 hU_aff hb_aff hUb_br
  refine ⟨a0', a1', u0', u1', 4 * b0' - (TF 0 : ℤ), 4 * b1' + 36, v0', v1',
    ((A - a * (16 * q0 + r) : ℕ) : ℤ), 16 * a, ((B - b * (16 * q0 + r) : ℕ) : ℤ), 16 * b, fun k hk => ?_⟩
  unfold segTermZ lowerZ
  change ((quad (aF k) 1 (UF k - aF k) : ℤ) - (quad (4 * bF k - TF k) 4 (UF k - bF k) : ℤ)) *
      ((A - a * (16 * (q0 + k) + r) : ℕ) : ℤ) * ((B - b * (16 * (q0 + k) + r) : ℕ) : ℤ) = _
  simp only [quad_coe]
  rw [ha_aff k hk, hUa_aff k hk, hUb_aff k hk, hA k hk, hB k hk]
  have h4b : ((4 * bF k - TF k : ℕ) : ℤ) = 4 * b0' - (TF 0 : ℤ) + (4 * b1' + 36) * k := by
    have hbk := hb_aff k hk; have hTk := hT k hk
    have hge : TF k ≤ 4 * bF k := by dsimp only [bF, tF]; omega
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, hbk, hTk.1, Nat.cast_sub hTk.2]
    push_cast; ring
  rw [h4b]; push_cast; ring

private def sumSeg (D W A B a b r q0 len : ℕ) : ℕ :=
  if segOk D W A B a b r q0 len then
    (newton6 (fun k => segTermZ D W A B a b r (q0 + k)) len).toNat
  else sumRangeDirect (segTerm D W A B a b r) q0 len

private theorem sumSeg_le (D W A B a b r q0 len : ℕ) :
    sumSeg D W A B a b r q0 len ≤ ∑ k ∈ range len, segTerm D W A B a b r (q0 + k) := by
  unfold sumSeg
  split
  · rename_i hok
    obtain ⟨a0, a1, u0, u1, b0, b1, v0, v1, A0, a16, B0, b16, hpoly⟩ := segOk_poly hok
    let g : ℕ → ℤ := fun t =>
      (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) *
      (A0 - a16 * t) * (B0 - b16 * t)
    have hlen : 6 ≤ len := by
      unfold segOk at hok; dsimp only at hok; simp only [Bool.and_eq_true, Nat.ble_eq] at hok; exact hok.1.1.1.1.1.1.1.1.1
    have hfn : newton6 (fun k => segTermZ D W A B a b r (q0 + k)) len = newton6 g len := by
      unfold newton6
      simp only [strictZ_eq, strictN_eq, hpoly 0 (by omega), hpoly 1 (by omega),
        hpoly 2 (by omega), hpoly 3 (by omega), hpoly 4 (by omega), hpoly 5 (by omega), g]
    have hsum : ∑ k ∈ range len, g k ≤ (∑ k ∈ range len, segTerm D W A B a b r (q0 + k) : ℕ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun k hk => by dsimp only [g]; rw [← hpoly k (mem_range.mp hk)]; exact segTermZ_le ..
    rw [hfn, newton6_eq, ← sum_newton 6 g len (fun k _ => diff6_poly a0 a1 u0 u1 b0 b1 v0 v1 A0 a16 B0 b16 k)]
    exact Int.toNat_le.mpr hsum
  · exact (sumRangeDirect_eq _ _ _).le

private def insBp (m x : ℕ) : List ℕ → List ℕ
  | [] => [min x m]
  | y :: ys =>
    let x' := min x m
    if x' < y then x' :: y :: ys
    else if x' == y then y :: ys
    else y :: insBp m x' ys

private def walkBps (D W A B a b r m : ℕ) : ℕ → List ℕ → ℕ
  | cur, [] => if cur < m then sumSeg D W A B a b r cur (m - cur) else 0
  | cur, bp :: rest =>
    if cur < bp ∧ bp ≤ m then
      sumSeg D W A B a b r cur (bp - cur) + walkBps D W A B a b r m bp rest
    else walkBps D W A B a b r m cur rest

private theorem walkBps_le (D W A B a b r m : ℕ) :
    ∀ (bps : List ℕ) (cur : ℕ), cur ≤ m →
      walkBps D W A B a b r m cur bps ≤ ∑ q ∈ Ico cur m, segTerm D W A B a b r q
  | [], cur, hcur => by
    unfold walkBps
    split
    · rename_i hlt; rw [sum_Ico_eq_sum_range]; exact sumSeg_le ..
    · exact Nat.zero_le _
  | bp :: rest, cur, hcur => by
    unfold walkBps
    split
    · rename_i hbp
      rw [← sum_Ico_consecutive _ (by omega : cur ≤ bp) hbp.2, sum_Ico_eq_sum_range]
      exact Nat.add_le_add (sumSeg_le ..) (walkBps_le D W A B a b r m rest bp hbp.2)
    · exact walkBps_le D W A B a b r m rest cur hcur

-- Binary search first index q ∈ [0, m) where lower (D - 5*(16*q+r)) (W - (16*q+r)) = 0 (at most 14 steps!)
private def findZero (D W r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      let i := 16 * mid + r
      if 0 < lower (D - 5 * i) (W - i) then findZero D W r fuel (mid + 1) hi
      else findZero D W r fuel lo mid

private def makeBps (D W A B a b m r : ℕ) : List ℕ :=
  let d0 := D - 5 * r; let w0 := W - r; let A0 := A - a * r; let B0 := B - b * r
  let T0 := (d0 + 4 * w0 + 1) / 4
  let zq := findZero D W r 16 0 m
  let bps := [min zq m]
  let bps := insBp m (d0 / 80 + 1) bps
  let bps := insBp m (w0 / 16 + 1) bps
  let bps := if a = 0 then bps else insBp m (A0 / (16 * a) + 1) bps
  let bps := if b = 0 then bps else insBp m (B0 / (16 * b) + 1) bps
  let bps := if w0 + 4 ≤ d0 then insBp m ((d0 - (w0 + 4)) / 64 + 1) bps else bps
  let bps := if w0 / 2 ≤ d0 then insBp m ((d0 - w0 / 2) / 72 + 1) bps else bps
  let bps := if w0 + 3 ≤ d0 + T0 / 4 then insBp m ((d0 + T0 / 4 - (w0 + 3)) / 73 + 1) bps else bps
  let bps := if w0 + 3 ≤ 2 * d0 then insBp m ((2 * d0 - (w0 + 3)) / 144 + 1) bps else bps
  let bps := if w0 + 3 ≤ d0 + w0 / 2 then insBp m ((d0 + w0 / 2 - (w0 + 3)) / 72 + 1) bps else bps
  let bps := if T0 / 4 ≤ d0 then insBp m ((d0 - T0 / 4) / 71 + 1) bps else bps
  if w0 / 2 ≤ T0 / 4 then insBp m (T0 / 4 - w0 / 2 + 1) bps else bps

-- Note: we only need walkBps up to min zq m (since terms >= zq are 0, and walkBps up to stop <= m is <= sum over range m!)
private def sumRes (D W A B a b n r : ℕ) : ℕ :=
  let m := (n + 15 - r) / 16
  if m = 0 then 0
  else
    let zq := min (findZero D W r 16 0 m) m
    walkBps D W A B a b r zq 0 (makeBps D W A B a b zq r)

private theorem sumRes_le (D W A B a b n r : ℕ) :
    sumRes D W A B a b n r ≤ ∑ q ∈ range ((n + 15 - r) / 16), segTerm D W A B a b r q := by
  unfold sumRes
  by_cases hm : (n + 15 - r) / 16 = 0
  · rw [if_pos hm]; exact Nat.zero_le _
  · rw [if_neg hm]
    refine le_trans (walkBps_le _ _ _ _ _ _ _ _ _ 0 (Nat.zero_le _)) ?_
    rw [Nat.Ico_zero_eq_range]
    exact sum_le_sum_of_subset (range_mono (min_le_right _ _))

private theorem sum_mod16 (f : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ range 16, ∑ q ∈ range ((n + 15 - r) / 16), f (16 * q + r) = ∑ i ∈ range n, f i := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    apply sum_eq_zero; intro r hr; rw [mem_range] at hr
    rw [show (0 + 15 - r) / 16 = 0 by omega]; simp
  | succ n ih =>
    rw [sum_range_succ (n := n), ← ih]
    set r0 := n % 16
    have hr0 : r0 ∈ range 16 := mem_range.mpr (Nat.mod_lt n (by decide))
    rw [← add_sum_erase _ _ hr0, ← add_sum_erase _ _ hr0]
    have hother : ∑ x ∈ (range 16).erase r0, ∑ q ∈ range ((n + 1 + 15 - x) / 16), f (16 * q + x) =
        ∑ x ∈ (range 16).erase r0, ∑ q ∈ range ((n + 15 - x) / 16), f (16 * q + x) := by
      apply sum_congr rfl; intro x hx
      have hne : x ≠ r0 := (mem_erase.mp hx).1
      have hlt : x < 16 := mem_range.mp (mem_erase.mp hx).2
      rw [show (n + 1 + 15 - x) / 16 = (n + 15 - x) / 16 by omega]
    rw [hother]
    have hstep : (n + 1 + 15 - r0) / 16 = (n + 15 - r0) / 16 + 1 := by omega
    have hval : 16 * ((n + 15 - r0) / 16) + r0 = n := by omega
    rw [hstep, sum_range_succ, hval]; omega

private def sumResLoop (D W A B a b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sumResLoop D W A B a b n r + sumRes D W A B a b n r

private theorem sumResLoop_le (D W A B a b n k : ℕ) :
    sumResLoop D W A B a b n k ≤ ∑ r ∈ range k, ∑ q ∈ range ((n + 15 - r) / 16), segTerm D W A B a b r q := by
  induction k with
  | zero => simp [sumResLoop]
  | succ k ih => rw [sumResLoop, sum_range_succ]; exact Nat.add_le_add ih (sumRes_le ..)

def fastTally (D W A B a b n : ℕ) : ℕ := sumResLoop D W A B a b n 16

theorem fastTally_le_sum (D W A B a b n : ℕ) :
    fastTally D W A B a b n ≤ ∑ i ∈ range n, lower (D - 5 * i) (W - i) * (A - a * i) * (B - b * i) := by
  rw [← sum_mod16]
  exact sumResLoop_le D W A B a b n 16
end FastTallyW

def tally(D W A B a b n:ℕ):ℕ:=
 fastTally D W A B a b n
theorem tally_le{D W A B a b ahi bhi n:ℕ}(ha:a≤ahi)(hb:b≤bhi)(hb₀:0<b):
  tally D W A B ahi bhi n ≤
   3*saving ⟨5,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)):=by
 let f (i:ℕ):=lower (D-5*i) (W-i)*(A-ahi*i)*(B-bhi*i)
 have he: ∑i∈range (min n ((B-1)/b+1)),f i= ∑i∈range n,f i:=by
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hno
  simp only[mem_range] at hi hno
  have hlt:B-1< i*b:=(Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
  have:=Nat.mul_le_mul_right i hb
  rw[mul_comm i b] at hlt
  simp only[f,show B-bhi*i=0 by omega,mul_zero]
 refine (fastTally_le_sum ..).trans ?_
 rw[←he,saving,mul_sum]
 apply sum_le_sum
 intro i _
 refine le_trans ?_ (lower_discount ⟨5,1,a,b,A,B,D,W⟩ i)
 simp only[f,Tray.depth,Tray.room,one_mul]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)
end SecantCost
end
section
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:Tray}
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
theorem Table.wide{τ₀:ℕ}{b:ℕ→ℕ→ℚ}(tab:Table q i τ₀ 1 cut p7000 M R₀ μ b)(hlarge:q.capW<τ₀)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  WidePricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j (limit q i) (m j)
  (hj.trans hk) le_rfl (by
   have hlim:limit q i≤q.capW:=by unfold limit Tray.room;omega
   rw[one_mul,Nat.mul_succ]
   omega)
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold PriceAt at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.room i:=by unfold limit at hk;omega
 let row:WideRow q i τ t c (n+1) p7000 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>factorial_ne
   (by unfold Tray.room at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold WideRow.pay wideCharge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact course_le hn' h (hh j hj').1 (hh j hj').2.1
 exact course_nn hn' _ _ _
end
end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def Orthogonal(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   3≤degreeOf 0 den
def Orthogonal4(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   4≤degreeOf 0 den
theorem bound(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,WOrd (jetWeights τ t c) (point g s z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀ < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨G,law,Hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 let ok (z:K):=Smooth F (jetH H) (botH H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=nonsmooth_price hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law light (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤2900*p7000*planeB F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (jetH H) (botH H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 obtain⟨L,T,den,num,gdata,hden⟩:=Hg
 exact total_orthogonal (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l gdata hx hy hden
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>seeds_eq g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end
section
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem count_subset(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*(bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀) <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound hor l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
end Iris71.Geo.Radial.Quintic.Wide
end
namespace Iris71.Geo.Radial.Quintic.Wide
variable{q:Tray}{τ t c cut p I₀ R₀:ℕ}
lemma surplus{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(spending q τ t c cut p I₀ R₀ b:ℤ) <
   6*1024^2*R+36*6*1024^2*c*saving q I₀):
  36*(bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m)) -
   (c:ℚ)*saving q I₀)<(R:ℚ):=by
 have hh:36*(spending q τ t c cut p I₀ R₀ b:ℚ) <
   6*1024^2*(R:ℚ)+36*6*1024^2*c*saving q I₀:=by exact_mod_cast h
 rw[spending_eq] at hh
 linarith only[hh]
end Iris71.Geo.Radial.Quintic.Wide
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+2900*p7000*q.b≤fee*0x5af3107a4000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀
 fringe:c₀=1∧q.capW<τ₀
theorem subset_of_receipt(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*0x5af3107a4000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 have w:=rc.fringe
 have tab:=of_cells (τ:=τ₀) (c:=1) rc.low rc.high rc.tag rc.budget (rc.active i hi')
   rc.steps (by decide) (by rw[w.1]) hμ hprice' (b i) (rc.cover i hi')
 exact tab.wide w.2 hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.wideReceipt(ok:a.Audit 0 a.stop v)(hv:v<reject)(fit:a.Within q τ c I₀ fee)
  (hwide:a.c=1∧a.W<a.τ)
  (hs:36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀):
  ∃b,Wide.Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_,hwide.1,?_⟩
 swap
 · rw[fit.matchesTray.room];exact hwide.2
 have hh:spending q τ (2*h) c a.cut p7000 I₀ a.length b≤a.totalSix q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Page
end
namespace Iris71.Geo.Radial.Quintic.Wide
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ
 base:ℕ
 rebate:ℕ
namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47226+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.base+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.rebate)+6*y*p7000*r.V)
def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.base=3*(r.lo-r.save)∧r.p.τ=47226+r.lo-2*r.simple ∧
 0<r.base∧r.base≤3*r.p.τ∧2*r.lo≤r.base ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*0x5af3107a4000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5547∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178295+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (981:ℕ):ℕ)∧0<r.margin r.p.top∧(981:ℕ)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance
structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
 wide:r.p.c=1∧r.p.W<r.p.τ
 paid:3*r.rebate≤SecantCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop
variable{r:Book}{a b h m:ℕ}
theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring
theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(981:ℕ)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (981:ℕ):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (981:ℕ):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (981:ℕ):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (981:ℕ):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]
end Book
end Iris71.Geo.Radial.Quintic.Wide
namespace Iris71.Geo.Radial.Quintic.Wide.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(981:ℕ)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.base+3*(h-r.lo) ∧
  tangent h m*r.base≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.base+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.base hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,by rw[ok.wide.1];decide,
  (by omega),le_trans (Nat.mul_le_mul_left _ (show r.p.c≤r.base from by rw[ok.wide.1];omega)) hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
    36*6*1024^2*r.breadth h*saving (r.panel a b) (r.rail b):=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.base+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 have hb:0<b:=lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
 have hsav:3*r.rebate≤3*saving (r.panel a b) (r.rail b):=
  ok.paid.trans (SecantCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
 have hsav':(r.rebate:ℤ)≤ saving (r.panel a b) (r.rail b):=by omega
 have hsav'':=mul_le_mul_of_nonneg_left hsav' (show(0:ℤ)≤r.breadth h by omega)
 have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
 rw[h₂] at hsav'' ⊢
 linarith only[hh,hx,hs,hsav'']
theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.wideReceipt hv (within ok w) ok.wide (cash ok w)
end
end Iris71.Geo.Radial.Quintic.Wide.Book
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 1 16
def Lane(l t s k:ℕ)(peak:Bool):Prop:=
 Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
 Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
 Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
 Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000
theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 rw[if_neg (show ¬ 80<b by omega)]
 exact c a b ha ha' hb hb'
theorem Lane.find{peak:Bool}(u:Lane l t s k peak){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Quintic.Catalog.charge peak a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'
end Iris71.Geo.Radial.Quintic.Wide.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{book:Book}{m:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem Book.label_bound(hor:Orthogonal4 F H)(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*0x5af3107a4000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(hor:Orthogonal4 F H)(u:Lane l t j k peak)(cutoff:(981:ℕ)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge peak (planeA F) (planeB F)*0x5af3107a4000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
