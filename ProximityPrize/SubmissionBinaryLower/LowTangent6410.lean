import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TangentPrice

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500
set_option Elab.async false

abbrev multiplicity : ℕ := 20000
abbrev spatial : ℕ := 29630919999
abbrev ordinate : ℕ := 28258
abbrev seed (q : ℕ) : ℕ := 600000000*q
abbrev coeffCap (q : ℕ) : ℕ := 45*q

private theorem affine_sum (n : ℕ) (A B C D : ℤ) :
    6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j<n,B*j≤A) (hD : ∀ j<n,D*j≤C) :
    6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D := by
  have eq : ((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
      ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
  rw [eq,affine_sum]

def cols (q : ℕ) : ℕ :=
  ∑ j∈Finset.range (ordinate+1),(spatial-1048575*j+1)*(seed q-q*j+1)

def ordinaryCost (m q T : ℕ) : ℕ :=
  ∑ j : Fin m,(m-j.val)*(T-q*j.val+1)

def markedCost (m T : ℕ) : ℕ :=
  ∑ j : Fin m,(j.val+1)*(T+1)

def multiplierGain (m r T H : ℕ) : ℕ :=
  ∑ k : Fin m,if r*(m-k.val)≤k.val then
    (k.val-r*(m-k.val)+1)*(T-H*(m-k.val)+1) else 0

private theorem price_columns (q : ℕ) (hq : q=1 ∨ q=2) :
    (cols q:ℤ)=
      if q=1 then 251200545982988331464350 else 502401091547302514438025 := by
  unfold cols
  have h := sum6 (ordinate+1) (spatial+1) 1048575 (seed q+1) q
    (by intro j hj; change j<28259 at hj; change 1048575*j≤29630920000; omega)
    (by intro j hj; have e := Nat.mul_le_mul_left q (show j≤600000000 by change j<28259 at hj; omega)
        ; simpa [seed,mul_comm] using e.trans (Nat.le_add_right _ 1))
  have eq (j : ℕ) (hj : j∈Finset.range (ordinate+1)) :
      (spatial+1-1048575*j)*(seed q+1-q*j)=
        (spatial-1048575*j+1)*(seed q-q*j+1) := by
    have je := Finset.mem_range.mp hj
    have t : q*j≤seed q := by
      simpa [seed,mul_comm] using Nat.mul_le_mul_left q (show j≤600000000 by change j<28259 at je; omega)
    have w : 1048575*j≤spatial := by change j<28259 at je; change 1048575*j≤29630919999; omega
    have a : spatial+1-1048575*j=spatial-1048575*j+1 := by omega
    have b : seed q+1-q*j=seed q-q*j+1 := by omega
    rw [a,b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j∈Finset.range (ordinate+1),(spatial-1048575*j+1)*(seed q-q*j+1)):ℤ)=v at h ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,spatial,ordinate] at h ⊢ <;> omega

private theorem price_ordinary (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryCost multiplicity q (seed q):ℤ)=
      if q=1 then 120004666866680000 else 240009333533350000 := by
  unfold ordinaryCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (multiplicity-j)*(seed q-q*j+1)) multiplicity]
  have qcap (j : ℕ) (hj : j<multiplicity) : q*j≤seed q := by
    simpa [seed,mul_comm] using Nat.mul_le_mul_left q (show j≤600000000 by change j<20000 at hj; omega)
  have h := sum6 multiplicity multiplicity 1 (seed q+1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; exact (qcap j hj).trans (Nat.le_add_right _ 1))
  simp only [one_mul] at h
  have eq (j : ℕ) (hj : j∈Finset.range multiplicity) :
      (multiplicity-j)*(seed q+1-q*j)=(multiplicity-j)*(seed q-q*j+1) := by
    have e := qcap j (Finset.mem_range.mp hj)
    have b : seed q+1-q*j=seed q-q*j+1 := by omega
    rw [b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j∈Finset.range multiplicity,(multiplicity-j)*(seed q-q*j+1)):ℤ)=v at h ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,multiplicity] at h ⊢ <;> omega

private theorem price_marked (q : ℕ) (hq : q=1 ∨ q=2) :
    (markedCost multiplicity (seed q):ℤ)=
      if q=1 then 120006000200010000 else 240012000200010000 := by
  unfold markedCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j+1)*(seed q+1)) multiplicity,
    ←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_range_id]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rcases hq with rfl|rfl <;> norm_num [seed,multiplicity]

private theorem price_gain_1 (q : ℕ) (hq : q=1 ∨ q=2) :
    (multiplierGain multiplicity 1 (seed q) (coeffCap q):ℤ)=
      if q=1 then 59984997849925000 else 119969995599850000 := by
  let term (k : ℕ) := if 1*(multiplicity-k)≤k then
    (k-1*(multiplicity-k)+1)*(seed q-coeffCap q*(multiplicity-k)+1) else 0
  change (↑(∑ k : Fin multiplicity,term k.val):ℤ)=_
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k∈Finset.range multiplicity,term k)=
    (∑ k∈Finset.range 10000,term k)+∑ j∈Finset.range 10000,term (10000+j) :=
    Finset.sum_range_add term 10000 10000
  rw [split]
  have low : (∑ k∈Finset.range 10000,term k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬1*(20000-k)≤k; omega)]
  rw [low,zero_add,Nat.cast_sum]
  have sumRewrite :
      (∑ j∈Finset.range 10000,
        (↑(if 1*(multiplicity-(10000+j))≤10000+j then
          (10000+j-1*(multiplicity-(10000+j))+1)*(seed q-coeffCap q*(multiplicity-(10000+j))+1)
           else 0):ℤ))=
      ∑ j∈Finset.range 10000,(1-(-2:ℤ)*j)*
        (((seed q:ℤ)+1-(coeffCap q:ℤ)*10000)-(-(coeffCap q:ℤ))*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 1*(multiplicity-(10000+j))≤10000+j := by change 1*(20000-(10000+j))≤10000+j; omega
    have v : 10000+j-1*(multiplicity-(10000+j))+1=1+2*j := by
      change 10000+j-1*(20000-(10000+j))+1=_
      omega
    have cap : coeffCap q*(multiplicity-(10000+j))≤seed q := by
      have b := Nat.mul_le_mul_left q (show 45*(multiplicity-(10000+j))≤600000000 by
        change 45*(20000-(10000+j))≤600000000
        omega)
      rw [←Nat.mul_assoc,mul_comm q 45,mul_comm q 600000000] at b
      exact b
    have width : multiplicity-(10000+j)=10000-j := by change 20000-(10000+j)=_; omega
    have hc : (↑(seed q-coeffCap q*(multiplicity-(10000+j))+1):ℤ)=
        ((seed q:ℤ)+1-(coeffCap q:ℤ)*10000)-(-(coeffCap q:ℤ))*j := by
      rw [Nat.cast_add,Nat.cast_sub cap,width]
      simp only [Nat.cast_mul,Nat.cast_sub (show j≤10000 by omega),Nat.cast_one]
      ring
    rw [if_pos e,v,Nat.cast_mul,hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 10000 1 (-2) ((seed q:ℤ)+1-(coeffCap q:ℤ)*10000) (-(coeffCap q:ℤ))
  generalize (∑ j∈Finset.range 10000,(1-(-2:ℤ)*j)*
    (((seed q:ℤ)+1-(coeffCap q:ℤ)*10000)-(-(coeffCap q:ℤ))*j))=v at e ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,coeffCap] at e ⊢ <;> omega

private theorem price_gain_3 (q : ℕ) (hq : q=1 ∨ q=2) :
    (multiplierGain multiplicity 3 (seed q) (coeffCap q):ℤ)=
      if q=1 then 29993249487532500 else 59986498925070000 := by
  let term (k : ℕ) := if 3*(multiplicity-k)≤k then
    (k-3*(multiplicity-k)+1)*(seed q-coeffCap q*(multiplicity-k)+1) else 0
  change (↑(∑ k : Fin multiplicity,term k.val):ℤ)=_
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k∈Finset.range multiplicity,term k)=
    (∑ k∈Finset.range 15000,term k)+∑ j∈Finset.range 5000,term (15000+j) :=
    Finset.sum_range_add term 15000 5000
  rw [split]
  have low : (∑ k∈Finset.range 15000,term k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬3*(20000-k)≤k; omega)]
  rw [low,zero_add,Nat.cast_sum]
  have sumRewrite :
      (∑ j∈Finset.range 5000,
        (↑(if 3*(multiplicity-(15000+j))≤15000+j then
          (15000+j-3*(multiplicity-(15000+j))+1)*(seed q-coeffCap q*(multiplicity-(15000+j))+1)
           else 0):ℤ))=
      ∑ j∈Finset.range 5000,(1-(-4:ℤ)*j)*
        (((seed q:ℤ)+1-(coeffCap q:ℤ)*5000)-(-(coeffCap q:ℤ))*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 3*(multiplicity-(15000+j))≤15000+j := by change 3*(20000-(15000+j))≤15000+j; omega
    have v : 15000+j-3*(multiplicity-(15000+j))+1=1+4*j := by
      change 15000+j-3*(20000-(15000+j))+1=_
      omega
    have cap : coeffCap q*(multiplicity-(15000+j))≤seed q := by
      have b := Nat.mul_le_mul_left q (show 45*(multiplicity-(15000+j))≤600000000 by
        change 45*(20000-(15000+j))≤600000000
        omega)
      rw [←Nat.mul_assoc,mul_comm q 45,mul_comm q 600000000] at b
      exact b
    have width : multiplicity-(15000+j)=5000-j := by change 20000-(15000+j)=_; omega
    have hc : (↑(seed q-coeffCap q*(multiplicity-(15000+j))+1):ℤ)=
        ((seed q:ℤ)+1-(coeffCap q:ℤ)*5000)-(-(coeffCap q:ℤ))*j := by
      rw [Nat.cast_add,Nat.cast_sub cap,width]
      simp only [Nat.cast_mul,Nat.cast_sub (show j≤5000 by omega),Nat.cast_one]
      ring
    rw [if_pos e,v,Nat.cast_mul,hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 5000 1 (-4) ((seed q:ℤ)+1-(coeffCap q:ℤ)*5000) (-(coeffCap q:ℤ))
  generalize (∑ j∈Finset.range 5000,(1-(-4:ℤ)*j)*
    (((seed q:ℤ)+1-(coeffCap q:ℤ)*5000)-(-(coeffCap q:ℤ))*j))=v at e ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,coeffCap] at e ⊢ <;> omega

theorem mixed_price_surplus (q n₀ n₁ : ℕ) (hq : q=1 ∨ q=2)
    (size : n₀+n₁≤2097152) (charge : 46761≤6*n₀+3*n₁) :
    (2097152-(n₀+n₁))*ordinaryCost multiplicity q (seed q)+(n₀+n₁)*markedCost multiplicity (seed q) <
      cols q+
        n₀*multiplierGain multiplicity 1 (seed q) (coeffCap q)+
        n₁*multiplierGain multiplicity 3 (seed q) (coeffCap q) := by
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub size,Nat.cast_ofNat]
  rw [price_ordinary q hq,price_marked q hq,price_columns q hq,price_gain_1 q hq,price_gain_3 q hq]
  have ch : (46761:ℤ)≤6*(n₀:ℤ)+3*n₁ := by exact_mod_cast charge
  have zx : 0≤(n₀:ℤ) := by positivity
  have zy : 0≤(n₁:ℤ) := by positivity
  rcases hq with rfl|rfl <;> norm_num <;> linarith only [ch,zx,zy]

end ProximityPrize.SubmissionBinaryLower.B6410TangentPrice
