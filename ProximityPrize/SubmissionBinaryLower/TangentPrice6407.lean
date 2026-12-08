import ProximityPrize.SubmissionBinaryLower.TangentCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open B6407GradedTailSource
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500
set_option Elab.async false

abbrev mark : ℕ := 11850
abbrev multiplicity : ℕ := 5600
abbrev spatial : ℕ := 8300706399
abbrev ordinate : ℕ := 7916
abbrev seed (q : ℕ) : ℕ := 35000000*q
abbrev coeffCap (q : ℕ) : ℕ := 111*q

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


private theorem price_columns (q : ℕ) (hq : q=1 ∨ q=2) :
    (Fintype.card (Columns 1048575 q spatial (seed q) ordinate):ℤ)=
      if q=1 then 1149981324460585152900 else 2299962616062084969450 := by
  rw [column_count]
  have h := sum6 (ordinate+1) (spatial+1) 1048575 (seed q+1) q
    (by intro j hj; change j<7917 at hj; change 1048575*j≤8300706400; omega)
    (by intro j hj; have e := Nat.mul_le_mul_left q (show j≤35000000 by change j<7917 at hj; omega)
        ; simpa [seed,mul_comm] using e.trans (Nat.le_add_right _ 1))
  have eq (j : ℕ) (hj : j∈Finset.range (ordinate+1)) :
      (spatial+1-1048575*j)*(seed q+1-q*j)=
        (spatial-1048575*j+1)*(seed q-q*j+1) := by
    have je := Finset.mem_range.mp hj
    have t : q*j≤seed q := by
      simpa [seed,mul_comm] using Nat.mul_le_mul_left q (show j≤35000000 by change j<7917 at je; omega)
    have w : 1048575*j≤spatial := by change j<7917 at je; change 1048575*j≤8300706399; omega
    have a : spatial+1-1048575*j=spatial-1048575*j+1 := by omega
    have b : seed q+1-q*j=seed q-q*j+1 := by omega
    rw [a,b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j∈Finset.range (ordinate+1),(spatial-1048575*j+1)*(seed q-q*j+1)):ℤ)=v at h ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,spatial,ordinate] at h ⊢ <;> omega

private theorem price_ordinary (q : ℕ) (hq : q=1 ∨ q=2) :
    (ordinaryCost multiplicity q (seed q):ℤ)=
      if q=1 then 548868746350400 else 1097737477018000 := by
  unfold ordinaryCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (multiplicity-j)*(seed q-q*j+1)) multiplicity]
  have qcap (j : ℕ) (hj : j<multiplicity) : q*j≤seed q := by
    simpa [seed,mul_comm] using Nat.mul_le_mul_left q (show j≤35000000 by change j<5600 at hj; omega)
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
      if q=1 then 548898015682800 else 1097796015682800 := by
  unfold markedCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j+1)*(seed q+1)) multiplicity,
    ←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_range_id]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rcases hq with rfl|rfl <;> norm_num [seed,multiplicity]

private theorem price_gain (q : ℕ) (hq : q=1 ∨ q=2) :
    (multiplierGain multiplicity 5 (seed q) (coeffCap q):ℤ)=
      if q=1 then 91311052170960 else 182622101730453 := by
  let term (k : ℕ) := if 5*(multiplicity-k)≤k then
    (k-5*(multiplicity-k)+1)*(seed q-coeffCap q*(multiplicity-k)+1) else 0
  change (↑(∑ k : Fin multiplicity,term k.val):ℤ)=_
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k∈Finset.range multiplicity,term k)=
    (∑ k∈Finset.range 4667,term k)+∑ j∈Finset.range 933,term (4667+j) :=
    Finset.sum_range_add term 4667 933
  rw [split]
  have low : (∑ k∈Finset.range 4667,term k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬5*(5600-k)≤k; omega)]
  rw [low,zero_add,Nat.cast_sum]
  have sumRewrite :
      (∑ j∈Finset.range 933,
        (↑(if 5*(multiplicity-(4667+j))≤4667+j then
          (4667+j-5*(multiplicity-(4667+j))+1)*(seed q-coeffCap q*(multiplicity-(4667+j))+1)
           else 0):ℤ))=
      ∑ j∈Finset.range 933,(3-(-6:ℤ)*j)*
        (((seed q:ℤ)+1-(coeffCap q:ℤ)*933)-(-(coeffCap q:ℤ))*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 5*(multiplicity-(4667+j))≤4667+j := by change 5*(5600-(4667+j))≤4667+j; omega
    have v : 4667+j-5*(multiplicity-(4667+j))+1=3+6*j := by
      change 4667+j-5*(5600-(4667+j))+1=_
      omega
    have cap : coeffCap q*(multiplicity-(4667+j))≤seed q := by
      have b := Nat.mul_le_mul_left q (show 111*(multiplicity-(4667+j))≤35000000 by
        change 111*(5600-(4667+j))≤35000000
        omega)
      rw [←Nat.mul_assoc,mul_comm q 111,mul_comm q 35000000] at b
      exact b
    have width : multiplicity-(4667+j)=933-j := by change 5600-(4667+j)=_; omega
    have hc : (↑(seed q-coeffCap q*(multiplicity-(4667+j))+1):ℤ)=
        ((seed q:ℤ)+1-(coeffCap q:ℤ)*933)-(-(coeffCap q:ℤ))*j := by
      rw [Nat.cast_add,Nat.cast_sub cap,width]
      simp only [Nat.cast_mul,Nat.cast_sub (show j≤933 by omega),Nat.cast_one]
      ring
    rw [if_pos e,v,Nat.cast_mul,hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 933 3 (-6) ((seed q:ℤ)+1-(coeffCap q:ℤ)*933) (-(coeffCap q:ℤ))
  generalize (∑ j∈Finset.range 933,(3-(-6:ℤ)*j)*
    (((seed q:ℤ)+1-(coeffCap q:ℤ)*933)-(-(coeffCap q:ℤ))*j))=v at e ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,coeffCap] at e ⊢ <;> omega

private theorem price_gain_1 (q : ℕ) (hq : q=1 ∨ q=2) :
    (multiplierGain multiplicity 1 (seed q) (coeffCap q):ℤ)=
      if q=1 then 273587348668200 else 547174689496400 := by
  let term (k : ℕ) := if 1*(multiplicity-k)≤k then
    (k-1*(multiplicity-k)+1)*(seed q-coeffCap q*(multiplicity-k)+1) else 0
  change (↑(∑ k : Fin multiplicity,term k.val):ℤ)=_
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k∈Finset.range multiplicity,term k)=
    (∑ k∈Finset.range 2800,term k)+∑ j∈Finset.range 2800,term (2800+j) :=
    Finset.sum_range_add term 2800 2800
  rw [split]
  have low : (∑ k∈Finset.range 2800,term k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬1*(5600-k)≤k; omega)]
  rw [low,zero_add,Nat.cast_sum]
  have sumRewrite :
      (∑ j∈Finset.range 2800,
        (↑(if 1*(multiplicity-(2800+j))≤2800+j then
          (2800+j-1*(multiplicity-(2800+j))+1)*(seed q-coeffCap q*(multiplicity-(2800+j))+1)
           else 0):ℤ))=
      ∑ j∈Finset.range 2800,(1-(-2:ℤ)*j)*
        (((seed q:ℤ)+1-(coeffCap q:ℤ)*2800)-(-(coeffCap q:ℤ))*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 1*(multiplicity-(2800+j))≤2800+j := by change 1*(5600-(2800+j))≤2800+j; omega
    have v : 2800+j-1*(multiplicity-(2800+j))+1=1+2*j := by
      change 2800+j-1*(5600-(2800+j))+1=_
      omega
    have cap : coeffCap q*(multiplicity-(2800+j))≤seed q := by
      have b := Nat.mul_le_mul_left q (show 111*(multiplicity-(2800+j))≤35000000 by
        change 111*(5600-(2800+j))≤35000000
        omega)
      rw [←Nat.mul_assoc,mul_comm q 111,mul_comm q 35000000] at b
      exact b
    have width : multiplicity-(2800+j)=2800-j := by change 5600-(2800+j)=_; omega
    have hc : (↑(seed q-coeffCap q*(multiplicity-(2800+j))+1):ℤ)=
        ((seed q:ℤ)+1-(coeffCap q:ℤ)*2800)-(-(coeffCap q:ℤ))*j := by
      rw [Nat.cast_add,Nat.cast_sub cap,width]
      simp only [Nat.cast_mul,Nat.cast_sub (show j≤2800 by omega),Nat.cast_one]
      ring
    rw [if_pos e,v,Nat.cast_mul,hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 2800 1 (-2) ((seed q:ℤ)+1-(coeffCap q:ℤ)*2800) (-(coeffCap q:ℤ))
  generalize (∑ j∈Finset.range 2800,(1-(-2:ℤ)*j)*
    (((seed q:ℤ)+1-(coeffCap q:ℤ)*2800)-(-(coeffCap q:ℤ))*j))=v at e ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,coeffCap] at e ⊢ <;> omega

private theorem price_gain_3 (q : ℕ) (hq : q=1 ∨ q=2) :
    (multiplierGain multiplicity 3 (seed q) (coeffCap q):ℤ)=
      if q=1 then 136947839164500 else 273895674410400 := by
  let term (k : ℕ) := if 3*(multiplicity-k)≤k then
    (k-3*(multiplicity-k)+1)*(seed q-coeffCap q*(multiplicity-k)+1) else 0
  change (↑(∑ k : Fin multiplicity,term k.val):ℤ)=_
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k∈Finset.range multiplicity,term k)=
    (∑ k∈Finset.range 4200,term k)+∑ j∈Finset.range 1400,term (4200+j) :=
    Finset.sum_range_add term 4200 1400
  rw [split]
  have low : (∑ k∈Finset.range 4200,term k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬3*(5600-k)≤k; omega)]
  rw [low,zero_add,Nat.cast_sum]
  have sumRewrite :
      (∑ j∈Finset.range 1400,
        (↑(if 3*(multiplicity-(4200+j))≤4200+j then
          (4200+j-3*(multiplicity-(4200+j))+1)*(seed q-coeffCap q*(multiplicity-(4200+j))+1)
           else 0):ℤ))=
      ∑ j∈Finset.range 1400,(1-(-4:ℤ)*j)*
        (((seed q:ℤ)+1-(coeffCap q:ℤ)*1400)-(-(coeffCap q:ℤ))*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 3*(multiplicity-(4200+j))≤4200+j := by change 3*(5600-(4200+j))≤4200+j; omega
    have v : 4200+j-3*(multiplicity-(4200+j))+1=1+4*j := by
      change 4200+j-3*(5600-(4200+j))+1=_
      omega
    have cap : coeffCap q*(multiplicity-(4200+j))≤seed q := by
      have b := Nat.mul_le_mul_left q (show 111*(multiplicity-(4200+j))≤35000000 by
        change 111*(5600-(4200+j))≤35000000
        omega)
      rw [←Nat.mul_assoc,mul_comm q 111,mul_comm q 35000000] at b
      exact b
    have width : multiplicity-(4200+j)=1400-j := by change 5600-(4200+j)=_; omega
    have hc : (↑(seed q-coeffCap q*(multiplicity-(4200+j))+1):ℤ)=
        ((seed q:ℤ)+1-(coeffCap q:ℤ)*1400)-(-(coeffCap q:ℤ))*j := by
      rw [Nat.cast_add,Nat.cast_sub cap,width]
      simp only [Nat.cast_mul,Nat.cast_sub (show j≤1400 by omega),Nat.cast_one]
      ring
    rw [if_pos e,v,Nat.cast_mul,hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 1400 1 (-4) ((seed q:ℤ)+1-(coeffCap q:ℤ)*1400) (-(coeffCap q:ℤ))
  generalize (∑ j∈Finset.range 1400,(1-(-4:ℤ)*j)*
    (((seed q:ℤ)+1-(coeffCap q:ℤ)*1400)-(-(coeffCap q:ℤ))*j))=v at e ⊢
  rcases hq with rfl|rfl <;> norm_num [seed,coeffCap] at e ⊢ <;> omega

theorem mixed_price_surplus (q n₀ n₁ : ℕ) (hq : q=1 ∨ q=2)
    (size : n₀+n₁≤2097152) (charge : 23700≤6*n₀+3*n₁) :
    (2097152-(n₀+n₁))*ordinaryCost multiplicity q (seed q)+(n₀+n₁)*markedCost multiplicity (seed q) <
      Fintype.card (Columns 1048575 q spatial (seed q) ordinate)+
        n₀*multiplierGain multiplicity 1 (seed q) (coeffCap q)+
        n₁*multiplierGain multiplicity 3 (seed q) (coeffCap q) := by
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub size,Nat.cast_ofNat]
  rw [price_ordinary q hq,price_marked q hq,price_columns q hq,price_gain_1 q hq,price_gain_3 q hq]
  have ch : (23700:ℤ)≤6*(n₀:ℤ)+3*n₁ := by exact_mod_cast charge
  have zx : 0≤(n₀:ℤ) := by positivity
  have zy : 0≤(n₁:ℤ) := by positivity
  rcases hq with rfl|rfl <;> norm_num <;> linarith only [ch,zx,zy]

theorem price_surplus (q : ℕ) (hq : q=1 ∨ q=2) :
    (2097152-mark)*ordinaryCost multiplicity q (seed q)+mark*markedCost multiplicity (seed q) <
      Fintype.card (Columns 1048575 q spatial (seed q) ordinate)+
        mark*multiplierGain multiplicity 5 (seed q) (coeffCap q) := by
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [price_ordinary q hq,price_marked q hq,price_columns q hq,price_gain q hq]
  rcases hq with rfl|rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
