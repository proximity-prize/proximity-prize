import ProximityPrize.SubmissionLower.Mix87HSeg
namespace Research6966.Mix87
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
set_option Elab.async false
noncomputable section

def floorH (u d:ℕ) : ℕ :=
  let q:=Nat.div u d
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 u) q) (Nat.mul (Nat.mul d q) (Nat.add q 1))) 2

theorem floorH_eq (u d:ℕ) (dp:0<d) :
    floorH u d = ∑ t∈range u,t/d := by
  have twice : 2*(∑ t∈range u,t/d)+d*(u/d)*(u/d+1)=2*u*(u/d) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ]
      have h:(u+1)/d≤u/d+1 := by
        rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul dp,Nat.succ_mul]
        have h0:u<(u/d+1)*d:= (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (u/d))
        omega
      have l:u/d ≤ (u+1)/d :=Nat.div_le_div_right (by omega)
      rcases l.eq_or_lt with same|diff
      · rw [←same]
        nlinarith
      · have bump:(u+1)/d=u/d+1:=by omega
        have eq:(u/d+1)*d=u+1:=by
          have low:=(Nat.le_div_iff_mul_le dp).mp bump.ge
          have high:u<(u/d+1)*d:=(Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (u/d))
          omega
        rw [bump]
        nlinarith
  change (2*u*(u/d)-d*(u/d)*(u/d+1))/2 = _
  rw [←twice,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem shiftedH_eq (u n b d:ℕ) (dp:0<d) :
    floorH (n+u-b) d - floorH (n-b) d = ∑ t∈range u,(n+t-b)/d := by
  rw [floorH_eq _ _ dp,floorH_eq _ _ dp]
  have add : (∑ t∈range (n+u-b),t/d) =
      (∑ t∈range (n-b),t/d) + (∑ t∈range u,(n+t-b)/d) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ (f:=fun t=>(n+t-b)/d)]
      by_cases nd:n+u<b
      · rw [show n+(u+1)-b=0 by omega, show n+u-b=0 by omega] at *
        simpa using ih
      · rw [show n+(u+1)-b=(n+u-b)+1 by omega,sum_range_succ,ih,add_assoc]
  rw [add,Nat.add_sub_cancel_left]

def fallH (u r d:ℕ) : ℕ :=
  let p:=mn u (Nat.mul r d)
  Nat.sub (Nat.mul p r) (floorH p d)

theorem fallH_eq (u r d:ℕ) (dp:0<d) : fallH u r d = ∑ t∈range u,(r-t/d) := by
  let p:=min u (r*d)
  have size : (∑ t∈range p,(r-t/d)) = ∑ t∈range u,(r-t/d) := by
    apply sum_subset (range_mono (min_le_left u (r*d)))
    intro t ht hn
    rw [mem_range] at ht hn
    have low:r*d≤t:=by omega
    exact Nat.sub_eq_zero_of_le ((Nat.le_div_iff_mul_le dp).mpr low)
  have paid : (∑ t∈range p,(r-t/d))+(∑ t∈range p,t/d)=p*r := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _t∈range p,r := by
        apply sum_congr rfl
        intro t ht
        have b:(t:ℕ)<r*d:=(mem_range.mp ht).trans_le (min_le_right ..)
        exact Nat.sub_add_cancel ((Nat.div_lt_iff_lt_mul dp).mpr b).le
      _ = _ := by simp
  unfold fallH
  rw [mn_eq,Nat.mul_eq]
  change p*r-floorH p d=_
  rw [floorH_eq _ _ dp,←paid,Nat.add_sub_cancel,size]

def capH (u b j:ℕ) : ℕ := Nat.sub (fallH u b 1) (fallH u (Nat.sub b j) 1)
def taxH (u b N r m o:ℕ) : ℕ :=
  Nat.add (Nat.sub (floorH (Nat.sub (Nat.add N u) b) m) (floorH (Nat.sub N b) m)) (fallH u r o)

theorem capH_eq (u b j:ℕ) : capH u b j = ∑ t∈range u,min j (b-t) := by
  have split : (∑ t∈range u,min j (b-t)) + (∑ t∈range u,(b-j-t)) = (∑ t∈range u,(b-t)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    omega
  unfold capH
  simp only [Nat.sub_eq,fallH_eq _ _ _ (by decide : 0<1),Nat.div_one]
  rw [←split,Nat.add_sub_cancel]

theorem taxH_eq (u b N r m o:ℕ) (mp:0<m) (op:0<o) :
    taxH u b N r m o = ∑ t∈range u,((N+t-b)/m + (r-t/o)) := by
  unfold taxH
  rw [Nat.add_eq,Nat.sub_eq,Nat.sub_eq,Nat.sub_eq,Nat.add_eq,
    shiftedH_eq _ _ _ _ mp,fallH_eq _ _ _ op,sum_add_distrib]

end
end Research6966.Mix87
