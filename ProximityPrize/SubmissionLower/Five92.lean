import ProximityPrize.SubmissionLower.Mix87OctCharge

/- Any positive graph degree is eligible for horizontal elimination.
Partition each order into five strips. Each strip uses one affine upper
bound, with the off-graph multiplicity tax split once where it reaches zero.
Codex GPT-6 math lane. Uses gunjoh001's Mix87HCore and the clipped sum
identities of Mix86Fast (8991a39f, Apache-2.0). -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
namespace Research6966.Five92
open Finset Module
open Mix86 (mn86 desc86 seg86)
open Mix87 (horizontal_bound width)
open PadeRank (Plane box)
open scoped Polynomial

private theorem cb86 (a b x y:ℕ) :
    cond (Nat.ble a b) x y = if a≤b then x else y := by
  by_cases h:a≤b
  · simp [Nat.ble_eq_true_of_le h,h]
  · have n:Nat.ble a b=false := by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    simp [n,h]

private theorem mn86_eq (a b:ℕ) : mn86 a b=min a b := by
  rw [mn86,cb86,Nat.min_def]

private theorem desc86_sum (b d m:ℕ) :
    desc86 b d m = ∑ i∈range m,(b-d*i) := by
  let p:=if d≤0 then m else min m (b/d+1)
  have pm:p≤m:=by unfold p;split <;>omega
  have yes (i:ℕ) (hi:i<p):d*i≤b:=by
    by_cases zero:d=0
    · simp [zero]
    have h:i≤b/d:=by unfold p at hi;split at hi <;>omega
    exact (Nat.mul_le_mul_left d h).trans (by rw [Nat.mul_comm];exact Nat.div_mul_le_self b d)
  have skip : (∑ i∈range p,(b-d*i)) = ∑ i∈range m,(b-d*i) := by
    apply sum_subset (range_mono pm)
    intro i hi h
    simp only [mem_range] at hi h
    by_cases zero:d=0
    · simp [p,zero,hi] at h
    have low:b/d+1≤ i:=by unfold p at h;split at h <;>omega
    exact Nat.sub_eq_zero_of_le ((Nat.lt_mul_div_succ b (show 0<d by omega)).le.trans
      (Nat.mul_le_mul_left d low))

  have sum : (∑ i∈range p,(b-d*i))+∑ i∈range p,d*i=p*b := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _i∈range p,b := sum_congr rfl fun i hi=>Nat.sub_add_cancel (yes i (mem_range.mp hi))
      _ = _ := by simp
  rw [←Finset.mul_sum,sum_range_id] at sum
  unfold desc86
  rw [cb86,mn86_eq,←skip]
  change p*b-d*(p*(p-1)/2)=_
  omega

private theorem seg86_sum (b v c w m:ℕ) :
    seg86 b v c w m = ∑ i∈range m,(b+v*i-(c+w*i)) := by
  rw [seg86,cb86]
  split
  · rename_i h
    rw [desc86_sum,←sum_range_reflect (fun i=>b+v*i-(c+w*i))]
    apply sum_congr rfl
    intro i hi
    have le:i≤m-1:=by have:=mem_range.mp hi;omega
    change b+(v-w)*(m-1)-c-(v-w)*i=b+v*(m-1-i)-(c+w*(m-1-i))
    have ea:=(Nat.mul_le_mul_right (m-1-i) h)
    have eb:=Nat.mul_le_mul_left (v-w) le
    have eq:=(Nat.mul_sub (v-w) (m-1) i).symm.trans (Nat.sub_mul v w (m-1-i))
    omega
  · rename_i h
    rw [desc86_sum]
    apply sum_congr rfl
    intro i _
    change b-c-(w-v)*i=b+v*i-(c+w*i)
    have le:=Nat.mul_le_mul_right i (show v≤w by omega)
    rw [Nat.sub_mul]
    omega

/-- A clipped affine price over [l,r), scaled by m*o. -/
def strip (m o k l r c u d:ℕ) : ℕ :=
  let q := min r (max l (o*k))
  seg86 (o*c+m*l) m (o*u+m*o*k+o*d*l) (o*d) (q-l) +
    seg86 (o*c) 0 (o*u+o*d*q) (o*d) (r-q)

private theorem strip_bound {b m o k l r c u d:ℕ} (f:ℕ→ℕ) (le:l≤r) (rb:r≤b)
    (h:∀ t<b, 0<f t → m*(f t+(k-t/o))+u+d*t ≤ c) :
    (∑ t∈Ico l r,m*o*f t) ≤ strip m o k l r c u d := by
  let q := min r (max l (o*k))
  have lq:l≤q:=le_min le (le_max_left ..)
  have qr:q≤r:=min_le_left ..
  rw [←sum_Ico_consecutive _ lq qr]
  unfold strip
  dsimp only
  rw [seg86_sum,seg86_sum,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i hi
    have lt:i<q-l:=mem_range.mp hi
    by_cases nz:0<f (l+i)
    · have up := Nat.mul_le_mul_left o (h (l+i) (by omega) nz)
      have thin : o*k ≤ o*(k-(l+i)/o)+(l+i) := by
        have a := Nat.mul_le_mul_left o (show k≤k-(l+i)/o+(l+i)/o by omega)
        rw [Nat.mul_add,Nat.mul_comm o ((l+i)/o)] at a
        have t:=Nat.div_mul_le_self (l+i) o
        omega
      exact Nat.le_sub_of_add_le (by nlinarith only [up,Nat.mul_le_mul_left m thin])
    · rw [Nat.eq_zero_of_not_pos nz,Nat.mul_zero]
      exact Nat.zero_le _
  · apply sum_le_sum
    intro i hi
    have lt:i<r-q:=mem_range.mp hi
    change m*o*f (q+i) ≤ o*c+0*i-(o*u+o*d*q+o*d*i)
    by_cases nz:0<f (q+i)
    · have up := Nat.mul_le_mul_left o (h (q+i) (by omega) nz)
      have tax := Nat.zero_le (o*m*(k-(q+i)/o))
      exact Nat.le_sub_of_add_le (by nlinarith only [up,tax])
    · rw [Nat.eq_zero_of_not_pos nz,Nat.mul_zero]
      exact Nat.zero_le _

/-- When the graph power reaches k, a positive residual width itself
pays for the clipping. Otherwise use the rounded division in layers. -/
private theorem forced {b j a n k t p m:ℕ} (ap:1≤a) (many:2*a-1<n)
    (hm:m=n-(2*a-1)) (ht:t<b)
    (hp:p=Pade.layers a n (b-t-1) (j-1) k) (pj:p<j) (pb:a*p<b-t) :
    n*k+t ≤ m*p+(b+(a-1)*j) ∧ n*k+a*t ≤ m*p+a*b := by
  have aux : ∃ z:ℕ, z≤j ∧ z≤b-t ∧ n*k ≤ m*p+(b-t)+(a-1)*z := by
    by_cases pk:k≤p
    · have aa := Nat.mul_le_mul_left a pk
      have ak:k≤a*k:=Nat.le_mul_of_pos_left _ ap
      refine ⟨k,by omega,by omega,?_⟩
      have nn:n=m+a+(a-1):=by omega
      calc
        n*k = m*k+a*k+(a-1)*k := by rw [nn];ring
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left m pk) (by omega)) _
    · let z:=min (b-t-1) (j-1)
      have zj:z≤j-1:=min_le_right ..
      have zb:z≤b-t-1:=min_le_left ..
      refine ⟨z,by omega,by omega,?_⟩
      let w := (b-t-1)+(a-1)*z
      by_cases big:w<n*k
      · have eq:p=min k (1+(n*k-w-1)/m) := by
          rw [hp,Pade.layers]
          change (if w<n*k then min k (1+(n*k-w-1)/(n-(2*a-1))) else 0)=_
          rw [ite_eq_left big,hm]
        have pe:p=(n*k-w-1)/m+1:=by omega
        have res := Nat.lt_mul_div_succ (n*k-w-1) (show 0<m by omega)
        rw [←pe] at res
        unfold w at *
        omega
      · unfold w at big
        omega
  obtain ⟨z,zj,zb,eq⟩:=aux
  have aa:=Nat.mul_le_mul_left (a-1) zj
  have ba:=Nat.mul_le_mul_left (a-1) zb
  have az:(b-t)+(a-1)*(b-t) = a*b-a*t := by
    rw [←Nat.mul_sub]
    calc
      _ = (1+(a-1))*(b-t) := by ring
      _ = _ := by rw [show 1+(a-1)=a by omega]
  have tb:=Nat.mul_le_mul_left a ht.le
  omega

def cost (b j k a n o:ℕ) : ℕ :=
  let m:=n-(2*a-1)
  let C₀:=b+(a-1)*j
  let R:=n*k
  let u:=b-j
  let v:=min u ((m*u+(a-1)*C₀-(a-1)*R)/(m+a-1))
  let w:=min v (C₀-R)
  let x:=max u (b-R/a)
  (strip m o k 0 w (m*j) 0 0 +
   strip m o k w v (m*j+C₀) R 1 +
   strip m o k v u (m*b+a*C₀) (a*R) (m+a) +
   strip m o k u x (m*b) 0 m +
   strip m o k x b (m*b+a*a*b) (a*R) (m+a*a)) / (m*o)

theorem sum_bound (b j k a n o:ℕ) (ap:1≤a) (many:2*a-1<n) (op:0<o) :
    (∑ t∈range b,(width a n (b-t) j k - (k - t/o))) ≤ cost b j k a n o := by
  let f:=fun t => width a n (b-t) j k - (k-t/o)
  let m:=n-(2*a-1)
  let base:=b+(a-1)*j
  let R:=n*k
  let u:=b-j
  let v:=min u ((m*u+(a-1)*base-(a-1)*R)/(m+a-1))
  let w:=min v (base-R)
  let x:=max u (b-R/a)
  have wv:w≤v:=min_le_left ..
  have vu:v≤u:=min_le_left ..
  have ux:u≤x:=le_max_left ..
  have xb:x≤b:=max_le (Nat.sub_le ..) (Nat.sub_le ..)
  have rows (t:ℕ) (ht:t<b) (pos:0<f t) :
      let h:=m*(f t+(k-t/o))
      h≤m*j ∧ h+R+1*t≤m*j+base ∧ h+a*R+(m+a)*t≤m*b+a*base ∧
      h+m*t≤m*b ∧ h+a*R+(m+a*a)*t≤m*b+a*a*b := by
    let p:=Pade.layers a n (b-t-1) (j-1) k
    have eq : f t=min (j-p) (b-t-a*p) - (k-t/o) := rfl
    have l:=min_le_left (j-p) (b-t-a*p)
    have r:=min_le_right (j-p) (b-t-a*p)
    have wc:f t+(k-t/o)+p ≤ j := by omega
    have bc:f t+(k-t/o)+a*p+t ≤ b := by omega
    have low := forced (p:=p) ap many (show m=n-(2*a-1) from rfl) ht rfl
      (by omega : p<j) (by omega)
    have hmj:=Nat.mul_le_mul_left m wc
    have hmb:=Nat.mul_le_mul_left m bc
    have l1:R+t ≤ m*p+base := low.1
    have l2:R+a*t ≤ m*p+a*b := low.2
    have m1:=Nat.mul_le_mul_left a l1
    have m2:=Nat.mul_le_mul_left a l2
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact Nat.mul_le_mul_left m (by omega)
    · nlinarith only [hmj,l1]
    · nlinarith only [hmb,m1]
    · have hh:=Nat.mul_le_mul_left m (show f t+(k-t/o)+t≤b by omega)
      nlinarith only [hh]
    · nlinarith only [hmb,m2]
  have mp:0<m:=Nat.sub_pos_of_lt many
  unfold cost
  dsimp only
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos mp op)).mpr
  rw [Nat.mul_comm,Finset.mul_sum,range_eq_Ico]
  rw [←sum_Ico_consecutive _ (Nat.zero_le x) xb,←sum_Ico_consecutive _ (Nat.zero_le u) ux,
    ←sum_Ico_consecutive _ (Nat.zero_le v) vu,←sum_Ico_consecutive _ (Nat.zero_le w) wv]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) ?_
  · apply strip_bound (b:=b) f (Nat.zero_le w) (by omega)
    intro t ht pos
    simpa using (rows t ht pos).1
  · apply strip_bound (b:=b) f wv (by omega)
    exact fun t ht pos => (rows t ht pos).2.1
  · apply strip_bound (b:=b) f vu (by omega)
    exact fun t ht pos => (rows t ht pos).2.2.1
  · apply strip_bound (b:=b) f ux xb
    intro t ht pos
    simpa only [Nat.add_zero] using (rows t ht pos).2.2.2.1
  · apply strip_bound (b:=b) f xb le_rfl
    exact fun t ht pos => (rows t ht pos).2.2.2.2

theorem bound {K:Type*} [Field K] (G:Pade.Row K) (gp:G.primitive) (V:Submodule K (Plane K))
    (b j k:ℕ) (s off:Finset K) (v:K→K) (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (hits:∀ y∈s,G.err v y=0) (miss:∀ y∈off,G.err v y≠0)
    (ap:1≤G.graphDegree) (many:2*G.graphDegree-1<s.card) (op:0<off.card) :
    finrank K V ≤ cost b j k G.graphDegree s.card off.card :=
  (horizontal_bound G gp V b j k k s off v sub onS onO hits many miss op).trans
    (sum_bound b j k _ _ _ ap many op)

#print axioms sum_bound
#print axioms bound
end Research6966.Five92
