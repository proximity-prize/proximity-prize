import ProximityPrize.SubmissionLower.Ranks85

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/


/-! Exact summation of a linear denominator credit. We bound the index
two spacing by pairing adjacent slices, then subtract the part beyond the
total degree. The only sums used in the certificates are closed polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6985.Mean
open Finset
noncomputable section

def ramp (a m:ℕ) := ∑ s ∈ range m, (a-s)
def line (a m:ℕ) := ∑ i ∈ range m, ramp a (m-i)
def cube (a m:ℕ) := ∑ i ∈ range m, line a (m-i)
def fast (a m:ℕ) :=
  let d:=m-a
  ((4*a+1)*m*(m+1)*(m+2) + d*d*(d+1)*(d+2) -
    (m*m*(m+1)*(m+2) + d*(d+1)*(d+2)))/24

private theorem eq1 (a m:ℕ):
    2*ramp a m+m*m+(m-a)=(2*a+1)*m+(m-a)*(m-a):=by
  induction m with
  | zero=>simp [ramp]
  | succ m ih=>
    rw [ramp,sum_range_succ,←ramp]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega,show a-(a+d)=0 by omega]
      nlinarith only [ih]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega]
      nlinarith only [ih,show a-m+m=a by omega]

private theorem eq2 (a m:ℕ):
    6*line a m+m*m*(m+1)+(m-a)*(m-a+1)=
      (3*a+1)*m*(m+1)+(m-a)*(m-a)*(m-a+1):=by
  induction m with
  | zero=>simp [line]
  | succ m ih=>
    have h₁:=eq1 a (m+1)
    have h₂:line a (m+1)=line a m+ramp a (m+1):=by
      unfold line
      rw [sum_range_succ'];simp
    rw [h₂]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]

private theorem eq3 (a m:ℕ):
    24*cube a m+m*m*(m+1)*(m+2)+(m-a)*(m-a+1)*(m-a+2)=
      (4*a+1)*m*(m+1)*(m+2)+(m-a)*(m-a)*(m-a+1)*(m-a+2):=by
  induction m with
  | zero=>simp [cube]
  | succ m ih=>
    have h₁:=eq2 a (m+1)
    have h₂:cube a (m+1)=cube a m+line a (m+1):=by
      unfold cube
      rw [sum_range_succ'];simp
    rw [h₂]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]

theorem fast_eq (a m:ℕ):fast a m=cube a m:=by
  have:=eq3 a m
  unfold fast
  dsimp only
  omega

private theorem ramp_mono {a m n:ℕ} (h:m≤n): ramp a m≤ramp a n:=
  sum_le_sum_of_subset (range_mono h)

private theorem line_mono {a m n:ℕ} (h:m≤n): line a m≤line a n:=
  (sum_le_sum (s:=range m) (fun i _=>ramp_mono (a:=a) (show m-i≤n-i by omega))).trans
    (sum_le_sum_of_subset (range_mono h))

private theorem double (a v n:ℕ) :
    (∑ i∈range (2*n),line a (v-i)) ≤ 2*∑ i∈range n,line a (v-2*i):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
    have:=line_mono (a:=a) (show v-(2*n+1)≤v-2*n by omega)
    omega

def excess (v q J _m _j s:ℕ) := Koala6986.Promote.gain v q J s
def vol (v q J:ℕ):=q+v-J-Koala6986.Promote.offset90 q
def slice (v q J m:ℕ):=
  ∑ j ∈ range (min (q-m+1) (v-2*m)),∑ s ∈ range (v-2*m-j),excess v q J m j s
def floorSaving (v q J:ℕ) :=
  (fast (vol v q J) v-2*fast (vol v q J) (v-q-1))/2

private theorem split (v q J m n:ℕ) (h:q<n ∨ v≤2*n):
    line (vol v q J) (v-2*m) ≤
      (if m<n then slice v q J m else 0)+line (vol v q J) (v-q-1-m):=by
  by_cases hm:m<n
  swap
  · rw [if_neg hm,zero_add]
    exact line_mono (by omega)
  rw [if_pos hm]
  let r:=min (q-m+1) (v-2*m)
  let a:=vol v q J
  have h₁:slice v q J m=∑ i∈range r,ramp a (v-2*m-i):=by
    unfold slice
    refine sum_congr rfl fun i _=>sum_congr rfl fun s _=>?_
    unfold excess Koala6986.Promote.gain Koala6986.Promote.credit a vol
    omega
  rw [h₁]
  have h₂:line a (v-2*m)=(∑ i∈range r,ramp a (v-2*m-i))+line a (v-2*m-r):=by
    let d:=v-2*m-r
    unfold line
    conv_lhs=>arg 1;rw [show v-2*m=r+d by unfold d r;omega]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i _=>?_
    rw [Nat.sub_add_eq]
  exact h₂.trans_le (Nat.add_le_add_left (line_mono (by unfold r;omega)) _)

theorem saving (v q J n:ℕ) (h:q<n ∨ v≤2*n):
    floorSaving v q J ≤ ∑ m ∈ range n,slice v q J m:=by
  let a:=vol v q J
  have hr:cube a v ≤ 2*∑ i∈range v,line a (v-2*i):=
    le_trans (sum_le_sum_of_subset (range_mono (show v≤2*v by omega))) (double a v v)
  have f:=sum_le_sum (s:=range v) (fun i _=>split v q J i n h)
  rw [sum_add_distrib] at f
  have hp:(∑ i∈range v,if i<n then slice v q J i else 0)≤∑ i∈range n,slice v q J i:=by
    rw [←sum_filter]
    refine sum_le_sum_of_subset ?_
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  have hw:(∑ i∈range v,line a (v-q-1-i))=cube a (v-q-1):=by
    unfold cube
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro i hi hn
    simp only [mem_range] at hn
    rw [show v-q-1-i=0 by omega]
    simp [line]
  unfold floorSaving
  rw [fast_eq,fast_eq]
  change ((cube a v-2*cube a (v-q-1))/2) ≤ _
  dsimp only [a] at *
  omega

end
end Koala6985.Mean
