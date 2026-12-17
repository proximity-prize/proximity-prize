import ProximityPrize.SubmissionLower.Twist91Count

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
variable [regime97:ContactRegime87]
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]
def tx (b j:ℕ) : Caps 2 := ![b-1,j-2]
def px (b j:ℕ) : Caps 2 := ![b-1,j-3]
def qx (b j:ℕ) : Caps 2 := ![b,j]
def rx : Caps 2 := ![twistCap97 0,twistCap97 1]
def gx (b j:ℕ) : Caps 3 := 6 • graphCap b j
def front (b j h:ℕ) : Caps 2 := ![12*b-h,6*(j+1)-4*h]
def base (b j N:ℕ) (h:ℕ) := cut (step b j) N (boost b j N) h

omit [ContactRegime87] in
theorem packed {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (N:ℕ) :
    Plentiful (step b j) N (boost b j N) := by
  refine ⟨le_rfl,?_⟩
  intro h hh
  change h≤N at hh
  change h+(2*h+N-2*N)*(b-2)≤N*(b-1)+6*b ∧
    4*h+(2*h+N-2*N)*(j-6)≤N*(j-2)
  have he:2*h+N-2*N≤N:=by omega
  have ha:=Nat.mul_le_mul_right (b-2) he
  have hc:=Nat.mul_le_mul_right (j-6) he
  rw [show b-1=(b-2)+1 by omega,show j-2=(j-6)+4 by omega,Nat.mul_add N (b-2) 1,Nat.mul_add N (j-6) 4,
    Nat.mul_one,Nat.mul_comm N 4]
  omega
omit [ContactRegime87] in
theorem packed_plus {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (N:ℕ) :
    Plentiful (step b j) N (boost b j N+gx b j) := by
  refine ⟨show N≤N+6 from Nat.le_add_right _ _,?_⟩
  intro h hh
  change h≤N+6 at hh
  change h+(2*h+N-2*(N+6))*(b-2)≤N*(b-1)+6*b+6*b ∧
    4*h+(2*h+N-2*(N+6))*(j-6)≤N*(j-2)+6*(j+1)
  have he:2*h+N-2*(N+6)≤N:=by omega
  have ha:=Nat.mul_le_mul_right (b-2) he
  have hc:=Nat.mul_le_mul_right (j-6) he
  rw [show b-1=(b-2)+1 by omega,show j-2=(j-6)+4 by omega,Nat.mul_add N (b-2) 1,Nat.mul_add N (j-6) 4,
    Nat.mul_one,Nat.mul_comm N 4]
  omega

omit [ContactRegime87] in
theorem front_cut {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (N h:ℕ) (hh:h<6) :
    cut (step b j) N (boost b j N + gx b j) h = front b j h + N • tx b j := by
  have hz:2*h+N-2*(N+6)=0:=by omega
  funext i
  fin_cases i
  · change N*(b-1)+6*b+6*b-(h+(2*h+N-2*(N+6))*(b-2))=12*b-h+N*(b-1)
    rw [hz,Nat.zero_mul];omega
  · change N*(j-2)+6*(j+1)-(4*h+(2*h+N-2*(N+6))*(j-6))=6*(j+1)-4*h+N*(j-2)
    rw [hz,Nat.zero_mul];omega

omit [ContactRegime87] in
theorem tail_cut {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (N h:ℕ) (hh:h≤N) :
    cut (step b j) N (boost b j N+gx b j) (6+h) = base b j N h + 6 • px b j := by
  have hz:2*(6+h)+N-2*(N+6)=2*h+N-2*N:=by omega
  have he:=(packed hj hjb N).2 h hh
  change h+(2*h+N-2*N)*(b-2)≤N*(b-1)+6*b ∧
    4*h+(2*h+N-2*N)*(j-6)≤N*(j-2) at he
  funext i
  fin_cases i
  · change N*(b-1)+6*b+6*b-(6+h+(2*(6+h)+N-2*(N+6))*(b-2))=
      N*(b-1)+6*b-(h+(2*h+N-2*N)*(b-2))+6*(b-1)
    rw [hz];omega
  · change N*(j-2)+6*(j+1)-(4*(6+h)+(2*(6+h)+N-2*(N+6))*(j-6))=
      N*(j-2)-(4*h+(2*h+N-2*N)*(j-6))+6*(j-3)
    rw [hz];omega

private theorem cube_perm {r:ℕ} (f:Caps r→ℝ) (t a b c:Caps r) :
    cube f t a b c = cube f t b c a := by
  unfold cube sq
  rw [show t+c+a+b=t+a+b+c by ac_rfl,
    show t+c+b=t+b+c by ac_rfl,show t+c+a=t+a+c by ac_rfl]
  ring

def q6 (b j:ℕ) : Caps 2 := 6 • qx b j
def u6 : Caps 2 := 6 • rx
def bill (b j N:ℕ) : ℝ :=
  cube (num (step b j) N) (boost b j N) (6 • graphCap b j)
    (6 • firstCap b j) (6 • twistCap97)

theorem split_bill {b j:ℕ} (hj:7≤j) (hjb:j≤b+1) (N:ℕ):
    bill b j N =
    (∑h∈range 6, sq count4 (front b j h+N • tx b j) (q6 b j) u6) +
    ∑h∈range (N+1), cube count4 (base b j N h) (6 • px b j) (q6 b j) u6 := by
  have f:6 • firstCap b j=floor (q6 b j):=by
    funext i;fin_cases i <;>rfl
  have u:6 • twistCap97=floor u6:=by
    funext i;fin_cases i <;>rfl
  rw [bill,f,u,show 6 • graphCap b j=gx b j by rfl,cube_perm,cube,sq_sum _ _ (packed_plus hj hjb N),
    sq_sum _ _ (packed hj hjb N)]
  rw [show (boost b j N) 2=N by rfl,show (boost b j N+gx b j) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),cube_perm count4]
    rfl

omit [ContactRegime87] in
theorem base_cone {b j N:ℕ} (hj:7≤j) (hjb:j≤b+1) (h:ℕ) (hh:h≤N) :
    base b j N h 1 ≤ base b j N h 0 := by
  let e:=2*h+N-2*N
  have he:e≤N:=by unfold e;omega
  have he':e≤h:=by unfold e;omega
  have hx:=Nat.mul_le_mul_right (b+1-j) he
  have B : e*(b-2)=e*(j-6)+e*(b+1-j)+3*e:=by
    rw [show b-2=(j-6)+(b+1-j)+3 by omega];ring
  have J : N*(b-1)=N*(j-2)+N*(b+1-j):=by
    rw [show b-1=(j-2)+(b+1-j) by omega,Nat.mul_add]
  change N*(j-2)-(4*h+e*(j-6))≤N*(b-1)+6*b-(h+e*(b-2))
  omega

omit [ContactRegime87] in
theorem wideCone93 {b j N:ℕ} (hj:7≤j) (hjb:j≤b+1) (h:ℕ) (hh:h≤N) :
    base b j N h 1 + 6 ≤ base b j N h 0 := by
  let e:=2*h+N-2*N
  have he:e≤N:=by unfold e;omega
  have he':e≤h:=by unfold e;omega
  have hx:=Nat.mul_le_mul_right (b+1-j) he
  have B : e*(b-2)=e*(j-6)+e*(b+1-j)+3*e:=by
    rw [show b-2=(j-6)+(b+1-j)+3 by omega];ring
  have J : N*(b-1)=N*(j-2)+N*(b+1-j):=by
    rw [show b-1=(j-2)+(b+1-j) by omega,Nat.mul_add]
  change N*(j-2)-(4*h+e*(j-6))+6≤N*(b-1)+6*b-(h+e*(b-2))
  have hh1:=Nat.mul_le_mul_right (b-2) he
  have hh2:=Nat.mul_le_mul_right (b-1) hh
  have dd : N*(b-1) = N + N*(b-2):=by
    rw [show b-1=1+(b-2) by omega,Nat.mul_add,Nat.mul_one]
  omega



















end Twisted

end
end Koala6979.Proof04

