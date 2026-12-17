import ProximityPrize.SubmissionLower.Twist91Upper
import ProximityPrize.SubmissionLower.FourthDerivative91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
def ds91 {r:ℕ} (f:Caps r→ℝ) (x p:Caps r) := f (x+p)-f x
theorem ds_sum91 {D:Caps 2} {n:ℕ} (p:Caps 2) {t:Caps 3} (ht:Plentiful D n t) :
    ds91 (num D n) t (floor p) =
      ∑h∈range (t 2+1),ds91 count4 (cut D n t h) p := by
  rw [ds91,num_sum _ _ _ (ht.shift p),num_sum _ _ _ ht,
    show (t+floor p) 2=t 2 from Nat.add_zero _, ←sum_sub_distrib]
  refine sum_congr rfl fun h hh=>?_
  rw [cut_shift ht p h (Nat.le_of_lt_succ (mem_range.mp hh))]
  rfl

def facePrice91 (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 20 11 h + N • tx 20 11) (q6 20 11)
def prof91 (N h:ℕ) : ℝ :=
  sq count4 (base 20 11 N h) (6 • px 20 11) (q6 20 11)
def total91 (N:ℕ) :=
  sq (num (step 20 11) N) (boost 20 11 N) (6 • graphCap 20 11) (6 • firstCap 20 11)

theorem ds_diff91 {r:ℕ} (f:Caps r→ℝ) (x p q:Caps r) :
    sq f x p q = ds91 f (x+p) q - ds91 f x q:=by
  unfold ds91 sq
  ring

theorem spl91 (N:ℕ) : total91 N = facePrice91 N + ∑h∈range (N+1),prof91 N h := by
  have f:6 • firstCap 20 11=floor (q6 20 11):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤11 := by decide
  have hjb:11≤20+1 := by decide
  rw [total91,f,show 6 • graphCap 20 11=gx 20 11 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 20 11 N) 2=N by rfl,show (boost 20 11 N+gx 20 11) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof91,ds_diff91]
    rfl


private theorem px91 (l h:ℕ) (hh:h≤6*l):
    prof91 (6*l) h =
    fee891 ((base 20 11 (6*l) h) 0) ((base 20 11 (6*l) h) 1) := by
  exact price891 _ (base_cone (by decide:7≤11) (by decide:11≤20+1) h hh)

private theorem left91 (l h:ℕ) (hh:h≤3*l) :
    prof91 (6*l) h =
        12080*(h:ℝ)^2 - 538416*h*(l:ℝ) - 839300*h +
        5067036*(l:ℝ)^2 + 14540922*l + 10864894 := by
  rw [px91 l h (by omega)]
  have he : base 20 11 (6*l) h 0=114*l+120-h ∧ base 20 11 (6*l) h 1=54*l-4*h:=by
    change 6*l*19+120-(h+(2*h+6*l-2*(6*l))*18)=_ ∧
      6*l*9-(4*h+(2*h+6*l-2*(6*l))*5)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee891
  ring

private theorem right91 (l h:ℕ) (hh:h<3*l) :
    prof91 (6*l) (3*l+1+h) =
        395612*(h:ℝ)^2 - 2373672*h*(l:ℝ) - 3216450*h +
        3560508*(l:ℝ)^2 + 9649350*l + 7252832 := by
  rw [px91 l _ (by omega)]
  let i:=3*l+1+h
  have he : base 20 11 (6*l) i 0=111*l+83-37*h ∧ base 20 11 (6*l) i 1=42*l-(14*h+14):=by
    change 6*l*19+120-(i+(2*i+6*l-2*(6*l))*18)=_ ∧
      6*l*9-(4*i+(2*i+6*l-2*(6*l))*5)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee891
  ring

private theorem sum91 (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out91 (l:ℕ) :
    ∑h∈range (6*l+1),prof91 (6*l) h =
    16447464*(l:ℝ)^3+60413967*(l:ℝ)^2+72663671*l+10864894:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum91 (3*l+1) _ 12080 (-538416*l-839300) (5067036*(l:ℝ)^2+14540922*l+10864894)
    (by intro h hh;rw [left91 _ _ (by omega)];ring)]
  rw [sum91 (3*l) (fun h=>prof91 (6*l) (3*l+1+h)) 395612 (-2373672*l-3216450)
    (3560508*(l:ℝ)^2+9649350*l+7252832) (by intro h hh;rw [right91 _ _ hh];ring)]
  push_cast
  ring


private theorem extra91 (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 20 11 h + (6*(l+1)) • tx 20 11) (q6 20 11) -
      ds91 count4 (front 20 11 h + (6*l) • tx 20 11) (q6 20 11) =
    12336*(h:ℝ)^2 - 571860*h*(l:ℝ) - 1609449*h +
    5471874*(l:ℝ)^2 + 29816505*l + 41437254 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 20 11 h + (6*l) • tx 20 11
  have x:T 0=240-h+114*l := by change 240-h+6*l*19=_;omega
  have y:T 1=72-4*h+54*l := by change 72-4*h+6*l*9=_;omega
  have hp:=price991 T (by omega)
  change sq count4 T (6 • ![19,9]) (6 • ![20,11]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee991
  ring


private theorem pv91 (l:ℕ) : facePrice91 (6*l) =
    10943748*(l:ℝ)^3 + 68744943*(l:ℝ)^2 + 145471578*l + facePrice91 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice91 (6*(l+1)) - facePrice91 (6*l) =
        ∑ h∈range 6, (12336*(h:ℝ)^2 - 571860*h*(l:ℝ) - 1609449*h +
          5471874*(l:ℝ)^2 + 29816505*l + 41437254) := by
      unfold facePrice91
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra91 l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total91_exact (l:ℕ) : total91 (6*l) =
    27391212*(l:ℝ)^3 + 129158910*(l:ℝ)^2 + 218135249*l + 10864894 + facePrice91 0 := by
  rw [spl91,pv91,out91]
  ring


theorem price_graph91 (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total91 N) : Upper F I 3 21136 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (400000000+|facePrice91 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total91_exact] at h
  have hm':400000000+|facePrice91 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (400000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice91 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice91 0)]

end
end Koala6979.Proof04.Twisted

