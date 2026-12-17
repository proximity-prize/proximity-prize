import ProximityPrize.SubmissionLower.GraphSeries97
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
def fee899A (x y:ℝ):ℝ := 528*x*y + 31944*x + 737*y^2 + 158609*y + 7955530
def fee999A (x y:ℝ):ℝ := 594*x*y + 37719*x + 1485*y^2/2 + 344817*y/2 + 9170766

theorem price899A (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![21,8]) (6 • ![22,11]) = fee899A (h 0) (h 1) := by
  rw [square91 h ![21,8] ![22,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee899A]
  <;> ring


theorem price999A (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![21,9]) (6 • ![22,11]) = fee999A (h 0) (h 1) := by
  rw [square91 h ![21,9] ![22,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee999A]
  <;> ring

def facePrice99A (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 22 11 h + N • tx 22 11) (q6 22 11)
def prof99A (N h:ℕ) : ℝ :=
  sq count4 (base 22 11 N h) (6 • px 22 11) (q6 22 11)
def total99A (N:ℕ) :=
  sq (num (step 22 11) N) (boost 22 11 N) (6 • graphCap 22 11) (6 • firstCap 22 11)

theorem spl99A (N:ℕ) : total99A N = facePrice99A N + ∑h∈range (N+1),prof99A N h := by
  have f:6 • firstCap 22 11=floor (q6 22 11):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤11 := by decide
  have hjb:11≤22+1 := by decide
  rw [total99A,f,show 6 • graphCap 22 11=gx 22 11 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 22 11 N) 2=N by rfl,show (boost 22 11 N+gx 22 11) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof99A,ds_diff91]
    rfl


private theorem px99A (l h:ℕ) (hh:h≤6*l):
    prof99A (6*l) h =
    fee899A ((base 22 11 (6*l) h) 0) ((base 22 11 (6*l) h) 1) := by
  exact price899A _ (base_cone (by decide:7≤11) (by decide:11≤22+1) h hh)

private theorem left99A (l h:ℕ) (hh:h≤3*l) :
    prof99A (6*l) h =
        13904*(h:ℝ)^2 - 613008*h*(l:ℝ) - 945164*h +
        5741604*(l:ℝ)^2 + 16353414*l + 12172138 := by
  rw [px99A l h (by omega)]
  have he : base 22 11 (6*l) h 0=126*l+132-h ∧ base 22 11 (6*l) h 1=54*l-4*h:=by
    change 6*l*21+132-(h+(2*h+6*l-2*(6*l))*20)=_ ∧
      6*l*9-(4*h+(2*h+6*l-2*(6*l))*5)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899A
  ring

private theorem right99A (l h:ℕ) (hh:h<3*l) :
    prof99A (6*l) (3*l+1+h) =
        447524*(h:ℝ)^2 - 2685144*h*(l:ℝ) - 3610926*h +
        4027716*(l:ℝ)^2 + 10832778*l + 8113688 := by
  rw [px99A l _ (by omega)]
  let i:=3*l+1+h
  have he : base 22 11 (6*l) i 0=123*l+91-41*h ∧ base 22 11 (6*l) i 1=42*l-(14*h+14):=by
    change 6*l*21+132-(i+(2*i+6*l-2*(6*l))*20)=_ ∧
      6*l*9-(4*i+(2*i+6*l-2*(6*l))*5)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899A
  ring

private theorem sum99A (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out99A (l:ℕ) :
    ∑h∈range (6*l+1),prof99A (6*l) h =
    18619128*(l:ℝ)^3+67954689*(l:ℝ)^2+81440249*l+12172138:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum99A (3*l+1) _ 13904 (-613008*l-945164) (5741604*(l:ℝ)^2+16353414*l+12172138)
    (by intro h hh;rw [left99A _ _ (by omega)];ring)]
  rw [sum99A (3*l) (fun h=>prof99A (6*l) (3*l+1+h)) 447524 (-2685144*l-3610926)
    (4027716*(l:ℝ)^2+10832778*l+8113688) (by intro h hh;rw [right99A _ _ hh];ring)]
  push_cast
  ring


private theorem extra99A (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 22 11 h + (6*(l+1)) • tx 22 11) (q6 22 11) -
      ds91 count4 (front 22 11 h + (6*l) • tx 22 11) (q6 22 11) =
    14256*(h:ℝ)^2 - 652212*h*(l:ℝ) - 1825065*h +
    6206706*(l:ℝ)^2 + 33693165*l + 46681866 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 22 11 h + (6*l) • tx 22 11
  have x:T 0=264-h+126*l := by change 264-h+6*l*21=_;omega
  have y:T 1=72-4*h+54*l := by change 72-4*h+6*l*9=_;omega
  have hp:=price999A T (by omega)
  change sq count4 T (6 • ![21,9]) (6 • ![22,11]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee999A
  ring


private theorem pv99A (l:ℕ) : facePrice99A (6*l) =
    12413412*(l:ℝ)^3 + 77567787*(l:ℝ)^2 + 163518102*l + facePrice99A 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice99A (6*(l+1)) - facePrice99A (6*l) =
        ∑ h∈range 6, (14256*(h:ℝ)^2 - 652212*h*(l:ℝ) - 1825065*h +
          6206706*(l:ℝ)^2 + 33693165*l + 46681866) := by
      unfold facePrice99A
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra99A l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total99A_exact (l:ℕ) : total99A (6*l) =
    31032540*(l:ℝ)^3 + 145522476*(l:ℝ)^2 + 244958351*l + 12172138 + facePrice99A 0 := by
  rw [spl99A,pv99A,out99A]
  ring


theorem price_graph99A (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total99A N) : Upper F I 3 23945 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (1000000000+|facePrice99A 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total99A_exact] at h
  have hm':1000000000+|facePrice99A 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (1000000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice99A 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice99A 0)]

end
end Koala6979.Proof04.Twisted

