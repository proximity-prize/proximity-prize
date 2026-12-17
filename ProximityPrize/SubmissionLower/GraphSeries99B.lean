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
def fee899B (x y:ℝ):ℝ := 420*x*y + 22890*x + 962*y^2 + 172688*y + 7552237
def fee999B (x y:ℝ):ℝ := 480*x*y + 27600*x + 988*y^2 + 191140*y + 8896916

theorem price899B (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![26,7]) (6 • ![27,10]) = fee899B (h 0) (h 1) := by
  rw [square91 h ![26,7] ![27,10] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee899B]
  <;> ring


theorem price999B (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![26,8]) (6 • ![27,10]) = fee999B (h 0) (h 1) := by
  rw [square91 h ![26,8] ![27,10] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee999B]
  <;> ring

def facePrice99B (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 27 10 h + N • tx 27 10) (q6 27 10)
def prof99B (N h:ℕ) : ℝ :=
  sq count4 (base 27 10 N h) (6 • px 27 10) (q6 27 10)
def total99B (N:ℕ) :=
  sq (num (step 27 10) N) (boost 27 10 N) (6 • graphCap 27 10) (6 • firstCap 27 10)

theorem spl99B (N:ℕ) : total99B N = facePrice99B N + ∑h∈range (N+1),prof99B N h := by
  have f:6 • firstCap 27 10=floor (q6 27 10):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤10 := by decide
  have hjb:10≤27+1 := by decide
  rw [total99B,f,show 6 • graphCap 27 10=gx 27 10 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 27 10 N) 2=N by rfl,show (boost 27 10 N+gx 27 10) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof99B,ds_diff91]
    rfl


private theorem px99B (l h:ℕ) (hh:h≤6*l):
    prof99B (6*l) h =
    fee899B ((base 27 10 (6*l) h) 0) ((base 27 10 (6*l) h) 1) := by
  exact price899B _ (base_cone (by decide:7≤10) (by decide:10≤27+1) h hh)

private theorem left99B (l h:ℕ) (hh:h≤3*l) :
    prof99B (6*l) h =
        17072*(h:ℝ)^2 - 651648*h*(l:ℝ) - 985802*h +
        5361408*(l:ℝ)^2 + 15125784*l + 11260417 := by
  rw [px99B l h (by omega)]
  have he : base 27 10 (6*l) h 0=156*l+162-h ∧ base 27 10 (6*l) h 1=48*l-4*h:=by
    change 6*l*26+162-(h+(2*h+6*l-2*(6*l))*25)=_ ∧
      6*l*8-(4*h+(2*h+6*l-2*(6*l))*4)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899B
  ring

private theorem right99B (l h:ℕ) (hh:h<3*l) :
    prof99B (6*l) (3*l+1+h) =
        395568*(h:ℝ)^2 - 2373408*h*(l:ℝ) - 3264990*h +
        3560112*(l:ℝ)^2 + 9794970*l + 7599859 := by
  rw [px99B l _ (by omega)]
  let i:=3*l+1+h
  have he : base 27 10 (6*l) i 0=153*l+111-51*h ∧ base 27 10 (6*l) i 1=36*l-(12*h+12):=by
    change 6*l*26+162-(i+(2*i+6*l-2*(6*l))*25)=_ ∧
      6*l*8-(4*i+(2*i+6*l-2*(6*l))*4)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899B
  ring

private theorem sum99B (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out99B (l:ℕ) :
    ∑h∈range (6*l+1),prof99B (6*l) h =
    16865568*(l:ℝ)^3+61874514*(l:ℝ)^2+75331714*l+11260417:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum99B (3*l+1) _ 17072 (-651648*l-985802) (5361408*(l:ℝ)^2+15125784*l+11260417)
    (by intro h hh;rw [left99B _ _ (by omega)];ring)]
  rw [sum99B (3*l) (fun h=>prof99B (6*l) (3*l+1+h)) 395568 (-2373408*l-3264990)
    (3560112*(l:ℝ)^2+9794970*l+7599859) (by intro h hh;rw [right99B _ _ hh];ring)]
  push_cast
  ring


private theorem extra99B (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 27 10 h + (6*(l+1)) • tx 27 10) (q6 27 10) -
      ds91 count4 (front 27 10 h + (6*l) • tx 27 10) (q6 27 10) =
    17728*(h:ℝ)^2 - 701952*h*(l:ℝ) - 1967584*h +
    5870592*(l:ℝ)^2 + 32147328*l + 45022604 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 27 10 h + (6*l) • tx 27 10
  have x:T 0=324-h+156*l := by change 324-h+6*l*26=_;omega
  have y:T 1=66-4*h+48*l := by change 66-4*h+6*l*8=_;omega
  have hp:=price999B T (by omega)
  change sq count4 T (6 • ![26,8]) (6 • ![27,10]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee999B
  ring


private theorem pv99B (l:ℕ) : facePrice99B (6*l) =
    11741184*(l:ℝ)^3 + 73565568*(l:ℝ)^2 + 156290152*l + facePrice99B 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice99B (6*(l+1)) - facePrice99B (6*l) =
        ∑ h∈range 6, (17728*(h:ℝ)^2 - 701952*h*(l:ℝ) - 1967584*h +
          5870592*(l:ℝ)^2 + 32147328*l + 45022604) := by
      unfold facePrice99B
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra99B l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total99B_exact (l:ℕ) : total99B (6*l) =
    28606752*(l:ℝ)^3 + 135440082*(l:ℝ)^2 + 231621866*l + 11260417 + facePrice99B 0 := by
  rw [spl99B,pv99B,out99B]
  ring


theorem price_graph99B (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total99B N) : Upper F I 3 22074 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (1000000000+|facePrice99B 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total99B_exact] at h
  have hm':1000000000+|facePrice99B 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (1000000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice99B 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice99B 0)]

end
end Koala6979.Proof04.Twisted

