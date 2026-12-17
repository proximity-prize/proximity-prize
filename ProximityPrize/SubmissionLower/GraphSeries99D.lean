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
def fee899D (x y:ℝ):ℝ := 324*x*y + 15714*x + 1071*y^2 + 163989*y + 6254775
def fee999D (x y:ℝ):ℝ := 378*x*y + 19467*x + 2229*y^2/2 + 369825*y/2 + 7554660

theorem price899D (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![30,6]) (6 • ![31,9]) = fee899D (h 0) (h 1) := by
  rw [square91 h ![30,6] ![31,9] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee899D]
  <;> ring


theorem price999D (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![30,7]) (6 • ![31,9]) = fee999D (h 0) (h 1) := by
  rw [square91 h ![30,7] ![31,9] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee999D]
  <;> ring

def facePrice99D (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 31 9 h + N • tx 31 9) (q6 31 9)
def prof99D (N h:ℕ) : ℝ :=
  sq count4 (base 31 9 N h) (6 • px 31 9) (q6 31 9)
def total99D (N:ℕ) :=
  sq (num (step 31 9) N) (boost 31 9 N) (6 • graphCap 31 9) (6 • firstCap 31 9)

theorem spl99D (N:ℕ) : total99D N = facePrice99D N + ∑h∈range (N+1),prof99D N h := by
  have f:6 • firstCap 31 9=floor (q6 31 9):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤9 := by decide
  have hjb:9≤31+1 := by decide
  rw [total99D,f,show 6 • graphCap 31 9=gx 31 9 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 31 9 N) 2=N by rfl,show (boost 31 9 N+gx 31 9) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof99D,ds_diff91]
    rfl


private theorem px99D (l h:ℕ) (hh:h≤6*l):
    prof99D (6*l) h =
    fee899D ((base 31 9 (6*l) h) 0) ((base 31 9 (6*l) h) 1) := by
  exact price899D _ (base_cone (by decide:7≤9) (by decide:9≤31+1) h hh)

private theorem left99D (l h:ℕ) (hh:h≤3*l) :
    prof99D (6*l) h =
        18432*(h:ℝ)^2 - 606744*h*(l:ℝ) - 912726*h +
        4338684*(l:ℝ)^2 + 12247146*l + 9177579 := by
  rw [px99D l h (by omega)]
  have he : base 31 9 (6*l) h 0=180*l+186-h ∧ base 31 9 (6*l) h 1=42*l-4*h:=by
    change 6*l*30+186-(h+(2*h+6*l-2*(6*l))*29)=_ ∧
      6*l*7-(4*h+(2*h+6*l-2*(6*l))*3)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899D
  ring

private theorem right99D (l h:ℕ) (hh:h<3*l) :
    prof99D (6*l) (3*l+1+h) =
        298260*(h:ℝ)^2 - 1789560*h*(l:ℝ) - 2573136*h +
        2684340*(l:ℝ)^2 + 7719408*l + 6306183 := by
  rw [px99D l _ (by omega)]
  let i:=3*l+1+h
  have he : base 31 9 (6*l) i 0=177*l+127-59*h ∧ base 31 9 (6*l) i 1=30*l-(10*h+10):=by
    change 6*l*30+186-(i+(2*i+6*l-2*(6*l))*29)=_ ∧
      6*l*7-(4*i+(2*i+6*l-2*(6*l))*3)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899D
  ring

private theorem sum99D (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out99D (l:ℕ) :
    ∑h∈range (6*l+1),prof99D (6*l) h =
    13135932*(l:ℝ)^3+49066965*(l:ℝ)^2+61347393*l+9177579:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum99D (3*l+1) _ 18432 (-606744*l-912726) (4338684*(l:ℝ)^2+12247146*l+9177579)
    (by intro h hh;rw [left99D _ _ (by omega)];ring)]
  rw [sum99D (3*l) (fun h=>prof99D (6*l) (3*l+1+h)) 298260 (-1789560*l-2573136)
    (2684340*(l:ℝ)^2+7719408*l+6306183) (by intro h hh;rw [right99D _ _ hh];ring)]
  push_cast
  ring


private theorem extra99D (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 31 9 h + (6*(l+1)) • tx 31 9) (q6 31 9) -
      ds91 count4 (front 31 9 h + (6*l) • tx 31 9) (q6 31 9) =
    19344*(h:ℝ)^2 - 662508*h*(l:ℝ) - 1879221*h +
    4823658*(l:ℝ)^2 + 26875737*l + 38340294 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 31 9 h + (6*l) • tx 31 9
  have x:T 0=372-h+180*l := by change 372-h+6*l*30=_;omega
  have y:T 1=60-4*h+42*l := by change 60-4*h+6*l*7=_;omega
  have hp:=price999D T (by omega)
  change sq count4 T (6 • ![30,7]) (6 • ![31,9]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee999D
  ring


private theorem pv99D (l:ℕ) : facePrice99D (6*l) =
    9647316*(l:ℝ)^3 + 61187427*(l:ℝ)^2 + 132082626*l + facePrice99D 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice99D (6*(l+1)) - facePrice99D (6*l) =
        ∑ h∈range 6, (19344*(h:ℝ)^2 - 662508*h*(l:ℝ) - 1879221*h +
          4823658*(l:ℝ)^2 + 26875737*l + 38340294) := by
      unfold facePrice99D
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra99D l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total99D_exact (l:ℕ) : total99D (6*l) =
    22783248*(l:ℝ)^3 + 110254392*(l:ℝ)^2 + 193430019*l + 9177579 + facePrice99D 0 := by
  rw [spl99D,pv99D,out99D]
  ring


theorem price_graph99D (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total99D N) : Upper F I 3 17580 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (1000000000+|facePrice99D 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total99D_exact] at h
  have hm':1000000000+|facePrice99D 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (1000000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice99D 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice99D 0)]

end
end Koala6979.Proof04.Twisted

