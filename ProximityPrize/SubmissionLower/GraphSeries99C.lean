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
def fee899C (x y:ℝ):ℝ := 648*x*y + 43092*x + 378*y^2 + 112158*y + 6676938
def fee999C (x y:ℝ):ℝ := 720*x*y + 50040*x + 360*y^2 + 118800*y + 7519140

theorem price899C (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![15,9]) (6 • ![16,12]) = fee899C (h 0) (h 1) := by
  rw [square91 h ![15,9] ![16,12] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee899C]
  <;> ring


theorem price999C (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![15,10]) (6 • ![16,12]) = fee999C (h 0) (h 1) := by
  rw [square91 h ![15,10] ![16,12] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee999C]
  <;> ring

def facePrice99C (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 16 12 h + N • tx 16 12) (q6 16 12)
def prof99C (N h:ℕ) : ℝ :=
  sq count4 (base 16 12 N h) (6 • px 16 12) (q6 16 12)
def total99C (N:ℕ) :=
  sq (num (step 16 12) N) (boost 16 12 N) (6 • graphCap 16 12) (6 • firstCap 16 12)

theorem spl99C (N:ℕ) : total99C N = facePrice99C N + ∑h∈range (N+1),prof99C N h := by
  have f:6 • firstCap 16 12=floor (q6 16 12):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤12 := by decide
  have hjb:12≤16+1 := by decide
  rw [total99C,f,show 6 • graphCap 16 12=gx 16 12 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 16 12 N) 2=N by rfl,show (boost 16 12 N+gx 16 12) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof99C,ds_diff91]
    rfl


private theorem px99C (l h:ℕ) (hh:h≤6*l):
    prof99C (6*l) h =
    fee899C ((base 16 12 (6*l) h) 0) ((base 16 12 (6*l) h) 1) := by
  exact price899C _ (base_cone (by decide:7≤12) (by decide:12≤16+1) h hh)

private theorem left99C (l h:ℕ) (hh:h≤3*l) :
    prof99C (6*l) h =
        8640*(h:ℝ)^2 - 453600*h*(l:ℝ) - 740556*h +
        4860000*(l:ℝ)^2 + 14340240*l + 10813770 := by
  rw [px99C l h (by omega)]
  have he : base 16 12 (6*l) h 0=90*l+96-h ∧ base 16 12 (6*l) h 1=60*l-4*h:=by
    change 6*l*15+96-(h+(2*h+6*l-2*(6*l))*14)=_ ∧
      6*l*10-(4*h+(2*h+6*l-2*(6*l))*6)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899C
  ring

private theorem right99C (l h:ℕ) (hh:h<3*l) :
    prof99C (6*l) (3*l+1+h) =
        397440*(h:ℝ)^2 - 2384640*h*(l:ℝ) - 3244644*h +
        3576960*(l:ℝ)^2 + 9733932*l + 7171686 := by
  rw [px99C l _ (by omega)]
  let i:=3*l+1+h
  have he : base 16 12 (6*l) i 0=87*l+67-29*h ∧ base 16 12 (6*l) i 1=48*l-(16*h+16):=by
    change 6*l*15+96-(i+(2*i+6*l-2*(6*l))*14)=_ ∧
      6*l*10-(4*i+(2*i+6*l-2*(6*l))*6)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee899C
  ring

private theorem sum99C (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out99C (l:ℕ) :
    ∑h∈range (6*l+1),prof99C (6*l) h =
    16193520*(l:ℝ)^3+60296076*(l:ℝ)^2+72255780*l+10813770:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum99C (3*l+1) _ 8640 (-453600*l-740556) (4860000*(l:ℝ)^2+14340240*l+10813770)
    (by intro h hh;rw [left99C _ _ (by omega)];ring)]
  rw [sum99C (3*l) (fun h=>prof99C (6*l) (3*l+1+h)) 397440 (-2384640*l-3244644)
    (3576960*(l:ℝ)^2+9733932*l+7171686) (by intro h hh;rw [right99C _ _ hh];ring)]
  push_cast
  ring


private theorem extra99C (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 16 12 h + (6*(l+1)) • tx 16 12) (q6 16 12) -
      ds91 count4 (front 16 12 h + (6*l) • tx 16 12) (q6 16 12) =
    8640*(h:ℝ)^2 - 475200*h*(l:ℝ) - 1359000*h +
    5184000*(l:ℝ)^2 + 28350000*l + 39366180 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 16 12 h + (6*l) • tx 16 12
  have x:T 0=192-h+90*l := by change 192-h+6*l*15=_;omega
  have y:T 1=78-4*h+60*l := by change 78-4*h+6*l*10=_;omega
  have hp:=price999C T (by omega)
  change sq count4 T (6 • ![15,10]) (6 • ![16,12]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee999C
  ring


private theorem pv99C (l:ℕ) : facePrice99C (6*l) =
    10368000*(l:ℝ)^3 + 65934000*(l:ℝ)^2 + 139985280*l + facePrice99C 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice99C (6*(l+1)) - facePrice99C (6*l) =
        ∑ h∈range 6, (8640*(h:ℝ)^2 - 475200*h*(l:ℝ) - 1359000*h +
          5184000*(l:ℝ)^2 + 28350000*l + 39366180) := by
      unfold facePrice99C
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra99C l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total99C_exact (l:ℕ) : total99C (6*l) =
    26561520*(l:ℝ)^3 + 126230076*(l:ℝ)^2 + 212241060*l + 10813770 + facePrice99C 0 := by
  rw [spl99C,pv99C,out99C]
  ring


theorem price_graph99C (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total99C N) : Upper F I 3 20496 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (1000000000+|facePrice99C 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total99C_exact] at h
  have hm':1000000000+|facePrice99C 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (1000000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice99C 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice99C 0)]

end
end Koala6979.Proof04.Twisted

