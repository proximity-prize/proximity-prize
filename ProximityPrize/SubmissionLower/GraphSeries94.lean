import ProximityPrize.SubmissionLower.GraphSeries91
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
def facePrice94 (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 14 12 h + N • tx 14 12) (q6 14 12)
def prof94 (N h:ℕ) : ℝ :=
  sq count4 (base 14 12 N h) (6 • px 14 12) (q6 14 12)
def total94 (N:ℕ) :=
  sq (num (step 14 12) N) (boost 14 12 N) (6 • graphCap 14 12) (6 • firstCap 14 12)

theorem spl94 (N:ℕ) : total94 N = facePrice94 N + ∑h∈range (N+1),prof94 N h := by
  have f:6 • firstCap 14 12=floor (q6 14 12):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤12 := by decide
  have hjb:12≤14+1 := by decide
  rw [total94,f,show 6 • graphCap 14 12=gx 14 12 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 14 12 N) 2=N by rfl,show (boost 14 12 N+gx 14 12) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof94,ds_diff91]
    rfl


private theorem px94 (l h:ℕ) (hh:h≤6*l):
    prof94 (6*l) h =
    fee894 ((base 14 12 (6*l) h) 0) ((base 14 12 (6*l) h) 1) := by
  exact price894 _ (base_cone (by decide:7≤12) (by decide:12≤14+1) h hh)

private theorem left94 (l h:ℕ) (hh:h≤3*l) :
    prof94 (6*l) h =
        6624*(h:ℝ)^2 - 362016*h*(l:ℝ) - 611316*h +
        3939840*(l:ℝ)^2 + 11884536*l + 9055818 := by
  rw [px94 l h (by omega)]
  have he : base 14 12 (6*l) h 0=78*l+84-h ∧ base 14 12 (6*l) h 1=60*l-4*h:=by
    change 6*l*13+84-(h+(2*h+6*l-2*(6*l))*12)=_ ∧
      6*l*10-(4*h+(2*h+6*l-2*(6*l))*6)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee894
  ring

private theorem right94 (l h:ℕ) (hh:h<3*l) :
    prof94 (6*l) (3*l+1+h) =
        323712*(h:ℝ)^2 - 1942272*h*(l:ℝ) - 2702772*h +
        2913408*(l:ℝ)^2 + 8108316*l + 6029334 := by
  rw [px94 l _ (by omega)]
  let i:=3*l+1+h
  have he : base 14 12 (6*l) i 0=75*l+59-25*h ∧ base 14 12 (6*l) i 1=48*l-(16*h+16):=by
    change 6*l*13+84-(i+(2*i+6*l-2*(6*l))*12)=_ ∧
      6*l*10-(4*i+(2*i+6*l-2*(6*l))*6)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee894
  ring

private theorem sum94 (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out94 (l:ℕ) :
    ∑h∈range (6*l+1),prof94 (6*l) h =
    13163472*(l:ℝ)^3+49948488*(l:ℝ)^2+60442344*l+9055818:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum94 (3*l+1) _ 6624 (-362016*l-611316) (3939840*(l:ℝ)^2+11884536*l+9055818)
    (by intro h hh;rw [left94 _ _ (by omega)];ring)]
  rw [sum94 (3*l) (fun h=>prof94 (6*l) (3*l+1+h)) 323712 (-1942272*l-2702772)
    (2913408*(l:ℝ)^2+8108316*l+6029334) (by intro h hh;rw [right94 _ _ hh];ring)]
  push_cast
  ring


private theorem extra94 (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 14 12 h + (6*(l+1)) • tx 14 12) (q6 14 12) -
      ds91 count4 (front 14 12 h + (6*l) • tx 14 12) (q6 14 12) =
    6528*(h:ℝ)^2 - 377280*h*(l:ℝ) - 1099560*h +
    4190400*(l:ℝ)^2 + 23184000*l + 32479656 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 14 12 h + (6*l) • tx 14 12
  have x:T 0=168-h+78*l := by change 168-h+6*l*13=_;omega
  have y:T 1=78-4*h+60*l := by change 78-4*h+6*l*10=_;omega
  have hp:=price994 T (by omega)
  change sq count4 T (6 • ![13,10]) (6 • ![14,12]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee994
  ring


private theorem pv94 (l:ℕ) : facePrice94 (6*l) =
    8380800*(l:ℝ)^3 + 54151200*(l:ℝ)^2 + 116211576*l + facePrice94 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice94 (6*(l+1)) - facePrice94 (6*l) =
        ∑ h∈range 6, (6528*(h:ℝ)^2 - 377280*h*(l:ℝ) - 1099560*h +
          4190400*(l:ℝ)^2 + 23184000*l + 32479656) := by
      unfold facePrice94
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra94 l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total94_exact (l:ℕ) : total94 (6*l) =
    21544272*(l:ℝ)^3 + 104099688*(l:ℝ)^2 + 176653920*l + 9055818 + facePrice94 0 := by
  rw [spl94,pv94,out94]
  ring


theorem price_graph94 (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total94 N) : Upper F I 3 16624 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (400000000+|facePrice94 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total94_exact] at h
  have hm':400000000+|facePrice94 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (400000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice94 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice94 0)]

end
end Koala6979.Proof04.Twisted

