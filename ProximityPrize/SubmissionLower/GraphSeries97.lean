import ProximityPrize.SubmissionLower.GraphSeries94

section MergedGraphSeries96
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
def facePrice96 (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 18 11 h + N • tx 18 11) (q6 18 11)
def prof96 (N h:ℕ) : ℝ :=
  sq count4 (base 18 11 N h) (6 • px 18 11) (q6 18 11)
def total96 (N:ℕ) :=
  sq (num (step 18 11) N) (boost 18 11 N) (6 • graphCap 18 11) (6 • firstCap 18 11)

theorem spl96 (N:ℕ) : total96 N = facePrice96 N + ∑h∈range (N+1),prof96 N h := by
  have f:6 • firstCap 18 11=floor (q6 18 11):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤11 := by decide
  have hjb:11≤18+1 := by decide
  rw [total96,f,show 6 • graphCap 18 11=gx 18 11 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 18 11 N) 2=N by rfl,show (boost 18 11 N+gx 18 11) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof96,ds_diff91]
    rfl


private theorem px96 (l h:ℕ) (hh:h≤6*l):
    prof96 (6*l) h =
    fee896 ((base 18 11 (6*l) h) 0) ((base 18 11 (6*l) h) 1) := by
  exact price896 _ (base_cone (by decide:7≤11) (by decide:11≤18+1) h hh)

private theorem left96 (l h:ℕ) (hh:h≤3*l) :
    prof96 (6*l) h =
        10256*(h:ℝ)^2 - 463824*h*(l:ℝ) - 733436*h +
        4392468*(l:ℝ)^2 + 12728430*l + 9557650 := by
  rw [px96 l h (by omega)]
  have he : base 18 11 (6*l) h 0=102*l+108-h ∧ base 18 11 (6*l) h 1=54*l-4*h:=by
    change 6*l*17+108-(h+(2*h+6*l-2*(6*l))*16)=_ ∧
      6*l*9-(4*h+(2*h+6*l-2*(6*l))*5)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee896
  ring

private theorem right96 (l h:ℕ) (hh:h<3*l) :
    prof96 (6*l) (3*l+1+h) =
        343700*(h:ℝ)^2 - 2062200*h*(l:ℝ) - 2821974*h +
        3093300*(l:ℝ)^2 + 8465922*l + 6391976 := by
  rw [px96 l _ (by omega)]
  let i:=3*l+1+h
  have he : base 18 11 (6*l) i 0=99*l+75-33*h ∧ base 18 11 (6*l) i 1=42*l-(14*h+14):=by
    change 6*l*17+108-(i+(2*i+6*l-2*(6*l))*16)=_ ∧
      6*l*9-(4*i+(2*i+6*l-2*(6*l))*5)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee896
  ring

private theorem sum96 (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out96 (l:ℕ) :
    ∑h∈range (6*l+1),prof96 (6*l) h =
    14275800*(l:ℝ)^3+52873245*(l:ℝ)^2+63887093*l+9557650:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum96 (3*l+1) _ 10256 (-463824*l-733436) (4392468*(l:ℝ)^2+12728430*l+9557650)
    (by intro h hh;rw [left96 _ _ (by omega)];ring)]
  rw [sum96 (3*l) (fun h=>prof96 (6*l) (3*l+1+h)) 343700 (-2062200*l-2821974)
    (3093300*(l:ℝ)^2+8465922*l+6391976) (by intro h hh;rw [right96 _ _ hh];ring)]
  push_cast
  ring


private theorem extra96 (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 18 11 h + (6*(l+1)) • tx 18 11) (q6 18 11) -
      ds91 count4 (front 18 11 h + (6*l) • tx 18 11) (q6 18 11) =
    10416*(h:ℝ)^2 - 491508*h*(l:ℝ) - 1393833*h +
    4737042*(l:ℝ)^2 + 25939845*l + 36192642 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 18 11 h + (6*l) • tx 18 11
  have x:T 0=216-h+102*l := by change 216-h+6*l*17=_;omega
  have y:T 1=72-4*h+54*l := by change 72-4*h+6*l*9=_;omega
  have hp:=price996 T (by omega)
  change sq count4 T (6 • ![17,9]) (6 • ![18,11]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee996
  ring


private theorem pv96 (l:ℕ) : facePrice96 (6*l) =
    9474084*(l:ℝ)^3 + 59922099*(l:ℝ)^2 + 127425054*l + facePrice96 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice96 (6*(l+1)) - facePrice96 (6*l) =
        ∑ h∈range 6, (10416*(h:ℝ)^2 - 491508*h*(l:ℝ) - 1393833*h +
          4737042*(l:ℝ)^2 + 25939845*l + 36192642) := by
      unfold facePrice96
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra96 l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total96_exact (l:ℕ) : total96 (6*l) =
    23749884*(l:ℝ)^3 + 112795344*(l:ℝ)^2 + 191312147*l + 9557650 + facePrice96 0 := by
  rw [spl96,pv96,out96]
  ring


theorem price_graph96 (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total96 N) : Upper F I 3 18326 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (400000000+|facePrice96 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total96_exact] at h
  have hm':400000000+|facePrice96 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (400000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice96 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice96 0)]

end
end Koala6979.Proof04.Twisted


end MergedGraphSeries96

section MergedGraphSeries97
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
def facePrice97 (N:ℕ) : ℝ :=
  ∑h∈range 6,ds91 count4 (front 21 11 h + N • tx 21 11) (q6 21 11)
def prof97 (N h:ℕ) : ℝ :=
  sq count4 (base 21 11 N h) (6 • px 21 11) (q6 21 11)
def total97 (N:ℕ) :=
  sq (num (step 21 11) N) (boost 21 11 N) (6 • graphCap 21 11) (6 • firstCap 21 11)

theorem spl97 (N:ℕ) : total97 N = facePrice97 N + ∑h∈range (N+1),prof97 N h := by
  have f:6 • firstCap 21 11=floor (q6 21 11):=by
    funext i;fin_cases i <;>rfl
  have hj:7≤11 := by decide
  have hjb:11≤21+1 := by decide
  rw [total97,f,show 6 • graphCap 21 11=gx 21 11 by rfl,ds_diff91,
    ds_sum91 _ (packed_plus hj hjb N),ds_sum91 _ (packed hj hjb N)]
  rw [show (boost 21 11 N) 2=N by rfl,show (boost 21 11 N+gx 21 11) 2+1=6+(N+1) from
    show N+6+1=6+(N+1) by omega,sum_range_add,add_sub_assoc,← sum_sub_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun h hh=>?_
    rw [front_cut hj hjb N h (mem_range.mp hh)]
  · refine sum_congr rfl fun h hh=>?_
    rw [tail_cut hj hjb N h (Nat.le_of_lt_succ (mem_range.mp hh)),prof97,ds_diff91]
    rfl


private theorem px97 (l h:ℕ) (hh:h≤6*l):
    prof97 (6*l) h =
    fee897 ((base 21 11 (6*l) h) 0) ((base 21 11 (6*l) h) 1) := by
  exact price897 _ (base_cone (by decide:7≤11) (by decide:11≤21+1) h hh)

private theorem left97 (l h:ℕ) (hh:h≤3*l) :
    prof97 (6*l) h =
        12992*(h:ℝ)^2 - 575712*h*(l:ℝ) - 892232*h +
        5404320*(l:ℝ)^2 + 15447168*l + 11518516 := by
  rw [px97 l h (by omega)]
  have he : base 21 11 (6*l) h 0=120*l+126-h ∧ base 21 11 (6*l) h 1=54*l-4*h:=by
    change 6*l*20+126-(h+(2*h+6*l-2*(6*l))*19)=_ ∧
      6*l*9-(4*h+(2*h+6*l-2*(6*l))*5)=_
    omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee897
  ring

private theorem right97 (l h:ℕ) (hh:h<3*l) :
    prof97 (6*l) (3*l+1+h) =
        421568*(h:ℝ)^2 - 2529408*h*(l:ℝ) - 3413688*h +
        3794112*(l:ℝ)^2 + 10241064*l + 7683260 := by
  rw [px97 l _ (by omega)]
  let i:=3*l+1+h
  have he : base 21 11 (6*l) i 0=117*l+87-39*h ∧ base 21 11 (6*l) i 1=42*l-(14*h+14):=by
    change 6*l*20+126-(i+(2*i+6*l-2*(6*l))*19)=_ ∧
      6*l*9-(4*i+(2*i+6*l-2*(6*l))*5)=_
    unfold i;omega
  rw [he.1,he.2,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee897
  ring

private theorem sum97 (n:ℕ) (f:ℕ→ℝ) (A B C:ℝ)
    (hf:∀h<n, f h = A*(h:ℝ)^2+B*h+C) :
    ∑h∈range n,f h = (n:ℝ)*(A*((n:ℝ)-1)*(2*(n:ℝ)-1)/6+B*((n:ℝ)-1)/2+C) := by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun h hh=>hf h (by omega)),hf n (by omega)]
    push_cast
    ring

private theorem out97 (l:ℕ) :
    ∑h∈range (6*l+1),prof97 (6*l) h =
    17533296*(l:ℝ)^3+64184328*(l:ℝ)^2+77051960*l+11518516:=by
  rw [show 6*l+1=3*l+1+3*l by omega, sum_range_add]
  rw [sum97 (3*l+1) _ 12992 (-575712*l-892232) (5404320*(l:ℝ)^2+15447168*l+11518516)
    (by intro h hh;rw [left97 _ _ (by omega)];ring)]
  rw [sum97 (3*l) (fun h=>prof97 (6*l) (3*l+1+h)) 421568 (-2529408*l-3413688)
    (3794112*(l:ℝ)^2+10241064*l+7683260) (by intro h hh;rw [right97 _ _ hh];ring)]
  push_cast
  ring


private theorem extra97 (l h:ℕ) (hh:h<6) :
    ds91 count4 (front 21 11 h + (6*(l+1)) • tx 21 11) (q6 21 11) -
      ds91 count4 (front 21 11 h + (6*l) • tx 21 11) (q6 21 11) =
    13296*(h:ℝ)^2 - 612036*h*(l:ℝ) - 1717257*h +
    5839290*(l:ℝ)^2 + 31754835*l + 44059560 := by
  rw [Nat.mul_succ,add_smul,←add_assoc, ←ds_diff91]
  let T:=front 21 11 h + (6*l) • tx 21 11
  have x:T 0=252-h+120*l := by change 252-h+6*l*20=_;omega
  have y:T 1=72-4*h+54*l := by change 72-4*h+6*l*9=_;omega
  have hp:=price997 T (by omega)
  change sq count4 T (6 • ![20,9]) (6 • ![21,11]) = _
  rw [hp,x,y,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  unfold fee997
  ring


private theorem pv97 (l:ℕ) : facePrice97 (6*l) =
    11678580*(l:ℝ)^3 + 73156365*(l:ℝ)^2 + 154494840*l + facePrice97 0 := by
  induction l with
  | zero=>norm_num
  | succ l ih =>
    have step : facePrice97 (6*(l+1)) - facePrice97 (6*l) =
        ∑ h∈range 6, (13296*(h:ℝ)^2 - 612036*h*(l:ℝ) - 1717257*h +
          5839290*(l:ℝ)^2 + 31754835*l + 44059560) := by
      unfold facePrice97
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun h hh=>extra97 l h (mem_range.mp hh)
    norm_num [Finset.sum_range_succ] at step
    push_cast
    linarith only [step,ih]

theorem total97_exact (l:ℕ) : total97 (6*l) =
    29211876*(l:ℝ)^3 + 137340693*(l:ℝ)^2 + 231546800*l + 11518516 + facePrice97 0 := by
  rw [spl97,pv97,out97]
  ring


theorem price_graph97 (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    (bound:∀ N:ℕ,6^2 * (H F I N:ℝ) ≤ total97 N) : Upper F I 3 22541 := by
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt (500000000+|facePrice97 0|)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [total97_exact] at h
  have hm':500000000+|facePrice97 0| < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_right (show (500000000:ℝ)<l by
    linarith only [hm',abs_nonneg (facePrice97 0)]) (show 0<(l:ℝ)^2 by positivity)
  have he:0<(l:ℝ)^3*ε:=by positivity
  have hs2:=mul_le_mul_of_nonneg_right hl hl'.le
  have h3:0<(l:ℝ)^3:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hm',hs,he,hs2,hl,h3,le_abs_self (facePrice97 0)]

end
end Koala6979.Proof04.Twisted


end MergedGraphSeries97
