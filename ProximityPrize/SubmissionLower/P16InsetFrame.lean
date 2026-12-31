import ProximityPrize.SubmissionLower.P16HingeStack
import ProximityPrize.SubmissionLower.P16DoubleTangent

set_option linter.all false
set_option Elab.async false

section UnitInsetFrame
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset
variable {C R E f B J i j t b : Nat}

structure Phase (C R E f J : Nat) : Prop where
  bound : R ≤ C
  less : E ≤ C
  set : f ≤ C
  pos : 0 < f
  first : f + min E (f-1) ≤ J
  last : J ≤ f + min E f


theorem advance (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b j) (hp : ¬ Seat C R E f (J-1) i b j) :
    f+J ≤ j := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs hp
  apply Classical.byContradiction
  intro h
  apply hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.steps (h : Phase C R E f J) :
    0 < J ∧ f ≤ J ∧ J ≤ 2*f ∧ f+min E (f-1) ≤ J ∧ f = max ((J+1)/2) (J-E) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  omega

theorem Phase.lower (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b (f+J+t)) :
    t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t := by
  have hx := h.steps
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  unfold brim
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Phase.accept (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t ≤ i) (hu : b ≤ brim R f J t) :
    Seat C R E f J i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.previous (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t < i) (hu : b < brim R f J t) :
    Seat C R E f (J-1) i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem edge (h : Phase C R E f J) (hb : b ≤ R+2*f) :
    Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j ↔
      ∃ t, j=f+J+t ∧ t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t ∧
        (b = brim R f J t ∨ i=f+t) := by
  constructor
  · rintro ⟨hs,hp⟩
    have he := advance h hb hs hp
    obtain ⟨t,rfl⟩ : ∃ t, j=f+J+t := ⟨j-(f+J),by omega⟩
    obtain ⟨ht,hz,hi,hu⟩ := h.lower hb hs
    refine ⟨t,rfl,ht,hz,hi,hu,?_⟩
    apply Classical.byContradiction
    intro hn
    exact hp (h.previous ht hz (by omega) (by omega))
  · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
    refine ⟨h.accept ht hz hi hu,?_⟩
    intro hp
    have hx := h.steps
    simp only [Seat] at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hp
    unfold brim at he
    omega

theorem Phase.width (h : Phase C R E f J) (ht : t ≤ R) :
    brim R f J t ≤ R+2*f ∧
    brim R f J t + 2*t + 2*J = min (R+f+t+2*J) (2*R+2*f+J) := by
  have hx := h.steps
  unfold brim
  omega


theorem Phase.count {d : ℕ} (hr : R≤2*E+9*d) (hC : 2 ≤ C) (h : Phase C R E f J) (ht : t ≤ R) (hz : J+t ≤ C+R) :
    2*(2*f+J+2*t) ≤ 3*(2*C+R+3*d) ∧
    brim R f J t + (C-f) + (f+t) ≤ 2*(2*C+R) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim
  omega



def low (R E t : ℕ) := min R (E+t)
def pad (R E t : ℕ) := R-(E+t)

theorem tally (h : Phase C R E f J) (ht : t≤R) {m : ℕ} (hm : 2*f+J+2*t≤m) :
    brim R f J t + (m-(f+J+t)+1)-(f+t) =
      gross (m+pad R E t) (low R E t) t J := by
  have hh := h.steps
  unfold brim gross pad low
  omega

variable {a d m : ℕ}
theorem cap_tally (hr : R≤2*E+9*d) (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R) (ha : 2*(2*C+R+3*d) ≤ a)
    (hm : 3*(2*C+R+3*d) ≤ 2*m) (hC : 2 ≤ C) :
    brim R f J t +
        ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1) - (f+t)) =
      payout a (m+pad R E t) (C+d) (low R E t) J t := by
  have hy := h.count hr hC ht hz
  have h₁ : 2*f+J+2*t ≤ m := by omega
  have h₂ : brim R f J t+(C-f)+d+(f+t) ≤ a := by omega
  rw [tally_two C d a f J m t _ h.set h₂ h₁,
    tally h ht h₁]
  rfl

section
variable {a m C R E d f B J i j t b : ℕ}


theorem in_wedge (hr : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (⟨t,b,i⟩ : Point) ∈ wedge a m C R d f J ↔
      t≤R ∧ J+t≤C+R ∧ b ≤ brim R f J t ∧ f+t ≤ i ∧
      (b = brim R f J t ∨ i=f+t) ∧ i ≤ a-b-(C-f)-d ∧ i+(f+J+t)≤m := by
  simp only [wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
  by_cases ht : t≤R
  · by_cases hz : J+t≤C+R
    · have hx := h.count hr hC ht hz
      generalize brim R f J t = B at *
      split <;> omega
    · simp [hz]
  · simp [ht]


theorem steps_wedge (hr₀ : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (stepsAt a m C R E d f J).card = (wedge a m C R d f J).card := by
  symm
  refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
  · rintro ⟨t,b,i⟩ hx
    obtain ⟨ht,hz,hb,hi,he,h₁,h₂⟩ := (in_wedge hr₀ h hC ha hm).mp hx
    have hb' := hb.trans (h.width ht).1
    exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,hi,hx,hj⟩ := in_steps.mp hx
    obtain ⟨t,rfl,ht,hz,hr,hu,he⟩ := (edge h hb).mp hx
    simp only [fromPoint,Nat.add_sub_cancel_left]
    have hpos := h.pos
    exact (in_wedge hr₀ h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
  · rintro ⟨t,b,i⟩ _
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,_,hx,_⟩ := in_steps.mp hx
    obtain ⟨t,rfl,_⟩ := (edge h hb).mp hx
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]


def saving (a m P C R E J : ℕ) :=
  ∑ t ∈ (range (R+1)).filter (fun t => J+t≤C+R), payout a (m+pad R E t) P (low R E t) J t

theorem slice_fee (hr₀ : R≤2*E+9*d) (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + saving a m (C+d) C R E J := by
  rw [slice_step,steps_wedge hr₀ h hC ha hm,wedge,card_sigma,saving]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hr,hz⟩ := mem_filter.mp ht
  rw [stair_card]
  exact cap_tally hr₀ h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC


end

section
variable {a m C R E d f B J i j t b : ℕ}

def before (a m P C R E J : ℕ) :=
  ∑ j ∈ range J, saving a m P C R E (j+1)

theorem bump_total (hC : 2≤C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) + before a m (C+d) C R E (budget E f) =
    slice a m C R E d (f+1) (budget E (f+1)) + before a m (C+d) C R E (budget E (f+1)) := by
  rw [bump hf]
  have hj : ∀ j, budget E f≤j → j<budget E (f+1) →
      slice a m C R E d (f+1) j =
      slice a m C R E d (f+1) (j+1) + saving a m (C+d) C R E (j+1) := by
    intro j hl hu
    have phase : Phase C R E (f+1) (j+1) := by
      unfold budget at hl hu
      exact ⟨he.2,he.1,by omega,by omega,by omega,by omega⟩
    have hg := slice_fee hr phase hC ha hm
    rw [Nat.add_sub_cancel] at hg
    exact hg
  have hx := hj _ le_rfl (by unfold budget;omega)
  have hp : ∀ j, before a m (C+d) C R E (j+1) =
      before a m (C+d) C R E j + saving a m (C+d) C R E (j+1) := fun j => sum_range_succ _ _
  have h₀ : budget E (f+1)=budget E f+1 ∨ budget E (f+1)=budget E f+2 := by
    unfold budget;omega
  rcases h₀ with h | h
  · rw [h,hp,hx];omega
  · have hy := hj (budget E f+1) (by omega) (by omega)
    rw [h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega

theorem total_step (hC : 2≤C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    total a m C R E d + before a m (C+d) C R E (budget E C) =
      total a m (C-1) (R+2) E d + slice a m C R E d 0 0 := by
  let G := fun j => before a m (C+d) C R E (budget E j)
  let B := fun j => slice a m (C-1) (R+2) E d j (budget E j)
  let F := fun j => slice a m C R E d j (budget E j)
  have aux : ∀ n≤C, (∑ i ∈ range n, F (i+1)) + G n = ∑ i ∈ range n, B i := by
    intro n
    induction n with
    | zero => intro _;simp [G,budget,before]
    | succ n ih =>
      intro hn
      have hi : B n + G n = F (n+1) + G (n+1) := bump_total hC hr he ha hm hn
      specialize ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have h := aux C le_rfl
  have h0 : budget E 0=0 := by simp [budget]
  unfold total
  rw [sum_range_succ',show C-1+1=C by omega,h0]
  change (∑ i ∈ range C,F (i+1)) + _ + G C = (∑ i ∈ range C,B i) + _
  omega

theorem before_formula (he : E ≤ C) (a m P : ℕ) :
    before a m P C R E (budget E C) =
      ∑ t ∈ range (R+1), ∑ x ∈ range (C+low R E t-t), payout a (m+pad R E t) P (low R E t) (x+1) t := by
  unfold before saving
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  rw [←sum_filter]
  have h : (range (budget E C)).filter (fun j => j+1+t ≤ C+R) = range (C+low R E t-t) := by
    ext j
    simp only [mem_filter,mem_range,budget,low]
    omega
  rw [h]
end

section
variable {a m C R E d f B J i j t b n v P : ℕ}

def countAt (a m C R E d : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+low R E t-t), payout a (m+pad R E t) (C+d) (low R E t) (i+1) t

def unsigned (m C R E : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+low R E t-t), gross (m+pad R E t) (low R E t) t (i+1)

def tailLoss (a m P R E : ℕ) := ∑ t ∈ range (R+1), loss (low R E t-t) (m+P+R-(a+2*t))

theorem low_change (hC : 2 ≤ C) (hr : R≤2*E+9*d) (he : E≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (h₀ : m+d+(R-E)≤a+C) :
    total a m C R E d + unsigned m C R E + tailLoss a m (C+d) R E =
      total a m (C-1) (R+2) E d + whole m R := by
  have h := total_step hC hr he ha hm
  rw [before_formula he.1,origin_total] at h
  let O := fun t => triangle (m+(C+d)+R-(a+2*t)-1)
  have h₁ : countAt a m C R E d + (∑ t ∈ range (R+1),O t) =
      unsigned m C R E + tailLoss a m (C+d) R E := by
    unfold countAt unsigned tailLoss O
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hg : m+pad R E t+(C+d)+low R E t=m+(C+d)+R := by unfold pad low;omega
    rw [←hg]
    apply row_adjust <;> simp only [pad,low] at * <;> omega
  have h₂ : (∑ t ∈ range (R+1),head a m (C+d) R t) + (∑ t ∈ range (R+1),O t) =
      whole m R := by
    rw [←sum_add_distrib,whole]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact first_row (by omega) (by omega) (by omega)
  unfold countAt at h₁
  rw [Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end

section
variable {m C E R n U : ℕ}

theorem correct_sum (A B : ℤ) (n : ℕ) :
    6 * ∑ t ∈ range n, (B-(t:ℤ))*(A-2*t) =
      (n:ℤ)*(6*B*A-3*(A+2*B)*(n-1)+2*(n-1)*(2*(n:ℤ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem signed_inset (hm : 3*(2*C+R)≤2*m) (hc : R≤C) (hU : U=R-E) :
    6*((whole m R:ℤ)-unsigned m C R E) = sumPoly m C R (R+1) +
      (U:ℤ)*(U+1)*(3*((m:ℤ)-C-E)-2*((U:ℤ)-1)) := by
  have hh : (Hinge.unsigned m C R:ℤ) - unsigned m C R E =
      ∑ t ∈ range U, ((U:ℤ)-t)*(m-(C:ℤ)-E-2*t) := by
    let f := fun (t:ℕ) => quad m C R t - quad (m+pad R E t:ℕ) C (low R E t) t
    have hu : U ≤ R+1 := by omega
    have hs : ∑ t ∈ range U,f t = ∑ t ∈ range (R+1),f t := by
      refine sum_subset (range_mono hu) ?_
      intro t _ ht
      rw [mem_range] at ht
      have hv : low R E t=R := by unfold low;omega
      have hw : pad R E t=0 := by unfold pad;omega
      simp [f,hv,hw]
    rw [show (Hinge.unsigned m C R:ℤ) - unsigned m C R E =
        ∑ t ∈ range (R+1),f t by
      unfold unsigned Hinge.unsigned
      rw [Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      dsimp only [f]
      rw [Nat.cast_sum,Nat.cast_sum,gross_sum hm hc (by omega),
        gross_sum (by unfold low pad;omega) (by unfold low;omega) (by unfold low;omega)],←hs]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hv : low R E t=E+t := by unfold low;omega
    have hw : pad R E t=U-t := by unfold pad;omega
    dsimp only [f]
    rw [hv,hw,Nat.cast_add,Nat.cast_add,Nat.cast_sub (le_of_lt ht),hU,Nat.cast_sub (by omega : E≤R)]
    unfold quad
    ring
  have hg := signed_layer hm hc
  rw [show (whole m R:ℤ)-unsigned m C R E=(whole m R:ℤ)-Hinge.unsigned m C R+
      ((Hinge.unsigned m C R:ℤ)-unsigned m C R E) by ring,mul_add,hg,hh,correct_sum]
  ring
end


end Pine71.Hinge.Inset
end
end UnitInsetFrame

section UnitInsetStack
set_option autoImplicit false
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset Contact
variable {a w k p m d n R P : ℕ}

def tail (a m P R k : ℕ) := ∑ d ∈ range (min R k+1),tailLoss a m P (R-d) (k-d)

def added (m P k U d : ℤ) := U*(U+1)*(3*(m-P-k+2*d)-2*(U-1))

theorem change_d (hw : w = 2*P+R) (hk : R≤P ∧ 2*k+2≤P) (hr : R≤2*k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m+k+R≤a+P ∧ m≤a) (hd : d≤min R k) :
    6*((face a w k P m d:ℤ) - face a w k (P-1) m d + tailLoss a m P (R-d) (k-d)) =
      sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ) + added m P k (R-k:ℕ) d := by
  have h := low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h
  have hx := signed_inset (C:=P-d) (R:=R-d) (E:=k-d) (m:=m) (U:=R-k)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : d≤k),Nat.cast_sub (by omega : d≤P),
    show (m:ℤ)-(P-d)-(k-d)=m-(P:ℤ)-k+2*d by ring] at hx
  rw [Nat.cast_sub (by omega : d≤P),added]
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg]
  omega

theorem added_sum (m P k U n : ℕ) :
    (∑ d ∈ range n, added m P k U d) =
      (n:ℤ)*U*(U+1)*(3*((m:ℤ)-P-k+(n-1))-2*((U:ℤ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,added]
    ring

def extraStep (m P k U : ℤ) :=
  2*(k+1)*U*(U+1)*(3*(m-P)-2*(U-1)) - stepPoly m (P-k-1) (U-1)

theorem change_p (hw : w = 2*P+R) (hk : R≤P ∧ 2*k+2≤P) (hr : R≤2*k)
    (ha : 2*w≤a) (hm : 3*w≤2*m) (hm' : m+k+R≤a+P ∧ m≤a) :
    12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R k) =
      stepPoly m P R + extraStep m P k (R-k:ℕ) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (min R k+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (min R k+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  rw [hu,tail,Nat.cast_sum,←sum_add_distrib,show (12:ℤ)=2*6 by rfl,
    mul_assoc,mul_sum (range (min R k+1)) _ (6:ℤ)]
  unfold g
  rw [sum_congr rfl fun d hd => change_d hw hk hr ha hm hm' (Nat.le_of_lt_succ (mem_range.mp hd)),
    sum_add_distrib,mul_add,series_step hk.1 (by omega),added_sum,partialPoly,extraStep]
  by_cases ht : R≤k
  · rw [min_eq_left ht,Nat.sub_eq_zero_of_le ht,Nat.cast_zero,Nat.cast_succ]
    unfold stepPoly
    ring
  rw [min_eq_right (by omega : k≤R),Nat.cast_sub (by omega : k≤R),Nat.cast_succ]
  unfold stepPoly
  ring

def primitive (w m k r : ℤ) :=
  let v := w-3*k-2
  let c₀ := -6*m^2+6*m*v-10*m-3*v^2+2*(k+1)*(6*m-3*w+3*k+4)
  let c₁ := -2*m+6*w-20*k-10
  r*(r+2)*(30*c₀+20*(r+1)*(c₀+c₁)+15*r*(r+2)*(c₁-7)-28*(r+1)*(3*r^2+6*r-4))

def change (w p k m : ℕ) :=
  if 2*p≤w-k then atEnd (w-k) p (primitive w m k) / 240 else 0

def extraRun (w p k m : ℕ) :=
  ∑ i ∈ range (w/2-p),extraStep m (p+1+i:ℕ) k (w-2*(p+1+i)-k:ℕ)

theorem change_eq (hk : k≤w) (m p : ℕ) : change w p k m = extraRun w p k m := by
  have hh : extraRun w p k m =
      ∑ i ∈ range ((w-k)/2-p),extraStep m (p+1+i:ℕ) k (w-k-2*(p+1+i):ℕ) := by
    unfold extraRun
    simp_rw [show ∀ i, w-2*(p+1+i)-k=w-k-2*(p+1+i) from fun i => by omega]
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.sub_eq_zero_of_le (by omega : w-k≤2*(p+1+i)),Nat.cast_zero]
    unfold extraStep stepPoly
    ring
  rw [hh,change]
  split
  · rename_i hp
    have hg := boundary (w:=w-k) (fun P R => extraStep m P k R)
      (primitive w m k) 240 (by
        intro P R h
        have he : (w:ℤ)=2*P+R+k := by omega
        unfold primitive extraStep stepPoly
        rw [he]
        ring) hp
    rw [←hg]
    omega
  rw [show (w-k)/2-p=0 by omega,range_zero,sum_empty]

def correction (a w k p m : ℕ) :=
  ∑ i ∈ range (w/2-p), tail a m (p+1+i) (w-2*(p+1+i)) k

structure Scope (a w k p m : ℕ) : Prop where
  size : 2*w≤a
  lo : 3*w≤2*m
  hi : m≤a
  room : w≤3*p ∧ 2*k+2≤p
  cut : 2*p≤w
  depth : w≤2*p+2*k
  narrow : m+k+w≤a+3*p

theorem bill_run (h : Scope a w k p m) (hn : n≤w/2-p) :
    12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
        ∑ i ∈ range n,(tail a m (p+1+i) (w-2*(p+1+i)) k:ℤ)) =
      (∑ i ∈ range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)) +
      ∑ i ∈ range n,extraStep m (p+1+i:ℕ) k (w-2*(p+1+i)-k:ℕ) := by
  rcases h with ⟨ha,hm,hm',hk,hp,hr,hl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have h := change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
      (by omega : w=_) (by omega) (by omega) ha hm (by omega)
    rw [show p+1+n-1=p+n by omega] at h
    rw [sum_range_succ,sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
    omega

theorem bill_closed (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) = 12*cost a w k m - (rebate w p m + change w p k m) + 12*correction a w k p m := by
  have he := bill_run h (n:=w/2-p) le_rfl
  rcases h with ⟨ha,hm,hm',hk,hp,hr,hl⟩
  rw [show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
  rw [rebate_eq hp,change_eq (by omega : k≤w)]
  unfold refund extraRun correction
  rw [Nat.cast_sum]
  omega

variable {v y j b : ℕ}

theorem loss_dec (h : v≤y) (n : ℕ) : loss y n ≤ loss v n := by
  apply sum_le_sum
  intro i _
  unfold pulse drop
  omega

theorem tail_change (hv : m+P+R≤a+v) (hy : m+P+R+1≤a+k+y)
    (hp : 3≤P) (hk : 2≤k) (hb : b≤a) (hj : j≤m) :
    tail a m P R k ≤ tail (a-b) (m-j) (P-3) R (k-2) +
      (triangle (R+1)*(v*(j+3-b)) + (2*(R+1))*triangle (y-1)) := by
  let f := fun d t => loss (low (R-d) (k-d) t-t) (m+P+(R-d)-(a+2*t))
  let g := fun d t => loss (low (R-d) (k-2-d) t-t) (m-j+(P-3)+(R-d)-(a-b+2*t))
  let X₀ := min R (k-2)+1
  let Y₀ := min R k+1-X₀
  have he : tail a m P R k = (∑ d ∈ range X₀,∑ t ∈ range (R-d+1),f d t)+
      (∑ i ∈ range Y₀,∑ t ∈ range (R-(X₀+i)+1),f (X₀+i) t) := by
    unfold tail tailLoss
    rw [show min R k+1=X₀+Y₀ by unfold Y₀ X₀;omega,sum_range_add]
  have h₀ : (∑ d ∈ range X₀,∑ t ∈ range (R-d+1),f d t) ≤
      tail (a-b) (m-j) (P-3) R (k-2)+triangle (R+1)*(v*(j+3-b)) := by
    have hc : ∑ d ∈ range X₀,(R-d+1)*(v*(j+3-b)) ≤ triangle (R+1)*(v*(j+3-b)) := by
      rw [triangle,sum_mul]
      apply le_trans _ (sum_le_sum_of_subset (f:=fun d => (R+1-d)*(v*(j+3-b)))
        (range_mono (by unfold X₀;omega : X₀≤R+1)))
      exact sum_le_sum fun d hd => by rw [mem_range] at hd; unfold X₀ at hd; rw [show R-d+1=R+1-d by omega]
    apply le_trans _ (Nat.add_le_add_left hc _)
    change _ ≤ (∑ d ∈ range X₀, ∑ t ∈ range (R-d+1),g d t) + _
    rw [←sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have ht : (R-d+1)*(v*(j+3-b))=∑ _t ∈ range (R-d+1),v*(j+3-b) := by simp
    rw [ht,←sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    unfold f g
    apply le_trans (loss_dec (v:=low (R-d) (k-2-d) t-t) (by unfold low;omega) _)
    apply le_trans (loss_lip _ _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  have h₁ : (∑ i ∈ range Y₀,∑ t ∈ range (R-(X₀+i)+1),f (X₀+i) t) ≤
      (2*(R+1))*triangle (y-1) := by
    rw [mul_assoc]
    have h : Y₀≤2 := by unfold Y₀ X₀;omega
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [show Y₀*((R+1)*triangle (y-1))=∑ _i ∈ range Y₀,(R+1)*triangle (y-1) by simp]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have hh : k ≤ X₀+i+1 := by unfold Y₀ X₀ at *;omega
    apply le_trans _ (Nat.mul_le_mul_right _ (show R-(X₀+i)+1≤R+1 by omega))
    rw [show (R-(X₀+i)+1)*triangle (y-1)=∑ _ ∈ range (R-(X₀+i)+1),triangle (y-1) by simp]
    refine sum_le_sum fun t ht => ?_
    rw [mem_range] at ht
    unfold f
    exact (loss_mono _ (by omega : m+P+(R-(X₀+i))-(a+2*t)≤y)).trans (budget_loss ..)
  rw [he,←Nat.add_assoc]
  exact Nat.add_le_add h₀ h₁

def budgetTail (a w k p m b j : ℕ) :=
  rows w p * (peak a w p m*(j+3-b)) +
  (w/2-p)*(2*(w-2*(p+1)+1)*tri (m+w-(a+k+p)-1))

theorem shift_tail (hp : 3≤p) (hk : 2≤k) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w k p m ≤ correction (a-b) (w-6) (k-2) (p-3) (m-j) +
      budgetTail a w k p m b j := by
  let L := 2*(w-2*(p+1)+1)*triangle (m+w-(a+k+p)-1)
  have he : (w/2-p)*L=∑ _i ∈ range (w/2-p),L := by simp
  rw [correction,correction,budgetTail,tri_eq,rows_eq (by omega),tower,show (w-6)/2-(p-3)=w/2-p by omega,he,sum_mul,
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
    show p-3+1+i=p+1+i-3 by omega]
  apply le_trans (tail_change (y:=m+w-(a+k+p)) (v:=peak a w p m)
    (by unfold peak;omega) (by omega) (by omega) hk hb hj)
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ (by omega)

def allowed (a w k p m : ℕ) : Bool :=
  decide (2*w≤a ∧ 3*w≤2*m ∧ m≤a ∧ (w≤3*p ∧ 2*k+2≤p) ∧ 2*p≤w ∧ w≤2*p+2*k ∧ m+k+w≤a+3*p)

theorem allowed_scope (h : allowed a w k p m=true) : Scope a w k p m := by
  simp only [allowed,decide_eq_true_eq] at h
  obtain ⟨ha,hm,hu,hk,hp,hr,hl⟩ := h
  exact ⟨ha,hm,hu,hk,hp,hr,hl⟩

def value (a w k p m : ℕ) := 12*Trim.price a w k m - (rebate w p m + change w p k m)

theorem bill_value (h : Scope a w k p m) :
    12*(bill a w k p m:ℤ) =
    value a w k p m + 12*correction a w k p m - 12*Trim.errorFix a w k m := by
  rw [bill_closed h,value]
  rcases h with ⟨ha,hm,hu,hk,hp,hr,hl⟩
  rw [Trim.price_eq ha (by omega) (by omega) (by omega)]
  ring

def approved (a w k p b m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-3) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w k p m b j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-6) (k-2) (p-3) (m-j))

theorem approved_le {δ : ℕ} (h : approved a w k p b m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-6) (k-2) (p-3) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have u := shift_tail hp hk hw hb hj
  have v := error_shift b j (by omega : 6≤w) hk a m
  omega

end Pine71.Hinge.Inset
end
end UnitInsetStack

section UnitInsetCrest
set_option autoImplicit false
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Pine71.Hinge.Inset
open Finset Contact Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.Loom Koala73.PinePivot16
open scoped Classical
variable {a w k p m d c b i R P : ℕ} {x : Shape}

variable {C U : ℕ}

def returnFee (a P U : ℤ) := U*(U+1)*(3*a+4-3*P-U)

theorem return_eq (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m)
    (hu : U=R-k) :
    6*((Hinge.countAt a m C R d:ℤ)-countAt a m C R k d) = returnFee a (C+d:ℕ) U := by
  let f := fun t : ℕ => ((U:ℤ)-t)*(2*((a:ℤ)+1-(C+d:ℕ))-2*t)
  have he : 2*((Hinge.countAt a m C R d:ℤ)-countAt a m C R k d) = ∑ t ∈ range U,f t := by
    let g := fun t => (pad R k t:ℤ)*(2*((a:ℤ)+1-(C+d:ℕ))-2*t)
    have h : ∑ t ∈ range U,f t = ∑ t ∈ range (R+1),g t := by
      refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
      · intro t ht
        have hn := (mem_sdiff.mp ht).2
        rw [mem_range] at hn
        simp [g,show pad R k t=0 by unfold pad;omega]
      · intro t ht
        rw [mem_range] at ht
        simp [g,f,show pad R k t=U-t by unfold pad;omega,Nat.cast_sub (le_of_lt ht)]
    rw [h,Hinge.countAt,countAt,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have hh (v u : ℕ) (hv : v≤R) (hv' : t≤v) (hu' : m≤u) :
        (∑ i ∈ range (C+v-t),payout a u (C+d) v (i+1) t) = (C+v-t)*(a+1-(C+d)-t) := by
      rw [show (C+v-t)*(a+1-(C+d)-t) = ∑ _i ∈ range (C+v-t),(a+1-(C+d)-t) by simp]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      unfold payout
      omega
    rw [hh R m le_rfl (by omega) le_rfl,hh (low R k t) (m+pad R k t) (by unfold low;omega)
      (by unfold low;omega) (by omega)]
    have hl : pad R k t = R-low R k t := by unfold pad low;omega
    have hv : low R k t ≤ R := by unfold low;omega
    unfold g
    rw [hl,Nat.cast_sub hv]
    push_cast [Nat.cast_sub (show t≤C+R by omega),Nat.cast_sub (show C+d≤a+1 by omega),
      Nat.cast_sub (show t≤a+1-(C+d) by omega),Nat.cast_sub (show t≤C+low R k t by omega)]
    ring
  have hh := correct_sum (2*((a:ℤ)+1-(C+d:ℕ))) U U
  unfold f at he
  rw [←he] at hh
  unfold returnFee
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination hh

theorem high_change (hc : 2≤C) (hr : R≤2*k+9*d) (he : k≤C ∧ R≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d + returnFee a (C+d:ℕ) (R-k:ℕ) := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula he.1,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (Hinge.countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,Hinge.countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row he.2 ha hm (t:=t) (by omega)
  have hi := return_eq (k:=k) he.2 ha hm (U:=R-k) rfl
  unfold Hinge.countAt countAt at *

  omega

noncomputable def band (a P R k : ℕ) (f : Shape → ℕ) :=
  ∑ d ∈ range (min R k+1), ∑ b ∈ range (R-d+1), ∑ i ∈ range (a-b-P+1),
    f (vec i b (P-d) d)

theorem pool_step (hw : w=2*P+R) (ha : w≤a) (hk : 3*k≤w ∧ k<P) (f : Shape → ℕ) :
    (∑ x ∈ pool a w k P,f x) =
      (∑ x ∈ pool a w k (P-1), f x) + band a P R k f := by
  let s := (Contact.entries a w k).filter fun x => x 2+x 3=P
  have hs : pool a w k P=pool a w k (P-1) ∪ s := by
    ext x
    by_cases hx : x ∈ Contact.entries a w k <;> simp only [s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self] <;> omega
  have hd : Disjoint (pool a w k (P-1)) s := by
    rw [disjoint_left]
    intro x hx hy
    have hx' := (inside.mp hx).2.2.2
    have hy' := (mem_filter.mp hy).2
    omega
  rw [hs,sum_union hd]
  congr 1
  let g := fun b c d => if c+d=P then ∑ i ∈ range (a+1-(b+c+d)), f (vec i b c d) else 0
  have h : Contact.rows w k g = ∑ x ∈ s,f x := by
    rw [show s=(Contact.entries a w k).filter (fun x => x 2+x 3=P) from rfl,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,band]
  let F := fun d => ∑ c ∈ range ((w-3*d)/2+1),∑ b ∈ range (w-3*d-2*c+1),g b c d
  have hh : (∑ d ∈ range (min R k+1),F d) = ∑ d ∈ range (k+1),F d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd' he
    rw [mem_range] at hd'
    simp only [mem_range] at he
    refine sum_eq_zero fun c hc => sum_eq_zero fun b _ => ?_
    rw [mem_range] at hc
    exact if_neg (by omega : ¬ c+d=P)
  rw [←hh]
  refine sum_congr rfl fun d hd' => ?_
  rw [mem_range] at hd'
  unfold F
  rw [sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
    intro c _ hc
    exact sum_eq_zero fun b _ => if_neg (by omega : ¬ c+d=P))]
  rw [show w-3*d-2*(P-d)=R-d by omega]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [g,if_pos (by omega : P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

theorem space_step (hw : w=2*P+R) (ha : w≤a) (hk : 3*k≤w ∧ k<P) (m : ℕ) :
    space a w k P 1 m = space a w k (P-1) 1 m +
      ∑ d ∈ range (min R k+1),ridge a m P (R-d) := by
  rw [space,space,pool_step hw ha hk,band]
  refine congrArg (_+·) (sum_congr rfl fun d hd =>
    sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_)
  rw [mem_range] at hd
  rw [one_mul,deg_eq]
  change m-(i+b+(P-d)+d) = m-(i+b+P)
  omega

theorem high_d (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤2*k) (hk : R≤P ∧ 2*k+2≤P)
    (hd : d≤min R k) :
    6*((face a w k P m d:ℤ)-face a w k (P-1) m d - ridge a m P (R-d)) =
      strip a P (R-d:ℕ) d + returnFee a P (R-k:ℕ) := by
  have h := high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,h,show R-d-(k-d)=R-k by omega]

theorem high_p (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤2*k) (hk : R≤P ∧ 2*k+2≤P) :
    bill a w k P m = bill a w k (P-1) m + ∑ d ∈ range (min R k+1),ridge a m P (R-d) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (min R k+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (min R k+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  have hv : 6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
      (∑ d ∈ range (min R k+1),ridge a m P (R-d) : ℕ))=0 := by
    rw [hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,
      sum_congr rfl fun d hd => high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd)),
      sum_add_distrib,strip_sum (by omega),sum_const,card_range,nsmul_eq_mul]
    unfold Hinge.primitive returnFee
    by_cases hz : R≤k
    · rw [min_eq_left hz,Nat.cast_succ,Nat.sub_eq_zero_of_le hz,Nat.cast_zero]
      ring
    rw [min_eq_right (by omega : k≤R),Nat.cast_succ,Nat.cast_sub (by omega : k≤R)]
    ring
  omega

theorem balanced (ha : 2*w≤a) (hm : a+2*w≤m) (hk : (w≤3*p ∧ 2*k+2≤p))
    (hp : 2*p≤w) (hr : w≤2*p+2*k) (h : cost a w k m ≤ columns a w k 1 m) :
    bill a w k p m ≤ space a w k p 1 m := by
  have aux : ∀ n, p≤n → 2*n≤w →
      (bill a w k n m≤space a w k n 1 m ↔ bill a w k p m≤space a w k p 1 m) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro he
      have hw : w=2*(n+1)+(w-2*(n+1)) := by omega
      have h₁ := high_p (k:=k) hw ha hm (by omega) (by omega)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h


end Pine71.Hinge.Inset
end
end UnitInsetCrest

section UnitInsetMoment
set_option autoImplicit false
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
namespace Pine71.DoubleCut
open Finset Contact Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.Loom Koala73.PinePivot16
open scoped Classical
variable {a w k p m d c b i R P z : ℕ} {x : Shape}

theorem split_pool (hk : k≤R) (hw : 3*k≤w) (ha : k≤a) (hp : k≤p) (hz : z+1=k)
    (f : Shape → ℕ) :
    (∑ x ∈ Hinge.pool a w R p, f x) =
     (∑ x ∈ Hinge.pool a w z p, f x) +
      (∑ x ∈ Hinge.pool (a-k) (w-3*k) (R-k) (p-k), f (Trim.add3 k x)) := by
  let G := (Hinge.pool a w R p).filter (fun x => k≤x 3)
  have he : Hinge.pool a w R p=Hinge.pool a w z p ∪ G := by
    ext x
    simp only [G,mem_union,mem_filter,Hinge.inside]
    omega
  have hd : Disjoint (Hinge.pool a w z p) G := by
    rw [disjoint_left]
    intro x h h'
    have := (Hinge.inside.mp h).2.2.1
    have := (mem_filter.mp h').2
    omega
  have hb (x : Shape) : Trim.add3 k x ∈ G ↔ x ∈ Hinge.pool (a-k) (w-3*k) (R-k) (p-k) := by
    have h : Trim.add3 k x 2=x 2 := by simp [Trim.add3]
    simp only [G,mem_filter,Hinge.inside,Trim.slot3,Trim.add3_degree,Trim.add3_order,h]
    omega
  rw [he,sum_union hd]
  congr 1
  symm
  refine sum_nbij' (Trim.add3 k) (Trim.sub3 k) (fun x hx => (hb x).mpr hx) ?_
    (fun x _ => Trim.sub3_add3 x k) (fun x hx => Trim.add3_sub3 x (mem_filter.mp hx).2) (fun _ _ => rfl)
  intro x hx
  rw [←hb,Trim.add3_sub3 x (mem_filter.mp hx).2]
  exact hx

structure InsetFit (a w z p : ℕ) : Prop where
  edge : 2*p+z<w
  limit : 3*(w-2*p)+3≤2*p
  full : Clipped.Fits a w (w-2*p)
  cut : Clipped.Fits (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1))

def insetCount (a w z p : ℕ) :=
  fastCount a w (w-2*p) p -
  (fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)))

theorem insetCount_eq (h : InsetFit a w z p) :
    insetCount a w z p = count a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetCount,←fastCount_eq (by omega) hp (by omega) hf,
    ←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceCount
  simp only [faceCount,sum_const,smul_eq_mul,mul_one] at h
  unfold count
  rw [h,Nat.add_sub_cancel]


def insetDegree (a w z p : ℕ) :=
  fastDegree a w (w-2*p) p -
  (fastDegree (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) + fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) * (z+1))

theorem insetDegree_eq (h : InsetFit a w z p) :
    insetDegree a w z p = degree a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetDegree,←fastDegree_eq (by omega) hp (by omega) hf,
    ←fastDegree_eq (by omega) (by omega) (by omega) hc,←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceDegree
  simp only [faceDegree,Trim.add3_degree] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  unfold degree count
  rw [h,Nat.add_sub_cancel]


def insetDepth (a w z p : ℕ) :=
  fastDepth a w (w-2*p) p -
  (fastDepth (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) + fastCount (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)) * (z+1))

theorem insetDepth_eq (h : InsetFit a w z p) :
    insetDepth a w z p = depth a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetDepth,←fastDepth_eq (by omega) hp (by omega) hf,
    ←fastDepth_eq (by omega) (by omega) (by omega) hc,←fastCount_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl faceDepth
  have hf (x : Shape) : faceDepth (Trim.add3 (z+1) x)=faceDepth x+(z+1) := by
    simp [faceDepth,Trim.add3,Nat.add_assoc]
  simp only [hf] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  unfold faceDepth at h
  unfold depth count
  rw [h,Nat.add_sub_cancel]


def insetPoles (a w z p : ℕ) :=
  fastPoles a w (w-2*p) p -
  (fastPoles (a-(z+1)) (w-3*(z+1)) (w-2*p-(z+1)) (p-(z+1)))

theorem insetPoles_eq (h : InsetFit a w z p) :
    insetPoles a w z p = poles a w z p := by
  obtain ⟨he,hp,hf,hc⟩ := h
  have ha := hf.tall
  have hh := hf.deep
  rw [insetPoles,←fastPoles_eq (by omega) hp (by omega) hf,
    ←fastPoles_eq (by omega) (by omega) (by omega) hc]
  have h := split_pool (k:=z+1) (R:=w-2*p) (a:=a) (w:=w) (p:=p)
    (by omega) (by omega) (by omega) (by omega) (z:=z) rfl facePoles
  have hf (x : Shape) : facePoles (Trim.add3 (z+1) x)=facePoles x := by
    simp [facePoles,Trim.add3]
  simp only [hf] at h
  unfold facePoles at h
  unfold poles
  rw [h,Nat.add_sub_cancel]

end Pine71.DoubleCut
end
end UnitInsetMoment
