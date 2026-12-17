import ProximityPrize.SubmissionLower.Proof04Ranks
namespace Koala6979.Proof04
noncomputable section
open Part23 Finset
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
def count4 (t:Caps 2) : ℝ := ((four.count t):ℝ)

private abbrev Layer (B J : ℕ) :=
  Σ z : Fin (J/3+1), Σ y : Fin ((J-3*z.val)/2+1),
     Σ x : Fin (J-3*z.val-2*y.val+1), Fin (B-(x.val+y.val+z.val)+1)

private theorem coord91 (t:Caps 2) (m:Fin 4 →₀ ℕ) :
    m∈(four.finite_lattice t).toFinset ↔
      m 0+m 1+m 2+m 3≤t 0 ∧ m 1+2*m 2+3*m 3≤t 1 := by
  rw [Set.Finite.mem_toFinset]
  constructor
  · intro hm
    have h0:=hm 0
    have h1:=hm 1
    norm_num [four,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul] at h0 h1
    omega
  · intro h i
    fin_cases i <;> norm_num [four,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul] <;> omega

private def coordEquiv (t:Caps 2) (ht:t 1≤t 0) :
    (four.finite_lattice t).toFinset ≃ Layer (t 0) (t 1) where
  toFun e := by
    obtain ⟨hb,hj⟩:=(coord91 _ _).mp e.property
    exact ⟨⟨e.val 3,by omega⟩,⟨e.val 2,by dsimp; omega⟩,⟨e.val 1,by dsimp; omega⟩,⟨e.val 0,by dsimp; omega⟩⟩
  invFun e := by
    rcases e with ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩,⟨u,hu⟩⟩
    refine ⟨Finsupp.equivFunOnFinite.symm ![u,x,y,z], (coord91 _ _).mpr ?_⟩
    change u+x+y+z≤t 0 ∧ x+2*y+3*z≤t 1
    dsimp at hx hy hu
    omega
  left_inv e := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩,⟨u,hu⟩⟩
    rfl

private def layer91 (B:ℝ) (J:ℕ) : ℝ :=
  ∑ y ∈ range (J/2+1), ∑ x ∈ range (J-2*y+1), (B+1-x-y)

private def count91 (B:ℝ) (J:ℕ) : ℝ :=
  ∑ z ∈ range (J/3+1), layer91 (B-z) (J-3*z)

private theorem eq91 (t:Caps 2) (ht:t 1≤t 0) : count4 t=count91 (t 0) (t 1) := by
  unfold count4 Weights.count
  rw [← Fintype.card_coe,Fintype.card_congr (coordEquiv t ht)]
  unfold Layer count91
  simp only [Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun z =>
        ∑ y : Fin ((t 1-3*z)/2+1), ∑ x : Fin (t 1-3*z-2*y.val+1),
        ((t 0-(x.val+y.val+z)+1:ℕ):ℝ))]
  apply sum_congr rfl
  intro z hz
  rw [Fin.sum_univ_eq_sum_range (fun y =>
        ∑ x : Fin (t 1-3*z-2*y+1), ((t 0-(x.val+y+z)+1:ℕ):ℝ))]
  unfold layer91
  apply sum_congr rfl
  intro y hy
  rw [Fin.sum_univ_eq_sum_range (fun x => ((t 0-(x+y+z)+1:ℕ):ℝ))]
  apply sum_congr rfl
  intro x hx
  simp only [mem_range] at hx hy hz
  rw [Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem lin91 (B:ℝ) (n:ℕ) :
    ∑ i ∈ range (n+1), (B-i) = (n+1:ℝ)*(B-n/2) := by
  have h : (∑ i ∈ range (n+1), (i:ℝ))*2 = (n+1:ℝ)*n := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ range (n+1), i)*2=(n+1)*n by rw [sum_range_id_mul_two]; simp)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith

private def band91 (B J r:ℝ) := ((J+2)^2-r)/4*(B+1-J/2)
private theorem layer91_eq (B:ℝ) (J:ℕ) :
    layer91 B J=band91 B J (J%2:ℕ) := by
  calc
    layer91 B J =
        ∑ y ∈ range (J/2+1), (2*((J:ℝ)/2+1/2-y)*(B+1-J/2)) := by
          apply sum_congr rfl
          intro y hy
          rw [mem_range] at hy
          simp_rw [show ∀ x:ℕ,B+1-x-y=(B+1-y)-x from fun _ => by ring]
          rw [lin91,Nat.cast_sub (by omega)]
          push_cast
          ring
    _ = _ := by
      simp only [← sum_mul,← mul_sum,lin91]
      unfold band91
      have j : (J:ℝ)=2*((J/2:ℕ):ℝ)+((J%2:ℕ):ℝ) := by
        exact_mod_cast (show J=2*(J/2)+J%2 by omega)
      rcases (show J%2=0 ∨ J%2=1 by omega) with z|z <;>
        rw [j,z] <;> push_cast <;> ring

private theorem next91 (B:ℝ) (J:ℕ) :
    count91 B (J+6) = count91 (B-2) J +
       band91 B (J+6) (J%2:ℕ) + band91 (B-1) (J+3) (1-((J%2:ℕ):ℝ)) := by
  unfold count91
  rw [show (J+6)/3+1=2+(J/3+1) by omega, sum_range_add]
  have e : (∑ z ∈ range (J/3+1), layer91 (B-((2+z:ℕ):ℝ)) (J+6-3*(2+z))) =
      ∑ z ∈ range (J/3+1), layer91 (B-2-z) (J-3*z) := by
    refine sum_congr rfl (fun z hz => ?_)
    rw [show J+6-3*(2+z)=J-3*z by omega]
    push_cast
    ring_nf
  rw [e,sum_range_succ,sum_range_succ]
  norm_num
  rw [layer91_eq,layer91_eq]
  have p : (((J+3)%2:ℕ):ℝ) = 1-((J%2:ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show (J+3)%2+J%2=1 by omega)
  rw [p,show (J+6)%2=J%2 by omega]
  push_cast
  ring

def poly91 (B J r:ℝ) :=
  B*(11/12*J+7/24*J^2+1/36*J^3)+ (r/48+3/4)*J-11/72*J^2-47/432*J^3-11/864*J^4
private def err91 (B:ℝ) (J:ℕ) := count91 B J-poly91 B J (J%2:ℕ)

private theorem cycle91 (B:ℝ) (J n:ℕ) :
    err91 B (J+6*n) = err91 (B-2*n) J := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    rw [show J+6*(n+1)=J+6*n+6 by omega, show B-2*((n+1:ℕ):ℝ)=B-2-2*n by push_cast; ring,
        ← ih (B-2)]
    generalize J+6*n=L
    unfold err91
    rw [next91,show (L+6)%2=L%2 by omega]
    push_cast
    unfold poly91 band91
    ring

private theorem linErr91 (B x y:ℝ) (J:ℕ) :
    err91 (B+x+y) J+err91 B J=err91 (B+x) J+err91 (B+y) J := by
  have hc : count91 (B+x+y) J+count91 B J=count91 (B+x) J+count91 (B+y) J := by
    unfold count91
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [layer91_eq,band91]
    ring
  unfold err91 poly91
  linarith only [hc]

private theorem errAdd91 (h p:Caps 2) :
    err91 ((h+6 • p) 0) ((h+6 • p) 1) =
      err91 ((h 0:ℝ)+(6*(p 0:ℝ)-2*(p 1:ℝ))) (h 1) := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cycle91]
  push_cast
  ring_nf

def plane91 (t:Caps 2) := poly91 (t 0) (t 1) (t 1%2:ℕ)
theorem square91 (h p q:Caps 2) (hh:h 1≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0) :
    sq count4 h (6 • p) (6 • q) = sq plane91 h (6 • p) (6 • q) := by
  have rep (t:Caps 2) (ht:t 1≤t 0) :
      count4 t=plane91 t+err91 (t 0) (t 1) := by
    rw [eq91 t ht]
    unfold plane91 err91
    ring
  have l : err91 ((h+6 • p+6 • q) 0) ((h+6 • p+6 • q) 1) +
      err91 (h 0) (h 1) = err91 ((h+6 • p) 0) ((h+6 • p) 1)+err91 ((h+6 • q) 0) ((h+6 • q) 1) := by
    rw [add_assoc, ← smul_add, errAdd91,errAdd91,errAdd91]
    simp only [Pi.add_apply, Nat.cast_add]
    rw [show (h 0:ℝ)+(6*(↑(p 0)+↑(q 0))-2*(↑(p 1)+↑(q 1))) =
        (h 0:ℝ)+(6*(p 0:ℝ)-2*(p 1:ℝ))+(6*(q 0:ℝ)-2*(q 1:ℝ)) by ring]
    exact linErr91 _ _ _ _
  unfold sq
  rw [rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega),
      rep h hh,rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega),
      rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega)]
  linarith only [l]

private theorem cube91 (h p q r:Caps 2) (hh:h 1≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0) (hr:r 1≤r 0) :
    cube count4 h (6 • p) (6 • q) (6 • r) = cube plane91 h (6 • p) (6 • q) (6 • r) := by
  unfold cube
  rw [square91 (h+6 • r) p q (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega) hp hq,
      square91 h p q hh hp hq]
theorem affineCube91 (h p q r:Caps 2) (hh:h 1≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0) (hr:r 1≤r 0) :
    cube count4 h (6 • p) (6 • q) (6 • r) =
    36*(p 1:ℝ)*q 1*r 1*(h 0:ℝ) +
    (36*((p 0:ℝ)*q 1*r 1+(p 1:ℝ)*q 0*r 1+(p 1:ℝ)*q 1*r 0)-
      66*(p 1:ℝ)*q 1*r 1)*(h 1:ℝ) + cube count4 0 (6 • p) (6 • q) (6 • r) := by
  rw [cube91 h p q r hh hp hq hr,cube91 0 p q r (le_refl _) hp hq hr]
  unfold cube sq plane91
  simp only [Pi.zero_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  unfold poly91
  ring
private theorem square93 (h p q:Caps 2) (hh:h 1+6≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0+1) :
    sq count4 h (6 • p) (6 • q) = sq plane91 h (6 • p) (6 • q) := by
  have rep (t:Caps 2) (ht:t 1≤t 0) :
      count4 t=plane91 t+err91 (t 0) (t 1) := by
    rw [eq91 t ht]
    unfold plane91 err91
    ring
  have l : err91 ((h+6 • p+6 • q) 0) ((h+6 • p+6 • q) 1) +
      err91 (h 0) (h 1) = err91 ((h+6 • p) 0) ((h+6 • p) 1)+err91 ((h+6 • q) 0) ((h+6 • q) 1) := by
    rw [add_assoc, ← smul_add, errAdd91,errAdd91,errAdd91]
    simp only [Pi.add_apply, Nat.cast_add]
    rw [show (h 0:ℝ)+(6*(↑(p 0)+↑(q 0))-2*(↑(p 1)+↑(q 1))) =
        (h 0:ℝ)+(6*(p 0:ℝ)-2*(p 1:ℝ))+(6*(q 0:ℝ)-2*(q 1:ℝ)) by ring]
    exact linErr91 _ _ _ _
  unfold sq
  rw [rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega),
      rep h (by omega),rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega),
      rep _ (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega)]
  linarith only [l]

private theorem cube93 (h p q r:Caps 2) (hh:h 1+6≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0+1) (hr:r 1≤r 0) :
    cube count4 h (6 • p) (6 • q) (6 • r) = cube plane91 h (6 • p) (6 • q) (6 • r) := by
  unfold cube
  rw [square93 (h+6 • r) p q (by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; omega) hp hq,
      square93 h p q hh hp hq]
def anchor93 (p q r:Caps 2) := cube plane91 0 (6 • p) (6 • q) (6 • r)

theorem affineCube93 (h p q r:Caps 2) (hh:h 1+6≤h 0) (hp:p 1≤p 0) (hq:q 1≤q 0+1) (hr:r 1≤r 0) :
    cube count4 h (6 • p) (6 • q) (6 • r) =
    36*(p 1:ℝ)*q 1*r 1*(h 0:ℝ) +
    (36*((p 0:ℝ)*q 1*r 1+(p 1:ℝ)*q 0*r 1+(p 1:ℝ)*q 1*r 0)-
      66*(p 1:ℝ)*q 1*r 1)*(h 1:ℝ) + cube plane91 0 (6 • p) (6 • q) (6 • r) := by
  rw [cube93 h p q r hh hp hq hr]
  unfold cube sq plane91
  simp only [Pi.zero_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  unfold poly91
  ring
def fee891 (x y:ℝ):ℝ := 528*x*y + 31944*x + 623*y^2 + 138479*y + 7031614
def fee991 (x y:ℝ):ℝ := 594*x*y + 37719*x + 1245*y^2/2 + 300081*y/2 + 8090418

theorem price891 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![19,8]) (6 • ![20,11]) = fee891 (h 0) (h 1) := by
  rw [square91 h ![19,8] ![20,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee891]
  <;> ring


theorem price991 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![19,9]) (6 • ![20,11]) = fee991 (h 0) (h 1) := by
  rw [square91 h ![19,9] ![20,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee991]
  <;> ring

def fee897 (x y:ℝ):ℝ := 528*x*y + 31944*x + 680*y^2 + 148544*y + 7493572
def fee997 (x y:ℝ):ℝ := 594*x*y + 37719*x + 1365*y^2/2 + 322449*y/2 + 8630592

theorem price897 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![20,8]) (6 • ![21,11]) = fee897 (h 0) (h 1) := by
  rw [square91 h ![20,8] ![21,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee897]
  <;> ring


theorem price997 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![20,9]) (6 • ![21,11]) = fee997 (h 0) (h 1) := by
  rw [square91 h ![20,9] ![21,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee997]
  <;> ring

def fee896 (x y:ℝ):ℝ := 528*x*y + 31944*x + 509*y^2 + 118349*y + 6107698
def fee996 (x y:ℝ):ℝ := 594*x*y + 37719*x + 1005*y^2/2 + 255345*y/2 + 7010070

theorem price896 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![17,8]) (6 • ![18,11]) = fee896 (h 0) (h 1) := by
  rw [square91 h ![17,8] ![18,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee896]
  <;> ring


theorem price996 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![17,9]) (6 • ![18,11]) = fee996 (h 0) (h 1) := by
  rw [square91 h ![17,9] ![18,11] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee996]
  <;> ring

def fee894 (x y:ℝ):ℝ := 648*x*y + 43092*x + 252*y^2 + 87624*y + 5436090
def fee994 (x y:ℝ):ℝ := 720*x*y + 50040*x + 228*y^2 + 91812*y + 6089568
theorem price894 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![13,9]) (6 • ![14,12]) = fee894 (h 0) (h 1) := by
  rw [square91 h ![13,9] ![14,12] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee894]
  <;> ring


theorem price994 (h:Caps 2) (hh:h 1≤h 0):
    sq count4 h (6 • ![13,10]) (6 • ![14,12]) = fee994 (h 0) (h 1) := by
  rw [square91 h ![13,10] ![14,12] hh (by decide) (by decide)]
  unfold sq plane91
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ a b:ℕ, (a+6*b)%2=a%2 from fun _ _ => by omega, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero]
  norm_num [poly91,fee994]
  <;> ring

end
end Koala6979.Proof04

