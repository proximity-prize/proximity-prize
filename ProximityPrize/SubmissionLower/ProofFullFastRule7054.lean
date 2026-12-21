import ProximityPrize.SubmissionLower.ProofFullBandStep7054
import ProximityPrize.SubmissionLower.ProofFullRounded7054

set_option autoImplicit false
set_option Elab.async false

section FullFastRule7054

set_option maxHeartbeats 2250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

def Fourth (F : ℕ → ℤ) := ∀ i, F (i+5) =
  5*F (i+4) - 10*F (i+3) + 10*F (i+2) - 5*F (i+1) + F i

def stencil (F : ℕ → ℤ) (n : ℕ) :=
  let a : ℤ := n
  let b := F 0
  let c := F 1-b
  let d := F 2-F 1-c
  let e := F 3-2*F 2+F 1-d
  let f := F 4-3*F 3+3*F 2-F 1-e
  a*(120*b+(a-1)*(60*c+(a-2)*(20*d+(a-3)*(5*e+(a-4)*f))))

lemma Fourth.recur (h : Fourth F) (n : ℕ) :
    stencil F (n+1) = 120*F 0 + stencil (fun i => F (i+1)) n := by
  have h5 : F 5 = 5*F 4-10*F 3+10*F 2-5*F 1+F 0 := h 0
  norm_num [stencil,h5]
  ring

lemma Fourth.eval (h : Fourth F) (n : ℕ) :
    stencil F n = 120*∑ i ∈ range n, F i := by
  induction n generalizing F with
  | zero => simp [stencil]
  | succ n ih =>
    have hh : Fourth (fun i => F (i+1)) := by
      intro i
      exact h (i+1)
    rw [h.recur,ih hh,sum_range_succ',mul_add,add_comm]

def integrate (F : ℕ → ℤ) (n : ℕ) := stencil F n / 120

lemma integral (h : Fourth F) (n : ℕ) : (∑ i ∈ range n, F i) = integrate F n := by
  rw [integrate,h.eval,Int.mul_ediv_cancel_left _ (by decide)]

def EvenFourth (F : ℕ → ℤ) := ∀ a : ℕ, Fourth (fun j => F (a+2*j))

def splitSum (F : ℕ → ℤ) (n : ℕ) :=
  integrate (fun j => F (2*j)) ((n+1)/2) + integrate (fun j => F (1+2*j)) (n/2)

lemma split_nat (F : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, F j) = (∑ j ∈ range ((n+1)/2), F (2*j)) +
        ∑ j ∈ range (n/2), F (1+2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases hn : n % 2 = 0
    · rw [show (n+1+1)/2=(n+1)/2+1 by omega,show (n+1)/2=n/2 by omega,
        sum_range_succ (f:=fun j => F (2*j)),show 2*(n/2)=n by omega]
      abel
    rw [show (n+1+1)/2=(n+1)/2 by omega,show (n+1)/2=n/2+1 by omega,
      sum_range_succ (f:=fun j => F (1+2*j)),show 1+2*(n/2)=n by omega]
    abel

lemma split_sum (h : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, F i) = splitSum F n := by
  have h₀ : Fourth (fun i => F (2*i)) := by simpa only [zero_add] using h 0
  rw [split_nat,integral h₀,integral (h 1)]
  rfl

end Fast

end
end Koala7054.Columns

end FullFastRule7054

section FullFastDegree7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

def delta (F : ℕ → ℤ) (i : ℕ) := F (i+1) - F i

def Deg (F : ℕ → ℤ) : ℕ → Prop
  | 0 => ∀ i, F (i+1) = F i
  | k+1 => Deg (delta F) k

lemma Deg.of_const (x : ℤ) (k : ℕ) : Deg (fun _ => x) k := by
  induction k generalizing x with
  | zero => exact fun _ => rfl
  | succ k ih => exact ih (x-x)

lemma Deg.shift (hf : Deg F k) : Deg (fun i => F (i+1)) k := by
  induction k generalizing F with
  | zero => exact fun i => hf (i+1)
  | succ k ih => exact ih (F:=delta F) hf

lemma Deg.add (hf : Deg F n) (hg : Deg G n) : Deg (fun i => F i + G i) n := by
  induction n generalizing F G with
  | zero => exact fun i => congrArg₂ (·+·) (hf i) (hg i)
  | succ n ih =>
    have he : delta (fun i => F i + G i) = fun i => delta F i + delta G i := by
      ext i;unfold delta;ring
    rw [Deg,he]
    exact ih hf hg

lemma Deg.sub (hf : Deg F n) (hg : Deg G n) : Deg (fun i => F i - G i) n := by
  induction n generalizing F G with
  | zero => exact fun i => congrArg₂ (·-·) (hf i) (hg i)
  | succ n ih =>
    have he : delta (fun i => F i - G i) = fun i => delta F i - delta G i := by
      ext i;unfold delta;ring
    rw [Deg,he]
    exact ih hf hg

lemma Deg.scalar (hf : Deg F n) (x : ℤ) : Deg (fun i => x * F i) n := by
  induction n generalizing F with
  | zero => exact fun i => congrArg (x * ·) (hf i)
  | succ n ih =>
    have he : delta (fun i => x*F i) = fun i => x*delta F i := by
      ext i;unfold delta;ring
    rw [Deg,he]
    exact ih hf

lemma Deg.same (hf : Deg F n) (he : ∀ i, F i = G i) : Deg G n := (funext he) ▸ hf

lemma Deg.mul (hf : Deg F n) (hg : Deg G m) :
    Deg (fun i => F i * G i) (n+m) := by
  induction n generalizing F m G with
  | zero =>
    have he : ∀ i, F 0 = F i := by
      intro i;induction i with
      | zero => rfl
      | succ i ih => exact ih.trans (hf i).symm
    rw [Nat.zero_add]
    exact (hg.scalar (F 0)).same fun i => by rw [he i]
  | succ n ih =>
    induction m generalizing G with
    | zero =>
      have he : ∀ i, G 0 = G i := by
        intro i;induction i with
        | zero => rfl
        | succ i ih => exact ih.trans (hg i).symm
      exact (hf.scalar (G 0)).same fun i => by rw [he i,mul_comm]
    | succ m jh =>
      rw [Nat.add_succ,Deg]
      have h₁ := ih (F:=delta F) hf hg.shift
      rw [Nat.add_succ,←Nat.succ_add] at h₁
      exact (h₁.add (jh (G:=delta G) hg)).same fun i => by unfold delta;ring

lemma Deg.integrable (h : Deg F 4) : Fourth F := by
  intro i
  have hh := (show Deg (delta (delta (delta (delta F)))) 0 from h) i
  simp only [delta,Nat.add_assoc] at hh
  linear_combination hh

lemma Deg.linear (a b : ℤ) : Deg (fun i : ℕ => a+b*i) 1 := by
  change ∀ i, (a+b*((↑(i+1+1 : ℕ)):ℤ))-(a+b*(↑(i+1:ℕ))) =
    (a+b*↑(i+1:ℕ))-(a+b*i)
  intro i
  push_cast
  ring

lemma Deg.more (hf : Deg F n) : Deg F (n+1) := by
  induction n generalizing F with
  | zero =>
    have he : delta F = fun _ => 0 := funext fun i => sub_eq_zero.mpr (hf i)
    rw [Deg,he]
    exact of_const _ _
  | succ n ih => exact ih (F:=delta F) hf

end Fast

end
end Koala7054.Columns

end FullFastDegree7054

section FullFastStep7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

lemma Deg.affine (hf : Deg F 1) (i : ℕ) : F i = F 0+(F 1-F 0)*i := by
  have hh (j : ℕ) : delta F j = delta F 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hf j).trans ih
  induction i with
  | zero => simp
  | succ i ih =>
    have he := hh i
    change F (i+1)-F i = F 1-F 0 at he
    push_cast
    linear_combination he+ih

lemma Deg.id : Deg (fun i : ℕ => (i:ℤ)) 1 := by simpa using linear 0 1

lemma Deg.stride (hf : Deg F 1) (a b : ℕ) :
    Deg (fun i => F (a+b*i)) 1 := by
  apply Deg.same (Deg.linear (F 0+(F 1-F 0)*a) ((F 1-F 0)*b))
  intro i
  rw [hf.affine (a+b*i)]
  push_cast
  ring

lemma Deg.move (hf : Deg F n) (a : ℕ) : Deg (fun i => F (a+i)) n := by
  induction a with
  | zero => simpa
  | succ a ih =>
    exact ih.shift.same fun i => by rw [show a+(i+1)=a+1+i by omega]

lemma Deg.halve (hf : Deg F 1) (a : ℕ) :
    Deg (fun i => F (a+2*i)/2) 1 := by
  let v := F 1-F 0
  apply (Deg.linear (F a /2) v).same
  intro i
  have he : F (a+2*i) = F a+v*i*2 := by
    rw [hf.affine (a+2*i),hf.affine a]
    unfold v
    push_cast
    ring
  rw [he,Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0)]

lemma EvenFourth.move (hf : EvenFourth F) (a : ℕ) :
    EvenFourth (fun i => F (a+i)) := by
  intro b
  simp only [←Nat.add_assoc]
  exact hf (a+b)

def hop (a b : ℤ) := (a/b + 1).toNat

lemma hop_low (hb : 0 < e) (i : ℕ) : i < hop d e ↔ e*i ≤ d := by
  have he : i < hop d e ↔ (i:ℤ) ≤ d/e := by unfold hop;omega
  rw [he,Int.le_ediv_iff_mul_le hb,mul_comm]

end Fast

end
end Koala7054.Columns

end FullFastStep7054

section FullFastClip7054

set_option maxHeartbeats 2130000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

def sectionSum (F : ℕ → ℤ) (k n : ℕ) :=
  if n = 0 then 0 else splitSum (fun i => F (k+i)) n

lemma inside (hf : EvenFourth F) (k n : ℕ) :
    (∑ i ∈ range n, F (k+i)) = sectionSum F k n := by
  rw [sectionSum]
  split
  · subst n;simp
  exact split_sum (hf.move k) _

def clip (U F : ℕ → ℤ) (n : ℕ) :=
  let a := U 0
  let b := U 1-a
  if 0 < b then
    let t := min n (hop (-a) b)
    sectionSum F t (n-t)
  else if b < 0 then sectionSum F 0 (min n (hop (a-1) (-b)))
  else if 0 < a then sectionSum F 0 n else 0

lemma at_zero (hf : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, F i) = sectionSum F 0 n := by simpa using inside hf 0 n

lemma clipping {U : ℕ → ℤ} (hx : Deg U 1) (hf : EvenFourth F) (n : ℕ) :
    (∑ i ∈ range n, if 0 < U i then F i else 0) = clip U F n := by
  simp only [clip]
  split
  next hb =>
    let t := min n (hop (-(U 0)) (U 1-U 0))
    have ht : t ≤ n := min_le_left _ _
    rw [Band.portions (G:=fun _ => 0) (H:=fun i => F (t+i)) ht, sum_const_zero,
      zero_add,inside hf]
    · intro i hi
      have hu := (hop_low (d:= -U 0) hb i).mp (lt_of_lt_of_le hi (min_le_right _ _))
      rw [if_neg (by rw [hx.affine i];omega)]
    intro i hi
    have h1 : hop (-U 0) (U 1-U 0) ≤ t+i := by unfold t at *;omega
    have hu := mt (hop_low (d:= -U 0) hb (t+i)).mpr (not_lt_of_ge h1)
    exact if_pos (by rw [hx.affine (t+i)];omega)
  split
  next hb =>
    let t := min n (hop (U 0-1) (-(U 1-U 0)))
    have ht : t ≤ n := min_le_left _ _
    have hp : 0 < -(U 1-U 0) := by omega
    rw [Band.portions (G:=F) (H:=fun _ => 0) ht,sum_const_zero,add_zero,at_zero hf]
    · intro i hi
      have hu := (hop_low (d:=U 0-1) hp i).mp (lt_of_lt_of_le hi (min_le_right _ _))
      rw [neg_mul] at hu
      exact if_pos (by rw [hx.affine i];omega)
    intro i hi
    have h1 : hop (U 0-1) (-(U 1-U 0)) ≤ t+i := by unfold t at *;omega
    have hu := mt (hop_low (d:=U 0-1) hp (t+i)).mpr (not_lt_of_ge h1)
    rw [neg_mul] at hu
    exact if_neg (by rw [hx.affine (t+i)];omega)
  have h0 : U 1-U 0 = 0 := by omega
  have he (i : ℕ) : U i = U 0 := by rw [hx.affine i,h0,zero_mul,add_zero]
  split
  next hp => simp only [he,if_pos hp,at_zero hf]
  next hp => simp [he,hp]

end Fast

end
end Koala7054.Columns

end FullFastClip7054

section FullFastFill7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

def tower (θ x y a : ℤ) :=
  let c := a*(a-1)
  12*a*Band.poly θ x + 6*y*c*(3*x*x+6*θ*x+3*θ-1)
    + 6*y*y*(x+θ)*c*(2*a-1) + 3*y*y*y*c*c

def full (θ x : ℤ) (r : ℕ) :=
  if 0 < x then tower θ x (-↑r) ((x+r-1)/r) else 0

lemma ample (θ x : ℤ) (hr : r = 1 ∨ r = 2) (hn : (x+r-1).toNat/r ≤ n) :
    Band.rampDown θ x r n = full θ x r := by
  rw [Band.rampDown,min_eq_right hn,full]
  split
  next h =>
    change tower _ _ _ ↑((x+↑r-1).toNat/r) = _
    congr 1
    rcases hr with rfl|rfl <;> norm_num <;> omega
  next h =>
    have he : (x+r-1).toNat/r = 0 := by rcases hr with rfl|rfl <;> norm_num <;> omega
    rw [he]
    simp [Band.series]

lemma fill (θ x : ℤ) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    Band.rampDown θ x r n = full θ x r - full θ (x-r*n) r := by
  let m := (x+r-1).toNat/r
  have hh := Band.down θ x hr (n+m)
  rw [sum_range_add,mul_add,Band.down θ x hr,ample _ _ hr (Nat.le_add_left _ _)] at hh
  have he : (fun i : ℕ => x-r*(↑(n+i:ℕ))) =
      (fun i : ℕ => x-r*n-r*i) := by
    ext i
    push_cast
    ring
  have hs : 12 * (∑ i ∈ range m, Band.cube θ (x-r*↑(n+i:ℕ))) =
      full θ (x-r*n) r := by
    simp_rw [show ∀ i : ℕ, x-r*↑(n+i:ℕ) = x-r*n-r*i from congrFun he]
    rw [Band.down _ _ hr,ample _ _ hr]
    unfold m
    rcases hr with rfl|rfl <;> norm_num <;> omega
  rw [hs] at hh
  exact eq_sub_of_add_eq hh

end Fast

end
end Koala7054.Columns

end FullFastFill7054

section FullFastTower7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

lemma Deg.poly (hf : Deg F 1) (hx : Deg U 1) :
    Deg (fun i => Band.poly (F i) (U i)) 3 :=
  (hx.mul (hx.add (of_const _ 1))).mul (((hf.scalar 3).add hx).sub (of_const _ 1))

lemma Deg.tower (hf : Deg F 1) (hx : Deg U 1) (ha : Deg V 1) (y : ℤ) :
    Deg (fun i => Fast.tower (F i) (U i) y (V i)) 4 := by
  have hc := ha.mul (ha.sub (of_const 1 1))
  have h₁ := (ha.scalar 12).mul (hf.poly hx)
  have h₂ := (hc.scalar (6*y)).mul
    (((((hx.scalar 3).mul hx).add ((hf.scalar 6).mul hx)).add
      (hf.scalar 3).more).sub (of_const 1 2))
  have h₃ := (((hx.add hf).scalar (6*y*y)).mul hc).mul
    ((ha.scalar 2).sub (of_const 1 1))
  have h₄ := (hc.scalar (3*y*y*y)).mul hc
  exact ((h₁.add h₂).add h₃).add h₄

lemma Deg.slope (hx : Deg U 1) (a : ℕ) (hr : r = 1 ∨ r = 2) :
    Deg (fun i => (U (a+2*i)+r-1)/r) 1 := by
  have h₁ := (hx.add (of_const (↑r) 1)).sub (of_const 1 1)
  rcases hr with rfl|rfl
  · simpa using h₁.stride a 2
  · exact h₁.halve a

def pile (F U : ℕ → ℤ) (r n : ℕ) :=
  clip U (fun i => tower (F i) (U i) (-↑r) ((U i+r-1)/r)) n

lemma pile_eq (hf : Deg F 1) (hx : Deg U 1) (hr : r = 1 ∨ r = 2) (n : ℕ) :
    (∑ i ∈ range n, full (F i) (U i) r) = pile F U r n := by
  apply clipping hx
  intro a
  exact ((hf.stride a 2).tower (hx.stride a 2) (hx.slope a hr) _).integrable

end Fast

end
end Koala7054.Columns

end FullFastTower7054

section FullFastWall7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

def rise (F U V : ℕ → ℤ) (r n : ℕ) :=
  pile F U r n - pile F (fun i => U i-r*V i) r n

def lift (F U V : ℕ → ℤ) (r n : ℕ) :=
  rise F (fun i => U i+r*(V i-1)) V r n

lemma rise_eq {N : ℕ → ℕ} (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1)
    (he : ∀ i < n, (N i:ℤ) = V i) (hr : r = 1 ∨ r = 2) :
    (∑ i ∈ range n, Band.rampDown (F i) (U i) r (N i)) = rise F U V r n := by
  rw [rise,←pile_eq hf hx hr,←pile_eq hf (hx.sub (hv.scalar (r:ℤ))) hr,←sum_sub_distrib]
  exact sum_congr rfl fun i hi => by rw [fill _ _ hr,he i (mem_range.mp hi)]

lemma lift_eq {N : ℕ → ℕ} (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1)
    (he : ∀ i < n, (N i:ℤ) = V i) (hr : r = 1 ∨ r = 2) :
    (∑ i ∈ range n, Band.rampUp (F i) (U i) r (N i)) = lift F U V r n := by
  rw [lift,←rise_eq hf (hx.add ((hv.sub (Deg.of_const 1 1)).scalar ↑r)) hv he hr]
  exact sum_congr rfl fun i hi => by rw [Band.rampUp,he i (mem_range.mp hi)]

def stripe (F U V : ℕ → ℤ) (n : ℕ) :=
  clip U (fun i => V i*Band.poly (F i) (U i)) n

lemma stripe_eq (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1) (n : ℕ) :
    (∑ i ∈ range n, V i*Band.cube (F i) (U i)) = stripe F U V n := by
  have h : EvenFourth (fun i => V i*Band.poly (F i) (U i)) :=
    fun a => ((hv.stride a 2).mul ((hf.stride a 2).poly (hx.stride a 2))).integrable
  rw [stripe,←clipping hx h]
  refine sum_congr rfl fun i _ => ?_
  split
  next hi => simp only [Band.cube,Band.poly,Int.toNat_of_nonneg hi.le]
  next hi => simp [Band.cube,Int.toNat_of_nonpos (le_of_not_gt hi)]

end Fast

end
end Koala7054.Columns

end FullFastWall7054

section FullFastSheet7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

def loc (l i : ℕ) : ℤ := ↑(l+i:ℕ)

lemma loc_deg (l : ℕ) : Deg (loc l) 1 :=
  (Deg.id.move l)

def sheet (F U V R : ℕ → ℤ) (l w n : ℕ) : ℤ :=
  rise F U V 2 n -
    (rise F (fun i => U i-loc l i-1) R 1 n +
     stripe F (fun i => U i-w-1) (fun i => 12*(V i-R i)) n)

def shelfN (q w : ℕ) := min q (w/2)+1
def shelfJ (q w : ℕ) := min (shelfN q w) (w+1-q)

lemma sheet_eval (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1) (hr : Deg R 1)
    (hn : ∀ i < n, (shelfN (l+i) w:ℤ) = V i)
    (hj : ∀ i < n, (shelfJ (l+i) w:ℤ) = R i) :
    (∑ i ∈ range n, Band.shelf (F i) (U i) (l+i) w) = sheet F U V R l w n := by
  rw [sheet,←rise_eq hf hx hv hn (Or.inr rfl),
    ←rise_eq hf ((hx.sub (loc_deg l)).sub (Deg.of_const 1 1)) hr hj (Or.inl rfl),
    ←stripe_eq hf ((hx.sub (Deg.of_const ↑w 1)).sub (Deg.of_const 1 1)) ((hv.sub hr).scalar 12),
    ←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←hj i (mem_range.mp hi),←hn i (mem_range.mp hi),
    ←Nat.cast_sub (show shelfJ (l+i) w ≤ shelfN (l+i) w from min_le_left _ _)]
  rfl

end Fast

end
end Koala7054.Columns

end FullFastSheet7054

section FullFastShelf7054

set_option maxHeartbeats 2370000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

def pull (F : ℕ → ℤ) (l i : ℕ) := F (l+i)
def once (i : ℕ) := (i:ℤ)+1

def shelved (F U : ℕ → ℤ) (D w : ℕ) :=
  let u := w/2+1
  sheet F U once once 0 w u +
  sheet (pull F u) (pull U u) (fun _ => (u:ℤ)) (fun i => (w:ℤ)+1-loc u i) u w (w+1-u) +
  sheet (pull F (w+1)) (pull U (w+1)) (fun _ => (u:ℤ)) (fun _ => 0) (w+1) w (D-w)

lemma split_at {α : Type} [AddCommMonoid α] (f : ℕ → α) (hi : i ≤ j) (hj : j ≤ n) :
    (∑ k ∈ range n, f k) = (∑ k ∈ range i, f k) + (∑ k ∈ range (j-i), f (i+k)) +
      ∑ k ∈ range (n-j), f (j+k) := by
  have eq1 : ∀ x y : ℕ, x ≤ y → (∑ k ∈ range y, f k) =
      (∑ k ∈ range x, f k) + ∑ k ∈ range (y-x), f (x+k) := by
    intro x y h
    exact (congrArg (fun b => ∑ k ∈ range b, f k) (Nat.add_sub_of_le h).symm).trans
      (sum_range_add f x (y-x))
  rw [eq1 j n hj,eq1 i j hi]

lemma shelved_eq (hf : Deg F 1) (hx : Deg U 1) (hw : w ≤ D) :
    (∑ i ∈ range (D+1), Band.shelf (F i) (U i) i w) = shelved F U D w := by
  let u := w/2+1
  have hu : u ≤ w+1 := by unfold u;omega
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  rw [split_at _ hu (Nat.succ_le_succ hw),show D.succ-(w+1)=D-w by omega]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · have h₀ (i) (hi : i < u) : (shelfN (0+i) w:ℤ) = once i := by
      simp only [shelfN,once,u] at *;omega
    have h₁ (i) (hi : i < u) : (shelfJ (0+i) w:ℤ) = once i := by
      simp only [shelfJ,shelfN,once,u] at *;omega
    simpa only [zero_add] using sheet_eval hf hx he he h₀ h₁
  · refine sheet_eval (l:=u) (w:=w) (n:=w+1-u) (hf.move u) (hx.move u) (Deg.of_const (↑u) 1)
      ((Deg.of_const ((w:ℤ)+1) 1).sub (loc_deg u)) ?_ ?_
    · intro i hi;simp only [shelfN,u] at *;omega
    intro i hi;simp only [shelfJ,shelfN,loc,u] at *;omega
  · refine sheet_eval (l:=w+1) (w:=w) (n:=D-w) (hf.move (w+1)) (hx.move (w+1)) (Deg.of_const (↑u) 1) (Deg.of_const 0 1) ?_ ?_
    · intro i hi;simp only [shelfN,u] at *;omega
    intro i hi;unfold shelfJ shelfN;omega

end Fast

end
end Koala7054.Columns

end FullFastShelf7054

section FullFastHold7054

set_option maxHeartbeats 2450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {U V R : ℕ → ℤ}

def hold (F V R : ℕ → ℤ) (l s g n : ℕ) :=
  lift F (fun _ => ↑s) V 1 n -
  lift F (fun i => (s:ℤ)-loc l i-1) V 2 n +
  (rise F (fun i => (s:ℤ)-2*V i+3*g) R 2 n -
    rise F (fun i => (s:ℤ)-loc l i-1-V i+3*g) R 1 n)

def vaultJ (q g : ℕ) := min (q+1) (g+1)
def vaultK (q g : ℕ) := q+1-vaultJ q g

lemma hold_eval (hf : Deg F 1) (hv : Deg V 1) (hr : Deg R 1)
    (hj : ∀ i < n, (vaultJ (l+i) g:ℤ) = V i)
    (hk : ∀ i < n, (vaultK (l+i) g:ℤ) = R i) (s : ℕ) :
    (∑ i ∈ range n, Band.vault (F i) (l+i) s g) = hold F V R l s g n := by
  have hh := ((Deg.of_const (↑s) 1).sub (loc_deg l)).sub (Deg.of_const 1 1)
  rw [hold,←lift_eq hf (Deg.of_const (↑s) 1) hv hj (Or.inl rfl),←lift_eq hf hh hv hj (Or.inr rfl),
    ←rise_eq hf (((Deg.of_const (↑s) 1).sub (hv.scalar 2)).add (Deg.of_const (3*g:ℤ) 1)) hr hk
      (Or.inr rfl),
    ←rise_eq hf ((hh.sub hv).add (Deg.of_const (3*g:ℤ) 1)) hr hk (Or.inl rfl),
    ←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←hj i (mem_range.mp hi)]
  rfl

def stored (F : ℕ → ℤ) (D s g : ℕ) :=
  hold F once (fun _ => 0) 0 s g (g+1) +
  hold (pull F (g+1)) (fun _ => (↑(g+1:ℕ):ℤ)) once (g+1) s g (D-g)

lemma stored_eq (hf : Deg F 1) (hg : g ≤ D) (s : ℕ) :
    (∑ i ∈ range (D+1), Band.vault (F i) i s g) = stored F D s g := by
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  rw [Band.portions (G:=fun i => Band.vault (F i) i s g)
    (H:=fun i => Band.vault (F (g+1+i)) (g+1+i) s g) (Nat.succ_le_succ hg)
    (fun _ _ => rfl) (fun _ _ => rfl),Nat.succ_sub_succ_eq_sub]
  refine congrArg₂ (·+·) ?_ ?_
  · have h₁ (i) (hi : i < g+1) : (vaultJ (0+i) g:ℤ) = once i := by
      unfold vaultJ once;omega
    have h₂ (i) (hi : i < g+1) : (vaultK (0+i) g:ℤ) = 0 := by
      unfold vaultK vaultJ;omega
    simpa only [zero_add] using hold_eval hf he (Deg.of_const 0 1) h₁ h₂ s
  refine hold_eval (l:=g+1) (n:=D-g) (g:=g) (hf.move (g+1)) (Deg.of_const _ 1) he ?_ ?_ s
  · intro i hi;unfold vaultJ;omega
  intro i hi;unfold vaultK vaultJ once;omega

end Fast

end
end Koala7054.Columns

end FullFastHold7054
