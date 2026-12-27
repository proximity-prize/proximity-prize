import ProximityPrize.SubmissionLower.CroppedRows
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
/-! First moments on an integer slice, encoded using the inherited coefficient operations. -/
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}
abbrev SeqZ := ℕ → ℤ
def part (w i : ℕ) (f : SeqZ) :=
  ∑ u ∈ range (w+1), (f u:Series)*rune (i*u) 0

theorem agree_moment (hi : 0 < i) (w : ℕ) (f : SeqZ) :
    Agree w (strand i 0 f) (part w i f) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [part,Biv.picked hp,zero_mul,map_sum,pick_int]

theorem marks (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (w a : ℕ) (f g h p : SeqZ) :
    pick w 0 (strand i 0 f * strand j 0 g * strand k 0 h * strand l 0 p * rune a 0) =
      ∑ x ∈ face w a i j k l, f x.1 * g x.2.1 * h x.2.2.1 * p x.2.2.2 := by
  have hh := ((((agree_moment hi w f).mul (agree_moment hj w g)).mul
    (agree_moment hk w h)).mul (agree_moment hl w p)).mul (Agree.self w (rune a 0))
  rw [hh w le_rfl,face,sum_filter]
  have rev (a b c d : Series) : a*b*c*d=d*c*b*a := by ring
  rw [rev (part w i f) (part w j g) (part w k h) (part w l p)]
  simp only [part,sum_mul,mul_sum,map_sum,cube,sum_product,high]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ =>
    sum_congr rfl fun e _ => ?_
  have regroup (v u t s : ℤ) (A B C D : Series) :
      (s*D)*(t*C)*(u*B)*(v*A)*rune a 0 = v*(u*(t*(s*(rune a 0*(A*B*C*D))))) := by ring
  rw [regroup,pick_int,pick_int,pick_int,pick_int]
  simp only [rune_mul,Nat.zero_add,pick_rune,and_true,Nat.add_assoc]
  split <;> ring

def unitZ : SeqZ := fun _ => 1
def natZ : SeqZ := fun n => n
def G (i : ℕ) := geo i 0
def R (i : ℕ) := rune i 0
def M (i : ℕ) := R i * (G i)^2
theorem seq_one (i : ℕ) : strand i 0 unitZ = G i := rfl

theorem seq_nat (hi : 0 < i) : strand i 0 natZ = M i := by
  have h := strand_step (i:=i) (j:=0) (by omega) natZ
  have he : (fun x => natZ (x+1))=(fun x => natZ x+unitZ x) := by
    funext x; simp [natZ,unitZ]
  rw [he,strand_plus,seq_one,show natZ 0=0 by rfl,Int.cast_zero,zero_add] at h
  have hg : G i*(1-R i)=1 := geo_inv (by omega)
  change _ = (_ + _) * R i at h
  have hn : strand i 0 natZ*(1-R i)=G i*R i := by
    rw [mul_sub,mul_one,sub_eq_iff_eq_add]
    rw [add_mul] at h
    exact h.trans (add_comm _ _)
  rw [M,←mul_one (strand i 0 natZ),←hg,mul_comm (G i),←mul_assoc,hn]
  ring

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem R_add (i j : ℕ) : R (i+j) = R i * R j := by
  rw [R,R,R,rune_mul,Nat.zero_add]
theorem R_pow (i n : ℕ) : R (i*n) = R i ^ n := by
  rw [R,R,rune_pow,Nat.zero_mul]
theorem G_inv (h : 0 < i) : G i * (1-R i) = 1 := geo_inv (by omega)
theorem solve_seq {F A : Series} (hk : 0 < k) (h : F=A+F*R k) : F=A*G k := by
  have hf : F*(1-R k)=A := by rw [mul_sub,mul_one,sub_eq_iff_eq_add]; exact h
  calc
    _ = F*(G k*(1-R k)) := by rw [G_inv hk,mul_one]
    _ = _ := by rw [←hf]; ring

theorem seq_two (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+2)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + c*G i*R (i*2))*G (i*2) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have hl : (fun t => f (t+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at b
  rw [b] at a
  rw [R_pow]
  unfold R
  linear_combination a

theorem seq_three (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+3)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + f 2 * R (i*2) + c*G i*R (i*3))*G (i*3) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have d := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1+1))
  have hl : (fun t => f (t+1+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at d
  rw [d] at b
  rw [b] at a
  rw [R_pow,R_pow]
  unfold R
  linear_combination a

def leftWeight : SeqZ := fun r => ((1+3*r)/2:ℕ)
def hWeight : SeqZ := fun r => ((5*r)/2:ℕ)
def yWeight : SeqZ := fun y => ((5*y+2)/3:ℕ)
def f0 : SeqZ := fun t => ((t+3)/3:ℕ)
def f1 : SeqZ := fun t => ((t+2)/3:ℕ)
def f2 : SeqZ := fun t => ((t+1)/3:ℕ)
def oneMod (u : ℕ) : SeqZ := fun t => if t%3=u then 1 else 0

theorem weights (y t : ℕ) :
    (((2*y+t+3)/3:ℕ):ℤ) - ((2*y+2)/3:ℕ) =
      oneMod 0 y*f0 t+oneMod 1 y*f1 t+oneMod 2 y*f2 t := by
  unfold oneMod f0 f1 f2
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem seq_leftWeight :
    strand 3 0 leftWeight = (2*R 3+3*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) leftWeight 3 (fun x => by unfold leftWeight; omega)]
  norm_num [leftWeight]

theorem seq_hWeight :
    strand 3 0 hWeight = (2*R 3+5*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) hWeight 5 (fun x => by unfold hWeight; omega)]
  norm_num [hWeight]

theorem seq_yWeight :
    strand 2 0 yWeight = (2*R 2+4*R 4+5*G 2*R 6)*G 6 := by
  rw [seq_three (by decide) yWeight 5 (fun x => by unfold yWeight; omega)]
  norm_num [yWeight]

theorem seq_f0 :
    strand 1 0 f0 = (1+R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f0 1 (fun x => by unfold f0; omega)]
  norm_num [f0]

theorem seq_f1 :
    strand 1 0 f1 = (R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f1 1 (fun x => by unfold f1; omega)]
  norm_num [f1]

theorem seq_f2 :
    strand 1 0 f2 = (R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f2 1 (fun x => by unfold f2; omega)]
  norm_num [f2]

theorem seq_oneMod0 :
    strand 2 0 (oneMod 0) = (1)*G 6 := by
  rw [seq_three (by decide) (oneMod 0) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod1 :
    strand 2 0 (oneMod 1) = (R 2)*G 6 := by
  rw [seq_three (by decide) (oneMod 1) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod2 :
    strand 2 0 (oneMod 2) = (R 4)*G 6 := by
  rw [seq_three (by decide) (oneMod 2) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def NX : Series := G 1 * G 2 * G 3 * G 1
def YX : Series :=
  M 1 * G 2 * G 3 * G 1 + G 1 * M 2 * G 3 * G 1 + 2 * (G 1 * G 2 * M 3 * G 1)

def AX : Series :=
  strand 3 0 hWeight * G 2 * G 2 * G 1 +
  G 3 * strand 2 0 yWeight * G 2 * G 1

def BX : Series := (G 3 * G 2 * G 2 * M 1)
def CX : Series :=
  strand 3 0 leftWeight * G 2 * G 2 * G 1 + G 3 * M 2 * G 2 * G 1 -
    2*(G 3 * G 2 * G 2 * M 1)
def DX : Series :=
  G 4 * G 2 * G 2 * M 1 + G 4 * G 2 * G 2 * G 1 +
  G 4 * strand 2 0 (oneMod 0) * G 2 * strand 1 0 f0 +
  G 4 * strand 2 0 (oneMod 1) * G 2 * strand 1 0 f1 +
  G 4 * strand 2 0 (oneMod 2) * G 2 * strand 1 0 f2

theorem invOfG (i : ℕ) (hi : 0 < i) :
    G i * (1-R 1 ^ i)=1 := by
  rw [←R_pow,one_mul,G_inv hi]

theorem generated {i n : ℕ} {q : Series} (hn : 0 < n) (h : 0 < i) (he : (1-R 1 ^ i)*q=1-R 1^n) :
    G i = q*G n := by
  rw [←mul_one (G i),←invOfG n hn,←he]
  calc
    _ = (G i*(1-R 1 ^ i))*(q*G n) := by ring
    _ = _ := by rw [invOfG i h,one_mul]

theorem R_eq (j : ℕ) : R j = R 1 ^ j := by rw [←R_pow,one_mul]
theorem oneTwo : G 1 = (1+R 1)*G 2 := generated (by decide) (by decide) (by ring)
theorem twoSix : G 2 = (1+R 1^2+R 1^4)*G 6 := generated (by decide) (by decide) (by ring)
theorem threeSix : G 3 = (1+R 1^3)*G 6 := generated (by decide) (by decide) (by ring)

theorem width_total : G 3 * G 2 * G 2 * G 1 * (1+R 1) = NX := by
  unfold NX
  rw [oneTwo]
  ring

theorem hw : strand 3 0 hWeight = (2*R 1^3+3*R 1^6)*G 3*G 6 := by
  rw [seq_hWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem yw : strand 2 0 yWeight = (2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6 := by
  rw [seq_yWeight,R_eq 2,R_eq 4,R_eq 6]
  linear_combination -(2*R 1^2+4*R 1^4)*G 6 * invOfG 2 (by decide)

def meanY : Series :=
    (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6 + R 1*G 2
theorem moment_total : AX*(1+R 1) + BX = YX := by
  calc
    _ = NX*meanY := by
      unfold AX BX NX meanY M
      rw [hw,yw,oneTwo]
      ring
    _ = NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3) := by
      unfold meanY
      rw [oneTwo,twoSix,threeSix]
      ring
    _ = YX := by
      unfold NX YX M
      rw [R_eq 2,R_eq 3]
      ring

theorem lw : strand 3 0 leftWeight = (2*R 1^3+R 1^6)*G 3*G 6 := by
  rw [seq_leftWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem fz : strand 1 0 f0 = G 1*G 3 := by
  rw [seq_f0,R_eq 2,R_eq 3]
  linear_combination -(1+R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem fo : strand 1 0 f1 = R 1*G 1*G 3 := by
  rw [seq_f1,R_eq 2,R_eq 3]
  linear_combination -(R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem ft : strand 1 0 f2 = R 1^2*G 1*G 3 := by
  rw [seq_f2,R_eq 2,R_eq 3]
  linear_combination -R 1^2*G 3 * invOfG 1 (by decide)

def meanC : Series := (2*R 1^3+R 1^6)*G 6 + R 1^2*G 2 - 2*R 1*G 1

theorem cx_expr : CX = G 3*G 2^2*G 1*meanC := by
  unfold CX M meanC
  rw [lw,R_eq 2]
  ring
theorem dx_expr : DX = G 4*G 2^2*G 1^2 + G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6) := by
  unfold DX M
  rw [seq_oneMod0,seq_oneMod1,seq_oneMod2,fz,fo,ft,R_eq 2,R_eq 4]
  linear_combination -G 4*G 2^2*G 1 * invOfG 1 (by decide)

theorem cancel_mean :
    meanC*(1-R 1^4) + R 1*((1-R 1^3)*G 1 + (1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0 := by
  unfold meanC
  rw [oneTwo,twoSix]
  ring

theorem cancel_total : CX + DX * R 1 = 0 := by
  rw [cx_expr,dx_expr]
  linear_combination G 3*G 2^2*G 1*G 4 * cancel_mean -
    G 3*G 2^2*G 1*meanC * invOfG 4 (by decide) -
    R 1*G 2^2*G 1^2*G 4 * invOfG 3 (by decide) -
    R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6) * invOfG 2 (by decide)
end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def gC (x : Cell) : ℤ := leftWeight x.1 + x.2.1 - 2*x.2.2.2
def gD (x : Cell) : ℤ :=
  (x.2.2.2:ℤ)+1 + (((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ) - ((2*x.2.1+2)/3:ℕ)
def weight (x : Cell) : ℤ := hWeight x.1 + yWeight x.2.1
def bias (x : Cell) : ℤ := x.2.2.2
def degMark (x : Cell) : ℤ := (x.1:ℤ)+x.2.1+2*x.2.2.1
def count (w : ℕ) : ℕ := (sheets w).card
def slope (w : ℕ) : ℤ := ∑ x ∈ sheets w,degMark x

theorem atC (w a : ℕ) :
    pick w 0 (CX * R a) =
      ∑ x ∈ face w a 3 2 2 1, gC x := by
  have atC0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a leftWeight unitZ unitZ unitZ
  have atC1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atC2 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atC0 atC1 atC2
  unfold CX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gC
  ring

theorem atD (w a : ℕ) :
    pick w 0 (DX * R a) =
      ∑ x ∈ face w a 4 2 2 1, gD x := by
  have atD0 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  have atD1 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  have atD2 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 0) unitZ f0
  have atD3 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 1) unitZ f1
  have atD4 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 2) unitZ f2
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
  unfold DX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gD
  have h := weights x.2.1 x.2.2.2
  linear_combination -h

theorem atA (w a : ℕ) :
    pick w 0 (AX * R a) =
      ∑ x ∈ face w a 3 2 2 1, weight x := by
  have atA0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a hWeight unitZ unitZ unitZ
  have atA1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ yWeight unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atA0 atA1
  unfold AX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold weight
  ring

theorem atB (w a : ℕ) :
    pick w 0 (BX * R a) =
      ∑ x ∈ face w a 3 2 2 1, bias x := by
  have atB0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atB0
  unfold BX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atB0]
  refine sum_congr rfl fun x _ => ?_
  unfold bias
  ring

theorem atY (w a : ℕ) :
    pick w 0 (YX * R a) =
      ∑ x ∈ face w a 1 2 3 1, degMark x := by
  have atY0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a natZ unitZ unitZ unitZ
  have atY1 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atY2 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ natZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atY0 atY1 atY2
  unfold YX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold degMark
  ring

theorem atN (w a : ℕ) :
    pick w 0 (NX * R a) =
      ∑ x ∈ face w a 1 2 3 1, (1:ℤ) := by
  have atN0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atN0
  unfold NX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atN0]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def liftT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t+(a+b*r))
def dropT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t-(a+b*r))
def rest (w a b : ℕ) := (cells w).filter fun x => a+b*x.1 ≤ x.2.2.2

theorem mapT (w a b : ℕ) (f : Cell → ℤ) :
    ∑ x ∈ face w a (3+b) 2 2 1, f x =
      ∑ x ∈ rest w a b, f (dropT a b x) := by
  have he (r y z t : ℕ) :
      (r,y,z,t) ∈ face w a (3+b) 2 2 1 ↔ a+(3+b)*r+2*y+2*z+t=w := by
    rw [mem_face (by omega) (by decide) (by decide) (by decide)]
    simp only [high,one_mul,Nat.add_assoc]
  refine sum_nbij' (liftT a b) (dropT a b) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,t⟩ h
    rw [he,Nat.add_mul] at h
    simp only [liftT,rest,mem_filter,cells_mem]
    omega
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    rw [dropT,he,Nat.add_mul]
    omega
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    simp [dropT,liftT,h.2]
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]

theorem pos_iff (w : ℕ) : rest w 1 0 = pos w := by
  ext x
  simp only [rest,pos,mem_filter,zero_mul,add_zero]
  exact and_congr_right fun _ => by omega

theorem count_sum (w : ℕ) :
    (∑ _ ∈ cells w, (1:ℤ)) + ∑ _ ∈ pos w,(1:ℤ) = count w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) width_total
  have hx : pick w 0 NX = (count w:ℤ) := by
    have ha := atN w 0
    rw [h0,mul_one] at ha
    rw [ha]
    simp [count,sheets]
  have hc (a : ℕ) : pick w 0 (G 3 * G 2 * G 2 * G 1 * R a) =
      ∑ _ ∈ face w a 3 2 2 1,(1:ℤ) := by
    simpa only [seq_one,unitZ,one_mul,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a unitZ unitZ unitZ unitZ
  have ht := hc 0
  rw [h0,mul_one] at ht
  rw [mul_add,mul_one,map_add,ht,hc,hx] at h
  have hd := mapT w 1 0 (fun _ => 1)
  rw [pos_iff] at hd
  exact (congrArg (fun j => (∑ _ ∈ cells w,(1:ℤ)) + j) hd.symm).trans h

theorem slope_sum (w : ℕ) :
    (∑ x ∈ cells w, weight x) + (∑ x ∈ pos w, weight x) + ∑ x ∈ cells w,bias x =
      slope w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) moment_total
  have hy := atY w 0
  have ha := atA w 0
  have hb := atB w 0
  rw [h0,mul_one] at hy ha hb
  rw [mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
  have hd := mapT w 1 0 weight
  rw [pos_iff] at hd
  have hx : (fun x => weight (dropT 1 0 x)) = weight := by
    funext x
    rcases x with ⟨r,y,z,t⟩
    rfl
  change (∑ x ∈ face w 1 3 2 2 1,weight x)=∑ x ∈ pos w,weight (dropT 1 0 x) at hd
  rw [hd,hx] at h
  exact h

theorem bias_shift (w : ℕ) : (∑ x ∈ pos w,bias x)=∑ x ∈ cells w,bias x := by
  apply sum_subset (filter_subset ..)
  intro x hx hn
  simp only [mem_filter,hx,true_and,not_lt] at hn
  unfold bias
  omega

theorem canceled (w e : ℕ) :
    (∑ x ∈ rest w (e+1) 0, gC (dropT (e+1) 0 x)) +
      ∑ x ∈ rest w (e+2) 1, gD (dropT (e+2) 1 x) = 0 := by
  rw [←mapT,←mapT,←atC,←atD,←map_add]
  have h : R (e+2) = R 1*R (e+1) := by
    rw [←R_add];congr 1;omega
  rw [h,←mul_assoc,←add_mul,cancel_total,zero_mul,map_zero]

end Aster71.Trim
end
end
