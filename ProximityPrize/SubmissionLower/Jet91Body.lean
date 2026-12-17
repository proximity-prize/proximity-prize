import ProximityPrize.SubmissionLower.Jet91Skin
import ProximityPrize.SubmissionLower.Jet91Count
import ProximityPrize.SubmissionLower.Merge03Cycle

/-! Compare the true count with the linear continuation from the chamber.
The extra total degree in slot one keeps all three aggregate caps in the
chamber even for a fixed out-of-chamber first slot. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace Jet91.Boundary
noncomputable section
open Contact83Low48BentCycle
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade unitGrade)
open Contact83Low48BentCount (sliceFour)
open K1_13_6_2_3_1 (pairedSum pair evenSlice oddSlice)
open scoped Pointwise

theorem lattice_add {A:Shape} {P Q:Wide} (hp:Valid A P) (hq:Valid A Q) :
    latticePoints A P + latticePoints A Q = latticePoints A (Plus P Q) := by
  ext m
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    simp only [coords, plus_H, Plus, Shape.plus, Finsupp.add_apply] at hx hy ⊢
    have le : 2*(x 4+y 4 - 2*(P.u+Q.u)) ≤ 2*(x 4-2*P.u) + 2*(y 4-2*Q.u):=by omega
    have b:=Nat.mul_le_mul_right A.b le
    have j:=Nat.mul_le_mul_right A.j le
    have t:=Nat.mul_le_mul_right A.t le
    simp only [Nat.add_mul,Wide.H] at *
    omega
  · intro hm
    obtain ⟨x,hx,y,hy,he,_⟩:=split_lattice hp hq m hm
    exact ⟨x,hx,y,hy,he⟩

theorem lattice_scale (A:Shape) {P:Wide} (hp:Valid A P) (n:ℕ) :
    n • latticePoints A P = latticePoints A (Scale n P) := by
  induction n with
  | zero =>
    simp only [zero_smul]
    ext x
    simp only [Set.mem_zero,coords,Scale,Shape.scale,Wide.H]
    constructor
    · rintro rfl; simp
    · intro h
      ext i
      fin_cases i <;> simp <;> omega

  | succ n ih =>
    rw [succ_nsmul,ih,lattice_add (valid_scale hp n) hp]
    simp only [Scale,Plus,Shape.scale,Shape.plus,Nat.succ_mul]

abbrev Caps := Fin 5 → Wide
def capFamily (A:Shape) (c:Caps) : Family := fun i=>latticePoints A (c i)
def first (c:Caps) (s:Shape):Caps := fun i=> if i=0 then ⟨s,0,0⟩ else c i
def U := (Finset.univ:Finset (Fin 5)).erase 0
def remCap (c:Caps) (t:Grade):Wide :=
  Plus (Plus (Plus (Scale (t 1) (c 1)) (Scale (t 2) (c 2)))
    (Scale (t 3) (c 3))) (Scale (t 4) (c 4))
def Spare (A:Shape) (y:Wide) (m:ℕ):Prop :=
  y.L.j+m≤y.L.b ∧ y.L.j+y.H+2*y.v*A.b+m≤y.L.b+4*y.H+2*y.v*A.j
def Strict (A:Shape) (c:Caps) : Prop :=
  (∀ i∈U,Valid A (c i)) ∧ Spare A (c 4) 1
def widen (s:Shape) (d:ℕ):Shape := ⟨s.b+d,s.j,s.t⟩

theorem remOk {A:Shape} {c:Caps} (hc:Strict A c) (t:Grade) : Valid A (remCap c t) := by
  unfold remCap
  repeat' first | apply valid_plus | apply valid_scale | apply hc.1 | decide

private theorem spare_add {A:Shape} {y z:Wide} {m:ℕ} (hy:Valid A y) (hz:Spare A z m) :
    Spare A (Plus y z) m := by
  simp only [Spare,Valid,Plus,Shape.plus,Wide.H,mul_add,add_mul] at *
  omega

theorem remShape {A:Shape} {c:Caps} (hc:Strict A c) (t:Grade) :
    Spare A (remCap c t) (t 4) := by
  apply spare_add
  · repeat' first | apply valid_plus | apply valid_scale | apply hc.1 | decide
  have b:=Nat.mul_le_mul_left (t 4) hc.2.1
  have j:=Nat.mul_le_mul_left (t 4) hc.2.2
  simp only [Spare,scale_H,Scale,Wide.H,Shape.scale] at b j ⊢
  ring_nf at b j ⊢
  omega
theorem diag {A:Shape} {c:Caps} (hc:Strict A c) (t:Grade) (s:Shape) :
    diagonalExponents (capFamily A (first c s)) t =
      latticePoints A (remCap c t) + t 0 • latticePoints A ⟨s,0,0⟩ := by
  let B:= capFamily A (first c s)
  have h0 (i:Fin 5) : 0 ∈ B i:=by simp [B,capFamily,coords]
  calc
    _ = ∑ i : Fin 5, diagonalExponents B (t i • unitGrade i) := by
      conv_lhs => rw [← grade_sum t]
      exact diagonal_sum _ _ _
    _ = (∑ i∈U, latticePoints A (Scale (t i) (c i))) + t 0 • latticePoints A ⟨s,0,0⟩ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 :Fin 5)),diagonal_nsmul,
        diagonal_unit _ h0]
      refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i hi => ?_) rfl
      rw [diagonal_nsmul,diagonal_unit _ h0]
      have h:i≠0:=(Finset.mem_erase.mp hi).1

      simpa only [B,capFamily,first,h,ite_false] using lattice_scale A (hc.1 i hi) (t i)
    _ = _ := by
      apply congrArg (·+t 0 • latticePoints A ⟨s,0,0⟩)
      have a:=valid_scale (hc.1 1 (by decide)) (t 1)
      have b:=valid_scale (hc.1 2 (by decide)) (t 2)
      have d:=valid_scale (hc.1 3 (by decide)) (t 3)
      have e:=valid_scale (hc.1 4 (by decide)) (t 4)
      rw [show U={1,2,3,4} by decide]
      simp only [Finset.sum_insert (by decide : (1:Fin 5) ∉ ({2,3,4}:Finset (Fin 5))),
        Finset.sum_insert (by decide : (2:Fin 5) ∉ ({3,4}:Finset (Fin 5))),
        Finset.sum_insert (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5))),Finset.sum_singleton,
        ← add_assoc]
      rw [lattice_add a b,lattice_add (valid_plus a b) d,lattice_add
        (valid_plus (valid_plus a b) d) e]
      rfl


theorem evenFour (b j t d:ℚ) :
  sliceFour b j t + sliceFour (b+2*d) j t = 2*sliceFour (b+d) j t := by
  simp only [sliceFour,pairedSum,pair,evenSlice,oddSlice]
  ring


def total (y:Wide) (s:Shape) (u:ℕ) := Plus y (Scale u ⟨s,0,0⟩)
theorem count_affine (A:Shape) (y:Wide) (s:Shape) (u d:ℕ) (hy:Valid A y)
    (ht:3*s.t≤s.j) (hu:Spare A y (u*s.j)) :
    (latticePoints A (total y s u)).ncard + (latticePoints A (total y (widen s (2*d)) u)).ncard =
      2 * (latticePoints A (total y (widen s d) u)).ncard := by
  have hv (r:ℕ) : Valid A (total y (widen s r) u):=by
    have hg:=Nat.mul_le_mul_left u ht
    rw [mul_left_comm u 3] at hg
    simp only [total,Plus,Wide.H,Shape.plus,Scale,Shape.scale,widen,
      Valid,Spare,Nat.mul_zero,Nat.add_zero] at *
    omega
  have h0:Valid A (total y s u):=by simpa [widen] using hv 0
  suffices h : ((latticePoints A (total y s u)).ncard:ℚ) +
      (latticePoints A (total y (widen s (2*d)) u)).ncard =
      2 * (latticePoints A (total y (widen s d) u)).ncard by exact_mod_cast h
  rw [card_eq _ _ h0,card_eq _ _ (hv (2*d)),card_eq _ _ (hv d)]
  simp only [total,Plus,Wide.H,Shape.plus,Scale,Shape.scale,widen,Nat.mul_zero,Nat.add_zero]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [evalRow]

  convert evenFour ((y.L.b:ℚ)+u*s.b-i/2-(i-2*y.u:ℕ)*A.b)
    ((y.L.j:ℚ)+u*s.j-2*i-(i-2*y.u:ℕ)*A.j)
    ((y.L.t:ℚ)+u*s.t-i-(i-2*y.u:ℕ)*A.t) ((u:ℚ)*d) using 3 <;> push_cast <;> ring

def num (A:Shape) (c:Caps) (s:Shape) (t:Grade):ℚ:=
  ((diagonalExponents (capFamily A (first c s)) t).ncard:ℚ)

theorem defect {A:Shape} {c:Caps} (hc:Strict A c) (t:Grade) (s:Shape) (d w r:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j)
    (hb:2*(t 0*s.b)<w) (hj:2*(t 0*s.j)<w)
    (hr:2*((remCap c t).L.b+t 0*s.b)<r) (hu:t 0*s.j≤t 4) :
    |num A c s t + num A c (widen s (2*d)) t - 2*num A c (widen s d) t| ≤
      6*(w:ℚ)*w*r^3 := by
  let y:=remCap c t
  let a:=t 0
  have hy:=remOk hc t
  have hu':Spare A y (a*s.j) := by
    have := remShape hc t
    simp only [Spare,y,a] at *
    omega
  have he:=count_affine A y s a d hy h₂ hu'
  have ha:=edge_loss A y s a w r h₁ h₂ hb hj hr
  have hs:=Set.ncard_le_ncard (lattice_subset A y s a) (Jet91.finite A _)

  have hcase (x:ℕ) (hx:d≤x): num A c (widen s x) t =
      ((latticePoints A (total y (widen s x) a)).ncard:ℚ):=by
    have hc':Valid A ⟨widen s x,0,0⟩:=by simp [Valid,widen,Wide.H];omega
    unfold num
    rw [diag hc, lattice_scale _ hc',lattice_add hy (valid_scale hc' _)]
    rfl
  rw [hcase _ (by omega), hcase d le_rfl,num,diag hc]
  change |((latticePoints A y + a • latticePoints A ⟨s,0,0⟩).ncard:ℚ) + _ - _| ≤ _
  change (latticePoints A (total y s a)).ncard ≤ _ at ha
  change _ ≤ (latticePoints A (total y s a)).ncard at hs
  apply abs_le.mpr
  have hq:=congrArg (Nat.cast (R:=ℚ)) he
  have ha':=(Nat.cast_le (α:=ℚ)).mpr ha
  have hs':=(Nat.cast_le (α:=ℚ)).mpr hs
  push_cast at hq ha' hs'
  have hn:0≤6*(w:ℚ)*w*r^3:=by positivity
  constructor <;> linarith only [hq,ha',hs',hn]


end
end Jet91.Boundary
