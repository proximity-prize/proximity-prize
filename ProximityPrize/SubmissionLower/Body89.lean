import ProximityPrize.SubmissionLower.Skin89

/-! Compare the true count with the linear continuation from the chamber.
The extra total degree in slot one keeps all three aggregate caps in the
chamber even for a fixed out-of-chamber first slot. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace Koala6989
noncomputable section
open Contact83Low48BentLattice Contact83Low48BentCycle
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade unitGrade)
open Contact83Low48BentCount (sliceFour)
open K1_13_6_2_3_1 (pairedSum pair evenSlice oddSlice)
open scoped Pointwise

abbrev Caps := Fin 5 → Cap
def first (c:Caps) (s:Shape):Caps := fun i=> if i=0 then (s,0) else c i
def U := (Finset.univ:Finset (Fin 5)).erase 0
def remCap (c:Caps) (t:Grade):Cap :=
    Contact83Low48BentLattice.Sum U (fun i => Scale (t i) (c i))
def Strict (c:Caps) : Prop := (∀ i∈U,Chamber (c i)) ∧ (c 3).1.j < (c 3).1.b
def widen (s:Shape) (d:ℕ):Shape := ⟨s.b+d,s.j,s.t⟩
theorem remOk {c:Caps} (hc:Strict c) (t:Grade) : Chamber (remCap c t) :=
  chamber_sum _ _ (fun i hi=>chamber_scale (hc.1 i hi) _)

theorem remShape {c:Caps} (hc:Strict c) (t:Grade) :
    (remCap c t).1.j + t 3 ≤ (remCap c t).1.b := by
  let f (i:Fin 5):ℕ:=t i*(c i).1.j
  let g (i:Fin 5):ℕ:=t i*(c i).1.b
  change (∑i∈U, f i) + t 3 ≤ ∑i∈U, g i
  have h1: (3:Fin 5) ∈ U:=by decide
  rw [← Finset.sum_erase_add _ f h1,← Finset.sum_erase_add _ g h1,add_assoc]
  refine Nat.add_le_add (Finset.sum_le_sum (fun i hi=>Nat.mul_le_mul_left _
    (hc.1 i (Finset.mem_of_mem_erase hi)).1)) ?_
  simpa [f,g, Nat.mul_add] using Nat.mul_le_mul_left (t 3) hc.2

-- As in diagonal_cap (Merge03Cycle), separate the first slot before summation.
theorem diag {c:Caps} (hc:Strict c) (t:Grade) (s:Shape) :
    diagonalExponents (capFamily (first c s)) t =
      latticePoints (remCap c t) + t 0 • latticePoints (s,0) := by
  let B:= capFamily (first c s)
  have h0 (i:Fin 5) : 0 ∈ B i:=zero_mem _
  calc
    _ = ∑ i : Fin 5, diagonalExponents B (t i • unitGrade i) := by
      conv_lhs => rw [← grade_sum t]
      exact diagonal_sum _ _ _
    _ = (∑ i∈U, latticePoints (Scale (t i) (c i))) + t 0 • latticePoints (s,0) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 :Fin 5)),diagonal_nsmul,
        diagonal_unit _ h0]
      refine congrArg₂ (·+·) (Finset.sum_congr rfl fun i hi => ?_) rfl
      rw [diagonal_nsmul,diagonal_unit _ h0]
      have h:i≠0:=(Finset.mem_erase.mp hi).1
      simpa only [B,capFamily,first,h,ite_false] using lattice_scale _ (hc.1 i hi) (t i)
    _ = _ := congrArg (·+t 0 • latticePoints (s,0)) (lattice_sum _ _
      (fun i hi => chamber_scale (hc.1 i hi) _))

theorem evenFour (b j t d:ℚ) :
  sliceFour b j t + sliceFour (b+2*d) j t = 2*sliceFour (b+d) j t := by
  simp only [sliceFour,pairedSum,pair,evenSlice,oddSlice]
  ring

def total (y:Cap) (s:Shape) (u:ℕ) := plus y (Scale u (s,0))
theorem count_affine (y:Cap) (s:Shape) (u d:ℕ) (hy:Chamber y)
    (ht:3*s.t≤s.j) (hu:y.1.j + u*s.j ≤ y.1.b) :
    (latticePoints (total y s u)).ncard + (latticePoints (total y (widen s (2*d)) u)).ncard =
      2 * (latticePoints (total y (widen s d) u)).ncard := by
  have hv (r:ℕ) : Chamber (total y (widen s r) u):=by
    obtain ⟨ha,hb,hc⟩:=hy
    have hg:=Nat.mul_le_mul_left u ht
    rw [mul_left_comm u 3] at hg
    simp only [total,plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale,widen,
      Chamber,Nat.mul_zero] at *
    omega
  have h0:Chamber (total y s u):=by simpa [widen] using hv 0
  suffices h : ((latticePoints (total y s u)).ncard:ℚ) +
      (latticePoints (total y (widen s (2*d)) u)).ncard =
      2 * (latticePoints (total y (widen s d) u)).ncard by exact_mod_cast h
  rw [Contact83Low48BentCount.card_eq _ h0,Contact83Low48BentCount.card_eq _ (hv (2*d)),
      Contact83Low48BentCount.card_eq _ (hv d)]
  simp only [total,plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale,widen]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  convert evenFour ((y.1.b:ℚ)+u*s.b-i/2) ((y.1.j:ℚ)+u*s.j-2*i)
    ((y.1.t:ℚ)+u*s.t-i) ((u:ℚ)*d) using 3 <;> push_cast <;> ring

def num (c:Caps) (s:Shape) (t:Grade):ℚ:=
  ((diagonalExponents (capFamily (first c s)) t).ncard:ℚ)

theorem defect {c:Caps} (hc:Strict c) (t:Grade) (s:Shape) (d w r:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j)
    (hb:2*(t 0*s.b)<w) (hj:2*(t 0*s.j)<w)
    (hr:2*((remCap c t).1.b+t 0*s.b)<r) (hu:t 0*s.j≤t 3) :
    |num c s t + num c (widen s (2*d)) t - 2*num c (widen s d) t| ≤
      6*(w:ℚ)*w*r^3 := by
  let y:=remCap c t
  let a:=t 0
  have hy:=remOk hc t
  have hu':y.1.j + a*s.j ≤ y.1.b :=
    (Nat.add_le_add_left hu _).trans (remShape hc t)
  have he:=count_affine y s a d hy h₂ hu'
  have ha:=edge_loss y s a w r h₁ h₂ hb hj hr
  have hs:=Set.ncard_le_ncard (lattice_subset y s a) (Contact83Low48BentLattice.finite _)
  have hcase (x:ℕ) (hx:d≤x): num c (widen s x) t =
      ((latticePoints (total y (widen s x) a)).ncard:ℚ):=by
    have hc':Chamber (widen s x,0):=by simp [Chamber,widen];omega
    unfold num
    rw [diag hc, lattice_scale _ hc',lattice_add hy (chamber_scale hc' _)]
    rfl
  rw [hcase _ (by omega), hcase d le_rfl,num,diag hc]
  change |((latticePoints y + a • latticePoints (s,0)).ncard:ℚ) + _ - _| ≤ _
  change (latticePoints (total y s a)).ncard ≤ _ at ha
  change _ ≤ (latticePoints (total y s a)).ncard at hs
  apply abs_le.mpr
  have hq:=congrArg (Nat.cast (R:=ℚ)) he
  have ha':=(Nat.cast_le (α:=ℚ)).mpr ha
  have hs':=(Nat.cast_le (α:=ℚ)).mpr hs
  push_cast at hq ha' hs'
  have hn:0≤6*(w:ℚ)*w*r^3:=by positivity
  constructor <;> linarith only [hq,ha',hs',hn]

end
end Koala6989

