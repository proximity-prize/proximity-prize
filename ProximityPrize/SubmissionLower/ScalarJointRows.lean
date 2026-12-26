import ProximityPrize.SubmissionLower.ScalarJointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Aster71
namespace Scalar7108.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

abbrev ExtraFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def chunk (extra : ExtraFn) (b c d n v l : ℕ) :=
  if b+c+d ≤ v then extra b c d n v l else 0

def clipped (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn) (b c d : ℕ) :=
  if c+d ≤ 16 then
    base b c d + chunk extra b c d 84 30 4 +
      chunk extra b c d 88 26 3 + chunk extra b c d 91 24 2
  else 0

def validSegment (n v l : ℕ) : Prop := v ≤ n ∧ 83 < n ∧ ∀ j<l, topCap (n+j) = v
def extendsRows (F : Shape → ℕ) (extra : ExtraFn) : Prop :=
  ∀ b c d n v l, validSegment n v l → b+c+d ≤ v →
    extra b c d n v l = ∑ j ∈ range l, F (vec (n-(b+c+d)+j) b c d)

theorem count_rows (F : Shape → ℕ) (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn)
    (hs : ∀ b c d, base b c d = ∑ i ∈ range (84-(b+c+d)),F (vec i b c d))
    (he : extendsRows F extra) :
    rows 36 10 (clipped base extra) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a; rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 16
  · simp only [hc,true_and,ite_true]
    have each (n v l : ℕ) (ok : validSegment n v l) :
        chunk extra b c d n v l =
          ∑ j ∈ range l, if headroom (n-(b+c+d)+j+b+c+d) (b+c+d)
            then F (vec (n-(b+c+d)+j) b c d) else 0 := by
      have hn := ok.2.1
      have cond (j : ℕ) (hj : j ∈ range l) :
          headroom (n-(b+c+d)+j+b+c+d) (b+c+d) ↔ b+c+d ≤ v := by
        rw [headroom,show n-(b+c+d)+j+b+c+d=n+j by omega,ok.2.2 j (mem_range.mp hj)]
        omega
      by_cases hv : b+c+d ≤ v
      · rw [chunk,ite_eq_left hv, he b c d n v l ok hv]
        refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left ((cond j hj).mpr hv)]
      rw [chunk,ite_eq_right hv]
      symm
      refine sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (mt (cond j hj).mp hv)]
    rw [show 92+1-(b+c+d)=91-(b+c+d)+2 by omega,sum_range_add,
        show 91-(b+c+d)=88-(b+c+d)+3 by omega,sum_range_add,
        show 88-(b+c+d)=84-(b+c+d)+4 by omega,sum_range_add]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
    · rw [hs]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
    · exact each 84 30 4 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+4=88-(b+c+d) by omega]
      exact each 88 26 3 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+4+3=91-(b+c+d) by omega]
      exact each 91 24 2 (by unfold validSegment;decide)
  simp only [hc,false_and,ite_false,sum_const_zero]

def extraFee (m b c d n v l : ℕ) :=
  ramp (m-(n-v)-Tickets.Joint.saved 36 10 16 (v-(b+c+d)) b c d) 1 l
def extraCol (p q _ _ _ n _ l : ℕ) := ramp (q-n*p) p l

theorem fee_rows (m : ℕ) : rows 36 10 (clipped (baseFee m) (extraFee m)) = bill m := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [base_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [charge,deg_eq]
    change _ = Tickets.Joint.fee 36 10 16 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
    rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
  intro b c d n v l ok h
  obtain ⟨hv,hn,hh⟩ := ok
  rw [extraFee,ramp_eq (by decide)]
  refine sum_congr rfl fun j hj => ?_
  rw [charge,deg_eq]
  let i := n-(b+c+d)+j
  change _ = Tickets.Joint.fee 36 10 16 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  have he : offset (i+b+c+d) = n-v+j := by
    rw [offset,show i+b+c+d=n+j by unfold i;omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
    omega
  rw [he,show i-(n-v+j)=v-(b+c+d) by unfold i;omega,Tickets.Joint.fee]
  omega

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 36 10 (clipped (rowCols 83 p q) (extraCol p q)) = heightSum p q := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [rowCols,ramp_eq hp]
    refine sum_congr rfl fun i _ => ?_
    rw [deg_eq,←Nat.sub_add_eq]
    change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
    rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]
  intro b c d n v l ok h
  have hv := ok.1
  rw [extraCol,ramp_eq hp]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [deg_eq,←Nat.sub_add_eq]
  change q-(n*p+j*p) = q-p*(n-(b+c+d)+j+b+c+d)
  rw [show n-(b+c+d)+j+b+c+d=n+j by omega]
  rw [show n*p+j*p=p*(n+j) by ring]

end Scalar7108.Contact.JointSeed
end
