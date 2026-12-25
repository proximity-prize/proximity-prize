import ProximityPrize.SubmissionLower.JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

abbrev ExtraFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def chunk (extra : ExtraFn) (b c d n v l : ℕ) :=
  if b+c+d ≤ v then extra b c d n v l else 0

def clipped (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn) (b c d : ℕ) :=
  if c+d ≤ 36 then
    base b c d + chunk extra b c d 174 70 7 + chunk extra b c d 181 63 6 +
      chunk extra b c d 187 57 6 + chunk extra b c d 193 51 5
  else 0

def validSegment (n v l : ℕ) : Prop := v ≤ n ∧ 173 < n ∧ ∀ j<l, topCap (n+j) = v
def extendsRows (F : Shape → ℕ) (extra : ExtraFn) : Prop :=
  ∀ b c d n v l, validSegment n v l → b+c+d ≤ v →
    extra b c d n v l = ∑ j ∈ range l, F (vec (n-(b+c+d)+j) b c d)

theorem count_rows (F : Shape → ℕ) (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn)
    (hs : ∀ b c d, base b c d = ∑ i ∈ range (174-(b+c+d)),F (vec i b c d))
    (he : extendsRows F extra) :
    rows 84 23 (clipped base extra) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a; rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 36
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
    rw [show 197+1-(b+c+d)=193-(b+c+d)+5 by omega,sum_range_add,
        show 193-(b+c+d)=187-(b+c+d)+6 by omega,sum_range_add,
        show 187-(b+c+d)=181-(b+c+d)+6 by omega,sum_range_add,
        show 181-(b+c+d)=174-(b+c+d)+7 by omega,sum_range_add]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_) ?_
    · rw [hs]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
    · exact each 174 70 7 (by unfold validSegment;decide)
    · rw [show 174-(b+c+d)+7=181-(b+c+d) by omega]
      exact each 181 63 6 (by unfold validSegment;decide)
    · rw [show 174-(b+c+d)+7+6=187-(b+c+d) by omega]
      exact each 187 57 6 (by unfold validSegment;decide)
    · rw [show 174-(b+c+d)+7+6+6=193-(b+c+d) by omega]
      exact each 193 51 5 (by unfold validSegment;decide)
  simp only [hc,false_and,ite_false,sum_const_zero]

def extraFee (m b c d n v l : ℕ) :=
  ramp (m-(n-v)-Tickets.Joint.saved 84 23 36 (v-(b+c+d)) b c d) 1 l
def extraCol (p q _ _ _ n _ l : ℕ) := ramp (q-n*p) p l

theorem fee_rows (m : ℕ) : rows 84 23 (clipped (baseFee m) (extraFee m)) = bill m := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [base_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [charge,deg_eq]
    change _ = Tickets.Joint.fee 84 23 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
    rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
  intro b c d n v l ok h
  obtain ⟨hv,hn,hh⟩ := ok
  rw [extraFee,ramp_eq (by decide)]
  refine sum_congr rfl fun j hj => ?_
  rw [charge,deg_eq]
  let i := n-(b+c+d)+j
  change _ = Tickets.Joint.fee 84 23 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  have he : offset (i+b+c+d) = n-v+j := by
    rw [offset,show i+b+c+d=n+j by unfold i;omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
    omega
  rw [he,show i-(n-v+j)=v-(b+c+d) by unfold i;omega,Tickets.Joint.fee]
  omega

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 84 23 (clipped (rowCols 173 p q) (extraCol p q)) = heightSum p q := by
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

end Aster71.Contact.JointSeed
end
