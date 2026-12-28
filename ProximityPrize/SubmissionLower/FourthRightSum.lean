import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.JointRamp
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 243. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 243-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 161 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 161 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 194 82 22).filter
  (fun x => x 2 + x 3 ≤ 36 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 194 ∧ ord x ≤ 82 ∧
    x 3 ≤ 22 ∧ x 2 + x 3 ≤ 36 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 82 22 36 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 82 → d ≤ 22 → c+d ≤ 36 →
      h < Tickets.Joint.fee 82 22 36 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 161 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 194 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 194 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 82 22 36 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 194) (hw : b+2*c+3*d ≤ 82)
    (hd : d ≤ 22) (hc : c+d ≤ 36) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 194) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 194 82 22 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

end Aster71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (162-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (162-(b+c+d)),Tickets.Joint.fee 82 22 36 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 161 the edge n + b + c + d = 243 cuts each row once. -/
def tailLen (g : ℕ) := min (194-161) (82-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 36 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 82 →
      row b c d = ∑ i ∈ range (162-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 82 22 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 36
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 162-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 194+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 194+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (162-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 82 22 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 243 (82-g) r f u -
    reverseRamp (m+2*g) 243 (82-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 82) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (162-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 82-(b+2*c+3*d)
  let f := 36-(c+d)
  let r := min (22-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 243 (82-g) r f u - reverseRamp (m+2*g) 243 (82-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 82-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 82 := by unfold g;omega
  let i := 82-g-1-j
  let a := 162-g+j
  have he : a+b+c+d=162+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(162+j)-243 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(162+j)-243) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (22-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(243+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 82 22 36 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(162+j)-243)+i=243 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (22-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 82 22 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 82 22 36 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 22 then
    loop (fun c => loop (fun b => g b c d) (82-3*d-2*c+1)) ((82-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (145*178344-132078))
def demand (m : ℕ) := clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthRight
end
end JointRows

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 2760556433850 ∧ subtotal (demand 145) 0 = 9411392 ∧ subtotal (demand 141) 0 = 8772515 ∧ subtotal (demand 140) 0 = 8616867 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2586998258640 ∧ subtotal (demand 145) 1 = 8965648 ∧ subtotal (demand 141) 1 = 8357248 ∧ subtotal (demand 140) 1 = 8208954 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2417642223900 ∧ subtotal (demand 145) 2 = 8521302 ∧ subtotal (demand 141) 2 = 7943831 ∧ subtotal (demand 140) 2 = 7803012 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2252597570658 ∧ subtotal (demand 145) 3 = 8078092 ∧ subtotal (demand 141) 3 = 7531898 ∧ subtotal (demand 140) 3 = 7398649 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2091973539942 ∧ subtotal (demand 145) 4 = 7635876 ∧ subtotal (demand 141) 4 = 7121203 ∧ subtotal (demand 140) 4 = 6995593 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 1935879372780 ∧ subtotal (demand 145) 5 = 7194632 ∧ subtotal (demand 141) 5 = 6711620 ∧ subtotal (demand 140) 5 = 6593692 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1784424310200 ∧ subtotal (demand 145) 6 = 6754458 ∧ subtotal (demand 141) 6 = 6303143 ∧ subtotal (demand 140) 6 = 6192914 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1637717593230 ∧ subtotal (demand 145) 7 = 6315572 ∧ subtotal (demand 141) 7 = 5895886 ∧ subtotal (demand 140) 7 = 5793347 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1495868462898 ∧ subtotal (demand 145) 8 = 5878312 ∧ subtotal (demand 141) 8 = 5490083 ∧ subtotal (demand 140) 8 = 5395199 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1358986160232 ∧ subtotal (demand 145) 9 = 5443136 ∧ subtotal (demand 141) 9 = 5086088 ∧ subtotal (demand 140) 9 = 4998798 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1227179926260 ∧ subtotal (demand 145) 10 = 5010622 ∧ subtotal (demand 141) 10 = 4684375 ∧ subtotal (demand 140) 10 = 4604592 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1100559002010 ∧ subtotal (demand 145) 11 = 4581468 ∧ subtotal (demand 141) 11 = 4285538 ∧ subtotal (demand 140) 11 = 4213149 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 980929407870 ∧ subtotal (demand 145) 12 = 4164418 ∧ subtotal (demand 141) 12 = 3897731 ∧ subtotal (demand 140) 12 = 3832478 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 866724842658 ∧ subtotal (demand 145) 13 = 3752935 ∧ subtotal (demand 141) 13 = 3514783 ∧ subtotal (demand 140) 13 = 3456497 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 759772695990 ∧ subtotal (demand 145) 14 = 3356325 ∧ subtotal (demand 141) 14 = 3145398 ∧ subtotal (demand 140) 14 = 3093762 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 658485693690 ∧ subtotal (demand 145) 15 = 2968019 ∧ subtotal (demand 141) 15 = 2783385 ∧ subtotal (demand 140) 15 = 2738174 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum16 : subtotal capacity 16 = 564712726680 ∧ subtotal (demand 145) 16 = 2597903 ∧ subtotal (demand 141) 16 = 2438016 ∧ subtotal (demand 140) 16 = 2398854 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 476845415712 ∧ subtotal (demand 145) 17 = 2239358 ∧ subtotal (demand 141) 17 = 2103062 ∧ subtotal (demand 140) 17 = 2069668 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 396754312500 ∧ subtotal (demand 145) 18 = 1902868 ∧ subtotal (demand 141) 18 = 1788386 ∧ subtotal (demand 140) 18 = 1760328 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 322810652892 ∧ subtotal (demand 145) 19 = 1581751 ∧ subtotal (demand 141) 19 = 1487723 ∧ subtotal (demand 140) 19 = 1464671 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 256909587480 ∧ subtotal (demand 145) 20 = 1287127 ∧ subtotal (demand 141) 20 = 1211571 ∧ subtotal (demand 140) 20 = 1193042 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 197405104710 ∧ subtotal (demand 145) 21 = 1012259 ∧ subtotal (demand 141) 21 = 953623 ∧ subtotal (demand 140) 21 = 939239 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 146218479210 ∧ subtotal (demand 145) 22 = 768933 ∧ subtotal (demand 141) 22 = 725031 ∧ subtotal (demand 140) 22 = 714258 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 0 ∧ subtotal (demand 145) 23 = 0 ∧ subtotal (demand 141) 23 = 0 ∧ subtotal (demand 140) 23 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 145) 24 = 0 ∧ subtotal (demand 141) 24 = 0 ∧ subtotal (demand 140) 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 145) 25 = 0 ∧ subtotal (demand 141) 25 = 0 ∧ subtotal (demand 140) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 145) 26 = 0 ∧ subtotal (demand 141) 26 = 0 ∧ subtotal (demand 140) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 145) 27 = 0 ∧ subtotal (demand 141) 27 = 0 ∧ subtotal (demand 140) 27 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<28 → subtotal g i = data i) :
    rows 82 22 g = loop data 28 := by
  unfold rows
  rw [show 82/3+1=28 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([2760556433850, 2586998258640, 2417642223900, 2252597570658, 2091973539942, 1935879372780, 1784424310200, 1637717593230, 1495868462898, 1358986160232, 1227179926260, 1100559002010, 980929407870, 866724842658, 759772695990, 658485693690, 564712726680, 476845415712, 396754312500, 322810652892, 256909587480, 197405104710, 146218479210, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([9411392, 8965648, 8521302, 8078092, 7635876, 7194632, 6754458, 6315572, 5878312, 5443136, 5010622, 4581468, 4164418, 3752935, 3356325, 2968019, 2597903, 2239358, 1902868, 1581751, 1287127, 1012259, 768933, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([8772515, 8357248, 7943831, 7531898, 7121203, 6711620, 6303143, 5895886, 5490083, 5086088, 4684375, 4285538, 3897731, 3514783, 3145398, 2783385, 2438016, 2103062, 1788386, 1487723, 1211571, 953623, 725031, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([8616867, 8208954, 7803012, 7398649, 6995593, 6593692, 6192914, 5793347, 5395199, 4998798, 4604592, 4213149, 3832478, 3456497, 3093762, 2738174, 2398854, 2069668, 1760328, 1464671, 1193042, 939239, 714258, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<28) :
    subtotal capacity i = value0 i ∧ subtotal (demand 145) i = value1 i ∧ subtotal (demand 141) i = value2 i ∧ subtotal (demand 140) i = value3 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
theorem calc0 : heightSum 132078 (145*178344-132078) = 28277951773992 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 145 = 109422406 := by
  rw [← fee_rows 145]
  refine Eq.trans (table (demand 145) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 141 = 102232137 := by
  rw [← fee_rows 141]
  refine Eq.trans (table (demand 141) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 140 = 100475737 := by
  rw [← fee_rows 140]
  refine Eq.trans (table (demand 140) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
