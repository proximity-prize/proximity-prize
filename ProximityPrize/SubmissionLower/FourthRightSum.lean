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

/-- Retain the exponents with n + b + c + d ≤ 250. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 250-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 166 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 166 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 200 84 23).filter
  (fun x => x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 200 ∧ ord x ≤ 84 ∧
    x 3 ≤ 23 ∧ x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 84 23 37 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 84 → d ≤ 23 → c+d ≤ 37 →
      h < Tickets.Joint.fee 84 23 37 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 166 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 200 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 200 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 84 23 37 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 200) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 200 84 23 d n := by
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
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (167-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (167-(b+c+d)),Tickets.Joint.fee 84 23 37 m i b c d := by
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

/-- Above degree 166 the edge n + b + c + d = 250 cuts each row once. -/
def tailLen (g : ℕ) := min (200-166) (84-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 37 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 84 →
      row b c d = ∑ i ∈ range (167-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 84 23 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 37
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 167-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 200+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 200+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (167-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 84 23 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 250 (84-g) r f u -
    reverseRamp (m+2*g) 250 (84-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 84) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (167-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 250 (84-g) r f u - reverseRamp (m+2*g) 250 (84-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 84-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 84 := by unfold g;omega
  let i := 84-g-1-j
  let a := 167-g+j
  have he : a+b+c+d=167+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(167+j)-250 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(167+j)-250) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (23-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(250+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 84 23 37 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(167+j)-250)+i=250 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (23-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 84 23 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 84 23 37 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 23 then
    loop (fun c => loop (fun b => g b c d) (84-3*d-2*c+1)) ((84-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (149*178324-132078))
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

theorem sum0 : subtotal capacity 0 = 3062288382138 ∧ subtotal (demand 149) 0 = 10436573 ∧ subtotal (demand 145) 0 = 9746251 ∧ subtotal (demand 144) 0 = 9577814 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2874013104540 ∧ subtotal (demand 149) 1 = 9952813 ∧ subtotal (demand 145) 1 = 9294777 ∧ subtotal (demand 144) 1 = 9134155 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2690192955640 ∧ subtotal (demand 149) 2 = 9470513 ∧ subtotal (demand 145) 2 = 8845219 ∧ subtotal (demand 144) 2 = 8692533 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2510939857720 ∧ subtotal (demand 149) 3 = 8989407 ∧ subtotal (demand 145) 3 = 8397207 ∧ subtotal (demand 144) 3 = 8252552 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2336365733062 ∧ subtotal (demand 149) 4 = 8509349 ∧ subtotal (demand 145) 4 = 7950491 ∧ subtotal (demand 144) 4 = 7813936 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2166582503948 ∧ subtotal (demand 149) 5 = 8030313 ∧ subtotal (demand 145) 5 = 7504941 ∧ subtotal (demand 144) 5 = 7376529 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 2001702092660 ∧ subtotal (demand 149) 6 = 7552393 ∧ subtotal (demand 145) 6 = 7060547 ∧ subtotal (demand 144) 6 = 6940295 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1841836421480 ∧ subtotal (demand 149) 7 = 7075803 ∧ subtotal (demand 145) 7 = 6617419 ∧ subtotal (demand 144) 7 = 6505318 := by decide +kernel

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

theorem sum8 : subtotal capacity 8 = 1687097412690 ∧ subtotal (demand 149) 8 = 6600877 ∧ subtotal (demand 145) 8 = 6175787 ∧ subtotal (demand 144) 8 = 6071802 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1537596988572 ∧ subtotal (demand 149) 9 = 6128069 ∧ subtotal (demand 145) 9 = 5736001 ∧ subtotal (demand 144) 9 = 5640071 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1393447071408 ∧ subtotal (demand 149) 10 = 5657953 ∧ subtotal (demand 145) 10 = 5298531 ∧ subtotal (demand 144) 10 = 5210569 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1254759583480 ∧ subtotal (demand 149) 11 = 5191223 ∧ subtotal (demand 145) 11 = 4863967 ∧ subtotal (demand 144) 11 = 4783860 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1123437191080 ∧ subtotal (demand 149) 12 = 4737019 ∧ subtotal (demand 145) 12 = 4440847 ∧ subtotal (demand 144) 12 = 4368334 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 997822887948 ∧ subtotal (demand 149) 13 = 4288410 ∧ subtotal (demand 145) 13 = 4022618 ∧ subtotal (demand 144) 13 = 3957530 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 879841287922 ∧ subtotal (demand 149) 14 = 3855104 ∧ subtotal (demand 145) 14 = 3618374 ∧ subtotal (demand 144) 14 = 3560391 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 767813833430 ∧ subtotal (demand 149) 15 = 3430132 ∧ subtotal (demand 145) 15 = 3221536 ∧ subtotal (demand 144) 15 = 3170433 := by decide +kernel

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

theorem sum16 : subtotal capacity 16 = 663687217934 ∧ subtotal (demand 149) 16 = 3023788 ∧ subtotal (demand 145) 16 = 2841772 ∧ subtotal (demand 144) 16 = 2797170 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 565761200472 ∧ subtotal (demand 149) 17 = 2629047 ∧ subtotal (demand 145) 17 = 2472459 ∧ subtotal (demand 144) 17 = 2434077 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 476004686208 ∧ subtotal (demand 149) 18 = 2256807 ∧ subtotal (demand 145) 18 = 2123859 ∧ subtotal (demand 144) 18 = 2091262 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 392696188710 ∧ subtotal (demand 149) 19 = 1899971 ∧ subtotal (demand 145) 19 = 1789303 ∧ subtotal (demand 144) 19 = 1762161 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 317829417698 ∧ subtotal (demand 149) 20 = 1570075 ∧ subtotal (demand 145) 20 = 1479693 ∧ subtotal (demand 144) 20 = 1457520 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 249664943220 ∧ subtotal (demand 149) 21 = 1259960 ∧ subtotal (demand 145) 21 = 1188312 ∧ subtotal (demand 144) 21 = 1170730 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 190223177350 ∧ subtotal (demand 149) 22 = 981834 ∧ subtotal (demand 145) 22 = 926722 ∧ subtotal (demand 144) 22 = 913194 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 137746837008 ∧ subtotal (demand 149) 23 = 728460 ∧ subtotal (demand 145) 23 = 688140 ∧ subtotal (demand 144) 23 = 678240 := by decide +kernel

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

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 149) 24 = 0 ∧ subtotal (demand 145) 24 = 0 ∧ subtotal (demand 144) 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 149) 25 = 0 ∧ subtotal (demand 145) 25 = 0 ∧ subtotal (demand 144) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 149) 26 = 0 ∧ subtotal (demand 145) 26 = 0 ∧ subtotal (demand 144) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 149) 27 = 0 ∧ subtotal (demand 145) 27 = 0 ∧ subtotal (demand 144) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 149) 28 = 0 ∧ subtotal (demand 145) 28 = 0 ∧ subtotal (demand 144) 28 = 0 := by decide +kernel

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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<29 → subtotal g i = data i) :
    rows 84 23 g = loop data 29 := by
  unfold rows
  rw [show 84/3+1=29 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([3062288382138, 2874013104540, 2690192955640, 2510939857720, 2336365733062, 2166582503948, 2001702092660, 1841836421480, 1687097412690, 1537596988572, 1393447071408, 1254759583480, 1123437191080, 997822887948, 879841287922, 767813833430, 663687217934, 565761200472, 476004686208, 392696188710, 317829417698, 249664943220, 190223177350, 137746837008, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([10436573, 9952813, 9470513, 8989407, 8509349, 8030313, 7552393, 7075803, 6600877, 6128069, 5657953, 5191223, 4737019, 4288410, 3855104, 3430132, 3023788, 2629047, 2256807, 1899971, 1570075, 1259960, 981834, 728460, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([9746251, 9294777, 8845219, 8397207, 7950491, 7504941, 7060547, 6617419, 6175787, 5736001, 5298531, 4863967, 4440847, 4022618, 3618374, 3221536, 2841772, 2472459, 2123859, 1789303, 1479693, 1188312, 926722, 688140, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([9577814, 9134155, 8692533, 8252552, 7813936, 7376529, 6940295, 6505318, 6071802, 5640071, 5210569, 4783860, 4368334, 3957530, 3560391, 3170433, 2797170, 2434077, 2091262, 1762161, 1457520, 1170730, 913194, 678240, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<29) :
    subtotal capacity i = value0 i ∧ subtotal (demand 149) i = value1 i ∧ subtotal (demand 145) i = value2 i ∧ subtotal (demand 144) i = value3 i := by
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
  · exact sum28
theorem calc0 : heightSum 132078 (149*178324-132078) = 32119350976318 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 149 = 124255893 := by
  rw [← fee_rows 149]
  refine Eq.trans (table (demand 149) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 145 = 116304773 := by
  rw [← fee_rows 145]
  refine Eq.trans (table (demand 145) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 144 = 114360476 := by
  rw [← fee_rows 144]
  refine Eq.trans (table (demand 144) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
