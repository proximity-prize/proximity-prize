import ProximityPrize.SubmissionLower.JointRamp

set_option Elab.async false
-- Source module FourthLeftSum
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 249. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 249-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 162 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 162 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 198 87 24).filter
  (fun x => x 2 + x 3 ≤ 38 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 198 ∧ ord x ≤ 87 ∧
    x 3 ≤ 24 ∧ x 2 + x 3 ≤ 38 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 87 24 38 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 198) (hw : b+2*c+3*d ≤ 87)
    (hd : d ≤ 24) (hc : c+d ≤ 38) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 87 → d ≤ 24 → c+d ≤ 38 →
      h < Tickets.Joint.fee 87 24 38 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 162 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 198 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 198 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 87 24 38 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 198) (hw : b+2*c+3*d ≤ 87)
    (hd : d ≤ 24) (hc : c+d ≤ 38) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 198) (hw : b+2*c+3*d ≤ 87)
    (hd : d ≤ 24) (hc : c+d ≤ 38) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 198) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 198 87 24 d n := by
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

end Aster71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 87-(b+2*c+3*d)
  let f := 38-(c+d)
  let r := min (24-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (163-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (163-(b+c+d)),Tickets.Joint.fee 87 24 38 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 162 the edge n + b + c + d = 249 cuts each row once. -/
def tailLen (g : ℕ) := min (198-162) (87-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 38 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 87 →
      row b c d = ∑ i ∈ range (163-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 87 24 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 38
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 163-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 198+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 198+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (163-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 87 24 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 87-(b+2*c+3*d)
  let f := 38-(c+d)
  let r := min (24-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 249 (87-g) r f u -
    reverseRamp (m+2*g) 249 (87-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 87) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (163-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 87-(b+2*c+3*d)
  let f := 38-(c+d)
  let r := min (24-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 249 (87-g) r f u - reverseRamp (m+2*g) 249 (87-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 87-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 87 := by unfold g;omega
  let i := 87-g-1-j
  let a := 163-g+j
  have he : a+b+c+d=163+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(163+j)-249 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(163+j)-249) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (24-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(249+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 87 24 38 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(163+j)-249)+i=249 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (24-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 87 24 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 87 24 38 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 24 then
    loop (fun c => loop (fun b => g b c d) (87-3*d-2*c+1)) ((87-3*d)/2+1) else 0
def capacity := clipped (rowArea 132078 (147*178324-0))
def demand (m : ℕ) := clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthLeft
end
end JointRows

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 3145523474256 ∧ subtotal (demand 147) 0 = 10545096 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2959677302514 ∧ subtotal (demand 147) 1 = 10077496 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2777988615036 ∧ subtotal (demand 147) 2 = 9611807 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2600567510904 ∧ subtotal (demand 147) 3 = 9147603 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2427524089200 ∧ subtotal (demand 147) 4 = 8684578 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2258968449006 ∧ subtotal (demand 147) 5 = 8222546 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 2095010689404 ∧ subtotal (demand 147) 6 = 7761441 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1935760909476 ∧ subtotal (demand 147) 7 = 7301317 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum8 : subtotal capacity 8 = 1781329208304 ∧ subtotal (demand 147) 8 = 6842348 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1631825684970 ∧ subtotal (demand 147) 9 = 6384828 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1487360438556 ∧ subtotal (demand 147) 10 = 5929171 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1348043568144 ∧ subtotal (demand 147) 11 = 5475911 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1213985172816 ∧ subtotal (demand 147) 12 = 5025702 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 1087027854660 ∧ subtotal (demand 147) 13 = 4587393 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 965570668572 ∧ subtotal (demand 147) 14 = 4154256 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 851477807538 ∧ subtotal (demand 147) 15 = 3735702 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum16 : subtotal capacity 16 = 743127131790 ∧ subtotal (demand 147) 16 = 3324971 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 642404557290 ∧ subtotal (demand 147) 17 = 2932054 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 547666617528 ∧ subtotal (demand 147) 18 = 2550141 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 460821083520 ∧ subtotal (demand 147) 19 = 2189821 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 380203441590 ∧ subtotal (demand 147) 20 = 1844217 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 307745593974 ∧ subtotal (demand 147) 21 = 1524546 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 241765281780 ∧ subtotal (demand 147) 22 = 1223872 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 184220752950 ∧ subtotal (demand 147) 23 = 954078 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum24 : subtotal capacity 24 = 133412252112 ∧ subtotal (demand 147) 24 = 708156 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 147) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 147) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 147) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 147) 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 147) 29 = 0 := by decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<30 → subtotal g i = data i) :
    rows 87 24 g = loop data 30 := by
  unfold rows
  rw [show 87/3+1=30 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([3145523474256, 2959677302514, 2777988615036, 2600567510904, 2427524089200, 2258968449006, 2095010689404, 1935760909476, 1781329208304, 1631825684970, 1487360438556, 1348043568144, 1213985172816, 1087027854660, 965570668572, 851477807538, 743127131790, 642404557290, 547666617528, 460821083520, 380203441590, 307745593974, 241765281780, 184220752950, 133412252112, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([10545096, 10077496, 9611807, 9147603, 8684578, 8222546, 7761441, 7301317, 6842348, 6384828, 5929171, 5475911, 5025702, 4587393, 4154256, 3735702, 3324971, 2932054, 2550141, 2189821, 1844217, 1524546, 1223872, 954078, 708156, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<30) :
    subtotal capacity i = value0 i ∧ subtotal (demand 147) i = value1 i := by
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
  · exact sum29
theorem calc0 : heightSum 132078 (147*178324-0) = 34209008155890 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 147 = 130739051 := by
  rw [← fee_rows 147]
  refine Eq.trans (table (demand 147) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
end

-- Source module FourthRightSum
section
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

/-- Retain the exponents with n + b + c + d ≤ 247. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 247-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 163 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 163 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 197 84 23).filter
  (fun x => x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 197 ∧ ord x ≤ 84 ∧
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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 197) (hw : b+2*c+3*d ≤ 84)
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
          have : q ≤ 163 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 197 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 197 by omega,hw,hd,hc,he'⟩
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

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 197) (hw : b+2*c+3*d ≤ 84)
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 197) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 197) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 197 84 23 d n := by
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
  clippedRamp m (164-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (164-(b+c+d)),Tickets.Joint.fee 84 23 37 m i b c d := by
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

/-- Above degree 163 the edge n + b + c + d = 247 cuts each row once. -/
def tailLen (g : ℕ) := min (197-163) (84-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 37 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 84 →
      row b c d = ∑ i ∈ range (164-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 84 23 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 37
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 164-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 197+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 197+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (164-(b+c+d)+tailLen (b+c+d))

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
  reverseRamp (m+2*g) 247 (84-g) r f u -
    reverseRamp (m+2*g) 247 (84-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 84) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (164-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 247 (84-g) r f u - reverseRamp (m+2*g) 247 (84-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 84-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 84 := by unfold g;omega
  let i := 84-g-1-j
  let a := 164-g+j
  have he : a+b+c+d=164+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(164+j)-247 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(164+j)-247) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (23-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(247+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 84 23 37 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(164+j)-247)+i=247 := by unfold i; omega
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
def capacity := clipped (rowArea 132078 (147*178324-132078))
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

theorem sum0 : subtotal capacity 0 = 2959677302514 ∧ subtotal (demand 147) 0 = 10077496 ∧ subtotal (demand 143) 0 = 9402361 ∧ subtotal (demand 142) 0 = 9237844 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 2777988615036 ∧ subtotal (demand 147) 1 = 9611807 ∧ subtotal (demand 143) 1 = 8967915 ∧ subtotal (demand 142) 1 = 8810937 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 2600567510904 ∧ subtotal (demand 147) 2 = 9147603 ∧ subtotal (demand 143) 2 = 8535446 ∧ subtotal (demand 142) 2 = 8386138 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 2427524089200 ∧ subtotal (demand 147) 3 = 8684578 ∧ subtotal (demand 143) 3 = 8104544 ∧ subtotal (demand 142) 3 = 7963011 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 2258968449006 ∧ subtotal (demand 147) 4 = 8222546 ∧ subtotal (demand 143) 4 = 7674919 ∧ subtotal (demand 142) 4 = 7541240 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 2095010689404 ∧ subtotal (demand 147) 5 = 7761441 ∧ subtotal (demand 143) 5 = 7246401 ∧ subtotal (demand 142) 5 = 7120629 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 1935760909476 ∧ subtotal (demand 147) 6 = 7301317 ∧ subtotal (demand 143) 6 = 6818940 ∧ subtotal (demand 142) 6 = 6701102 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 1781329208304 ∧ subtotal (demand 147) 7 = 6842348 ∧ subtotal (demand 143) 7 = 6392606 ∧ subtotal (demand 142) 7 = 6282703 := by decide +kernel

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

theorem sum8 : subtotal capacity 8 = 1631825684970 ∧ subtotal (demand 147) 8 = 6384828 ∧ subtotal (demand 143) 8 = 5967589 ∧ subtotal (demand 142) 8 = 5865596 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 1487360438556 ∧ subtotal (demand 147) 9 = 5929171 ∧ subtotal (demand 143) 9 = 5544199 ∧ subtotal (demand 142) 9 = 5450065 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 1348043568144 ∧ subtotal (demand 147) 10 = 5475911 ∧ subtotal (demand 143) 10 = 5122866 ∧ subtotal (demand 142) 10 = 5036514 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 1213985172816 ∧ subtotal (demand 147) 11 = 5025702 ∧ subtotal (demand 143) 11 = 4704140 ∧ subtotal (demand 142) 11 = 4625467 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 1087027854660 ∧ subtotal (demand 147) 12 = 4587393 ∧ subtotal (demand 143) 12 = 4296276 ∧ subtotal (demand 142) 12 = 4225033 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 965570668572 ∧ subtotal (demand 147) 13 = 4154256 ∧ subtotal (demand 143) 13 = 3892916 ∧ subtotal (demand 142) 13 = 3828944 := by decide +kernel
theorem sum14 : subtotal capacity 14 = 851477807538 ∧ subtotal (demand 147) 14 = 3735702 ∧ subtotal (demand 143) 14 = 3502865 ∧ subtotal (demand 142) 14 = 3445856 := by decide +kernel
theorem sum15 : subtotal capacity 15 = 743127131790 ∧ subtotal (demand 147) 15 = 3324971 ∧ subtotal (demand 143) 15 = 3119745 ∧ subtotal (demand 142) 15 = 3069484 := by decide +kernel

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

theorem sum16 : subtotal capacity 16 = 642404557290 ∧ subtotal (demand 147) 16 = 2932054 ∧ subtotal (demand 143) 16 = 2752929 ∧ subtotal (demand 142) 16 = 2709049 := by decide +kernel
theorem sum17 : subtotal capacity 17 = 547666617528 ∧ subtotal (demand 147) 17 = 2550141 ∧ subtotal (demand 143) 17 = 2396001 ∧ subtotal (demand 142) 17 = 2358231 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 460821083520 ∧ subtotal (demand 147) 18 = 2189821 ∧ subtotal (demand 143) 18 = 2058921 ∧ subtotal (demand 142) 18 = 2026836 := by decide +kernel
theorem sum19 : subtotal capacity 19 = 380203441590 ∧ subtotal (demand 147) 19 = 1844217 ∧ subtotal (demand 143) 19 = 1735229 ∧ subtotal (demand 142) 19 = 1708507 := by decide +kernel
theorem sum20 : subtotal capacity 20 = 307745593974 ∧ subtotal (demand 147) 20 = 1524546 ∧ subtotal (demand 143) 20 = 1435516 ∧ subtotal (demand 142) 20 = 1413681 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 241765281780 ∧ subtotal (demand 147) 21 = 1223872 ∧ subtotal (demand 143) 21 = 1153280 ∧ subtotal (demand 142) 21 = 1135962 := by decide +kernel
theorem sum22 : subtotal capacity 22 = 184220752950 ∧ subtotal (demand 147) 22 = 954078 ∧ subtotal (demand 143) 22 = 899766 ∧ subtotal (demand 142) 22 = 886438 := by decide +kernel
theorem sum23 : subtotal capacity 23 = 133412252112 ∧ subtotal (demand 147) 23 = 708156 ∧ subtotal (demand 143) 23 = 668412 ∧ subtotal (demand 142) 23 = 658656 := by decide +kernel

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

theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 147) 24 = 0 ∧ subtotal (demand 143) 24 = 0 ∧ subtotal (demand 142) 24 = 0 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 147) 25 = 0 ∧ subtotal (demand 143) 25 = 0 ∧ subtotal (demand 142) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 147) 26 = 0 ∧ subtotal (demand 143) 26 = 0 ∧ subtotal (demand 142) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 147) 27 = 0 ∧ subtotal (demand 143) 27 = 0 ∧ subtotal (demand 142) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 147) 28 = 0 ∧ subtotal (demand 143) 28 = 0 ∧ subtotal (demand 142) 28 = 0 := by decide +kernel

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

def value0 (i : ℕ) := ([2959677302514, 2777988615036, 2600567510904, 2427524089200, 2258968449006, 2095010689404, 1935760909476, 1781329208304, 1631825684970, 1487360438556, 1348043568144, 1213985172816, 1087027854660, 965570668572, 851477807538, 743127131790, 642404557290, 547666617528, 460821083520, 380203441590, 307745593974, 241765281780, 184220752950, 133412252112, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([10077496, 9611807, 9147603, 8684578, 8222546, 7761441, 7301317, 6842348, 6384828, 5929171, 5475911, 5025702, 4587393, 4154256, 3735702, 3324971, 2932054, 2550141, 2189821, 1844217, 1524546, 1223872, 954078, 708156, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([9402361, 8967915, 8535446, 8104544, 7674919, 7246401, 6818940, 6392606, 5967589, 5544199, 5122866, 4704140, 4296276, 3892916, 3502865, 3119745, 2752929, 2396001, 2058921, 1735229, 1435516, 1153280, 899766, 668412, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([9237844, 8810937, 8386138, 7963011, 7541240, 7120629, 6701102, 6282703, 5865596, 5450065, 5036514, 4625467, 4225033, 3828944, 3445856, 3069484, 2709049, 2358231, 2026836, 1708507, 1413681, 1135962, 886438, 658656, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<29) :
    subtotal capacity i = value0 i ∧ subtotal (demand 147) i = value1 i ∧ subtotal (demand 143) i = value2 i ∧ subtotal (demand 142) i = value3 i := by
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
theorem calc0 : heightSum 132078 (147*178324-132078) = 31063484681634 := by
  rw [← col_rows (show 0<132078 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 147 = 120193955 := by
  rw [← fee_rows 147]
  refine Eq.trans (table (demand 147) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 143 = 112393782 := by
  rw [← fee_rows 143]
  refine Eq.trans (table (demand 143) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 142 = 110487923 := by
  rw [← fee_rows 142]
  refine Eq.trans (table (demand 142) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
end
