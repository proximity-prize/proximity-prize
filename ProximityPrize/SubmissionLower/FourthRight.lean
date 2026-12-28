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

/-- Retain the exponents with n + b + c + d ≤ 228. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 228-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 152 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 152 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 182 76 21).filter
  (fun x => x 2 + x 3 ≤ 33 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 182 ∧ ord x ≤ 76 ∧
    x 3 ≤ 21 ∧ x 2 + x 3 ≤ 33 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 76 21 33 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 76 → d ≤ 21 → c+d ≤ 33 →
      h < Tickets.Joint.fee 76 21 33 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 152 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 182 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 182 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 76 21 33 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 182) (hw : b+2*c+3*d ≤ 76)
    (hd : d ≤ 21) (hc : c+d ≤ 33) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 182) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 182 76 21 d n := by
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
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (153-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (153-(b+c+d)),Tickets.Joint.fee 76 21 33 m i b c d := by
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

/-- Above degree 152 the edge n + b + c + d = 228 cuts each row once. -/
def tailLen (g : ℕ) := min (182-152) (76-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 33 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 76 →
      row b c d = ∑ i ∈ range (153-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 76 21 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 33
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 153-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 182+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 182+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (153-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 76 21 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 228 (76-g) r f u -
    reverseRamp (m+2*g) 228 (76-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 76) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (153-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 76-(b+2*c+3*d)
  let f := 33-(c+d)
  let r := min (21-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 228 (76-g) r f u - reverseRamp (m+2*g) 228 (76-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 76-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 76 := by unfold g;omega
  let i := 76-g-1-j
  let a := 153-g+j
  have he : a+b+c+d=153+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(153+j)-228 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(153+j)-228) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (21-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(228+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 76 21 33 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(153+j)-228)+i=228 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (21-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 76 21 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 76 21 33 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 21 then
    loop (fun c => loop (fun b => g b c d) (76-3*d-2*c+1)) ((76-3*d)/2+1) else 0
def capacity := clipped (rowArea 132040 (136*178353-132040))
def demand (m : ℕ) := clipped (rowBill m)

end Aster71.Contact.JointSeed.FourthRight
end
end JointRows

section FourthRightFast
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Aster71.Contact.JointSeed.FourthRight

@[inline] private def fMin (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

@[inline] private def fMax (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => y | false => x

@[inline] private def fRamp (m s n : ℕ) : ℕ :=
  let j := fMin n (Nat.add (Nat.div m s) 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2

@[inline] private def fClippedRamp (m n r f u : ℕ) : ℕ :=
  let l := fMin n (Nat.add (fMin r (Nat.div u 3)) 1)
  let h := fMin n (fMax l (Nat.add (fMin f (Nat.div (Nat.sub u r) 2)) 1))
  let fr := Nat.add f r
  let j := fMin n (fMax h (Nat.add (Nat.sub u fr) 1))
  Nat.add (Nat.add (Nat.add
    (fRamp m 4 l)
    (fRamp (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (fRamp (Nat.sub (Nat.sub m fr) (Nat.mul 2 h)) 2 (Nat.sub j h)))
    (fRamp (Nat.sub (Nat.sub m u) j) 1 (Nat.sub n j))

@[inline] private def fReverseRamp (m z n r f u : ℕ) : ℕ :=
  let l := fMin n (Nat.add (fMin r (Nat.div u 3)) 1)
  let h := fMin n (fMax l (Nat.add (fMin f (Nat.div (Nat.sub u r) 2)) 1))
  let fr := Nat.add f r
  let j := fMin n (fMax h (Nat.add (Nat.sub u fr) 1))
  let mz := Nat.sub m z
  Nat.add (Nat.add (Nat.add
    (fRamp mz 2 l)
    (fRamp (Nat.sub (Nat.sub mz r) l) 1 (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub mz fr)))
    (fRamp (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) 1 (Nat.sub n j))

@[inline] private def fCapRow (b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  let tl := fMin 30 (Nat.sub 76 g)
  fRamp (Nat.sub 24123968 (Nat.mul g 132040)) 132040 (Nat.add (Nat.sub 153 g) tl)

@[inline] private def fDemRow (m b c d : ℕ) : ℕ :=
  let g := Nat.add (Nat.add b c) d
  let s := Nat.sub 76 (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
  let f := Nat.sub 33 (Nat.add c d)
  let r := fMin (Nat.sub 21 d) f
  let u := fMin
    (fMin (fMin (fMin (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) r))
                (fMin (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) r)))
          (fMin (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
                (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) r) 3)))
    (fMin (Nat.add (Nat.add s f) r)
          (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
  let ng := Nat.sub 76 g
  let tl := fMin 30 ng
  let m2g := Nat.add m (Nat.mul 2 g)
  let base := fClippedRamp m (Nat.sub 153 g) r f u
  let edge := Nat.sub
    (fReverseRamp m2g 228 ng r f u)
    (fReverseRamp m2g 228 (Nat.sub ng tl) r f u)
  Nat.add base edge

private def fLoopB (f : ℕ → ℕ → ℕ → ℕ) (c d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => fLoopB f c d b (Nat.add acc (f b c d))

private def fLoopC (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    match Nat.ble (c + d) 33 with
    | true => fLoopC f d c (Nat.add acc (fLoopB f c d (Nat.add (Nat.sub (Nat.sub 76 (Nat.mul 3 d)) (Nat.mul 2 c)) 1) 0))
    | false => fLoopC f d c acc

def fastSubtotalCap (d : ℕ) : ℕ :=
  match Nat.ble d 21 with
  | true => fLoopC fCapRow d (Nat.add (Nat.div (Nat.sub 76 (Nat.mul 3 d)) 2) 1) 0
  | false => 0

def fastSubtotalDem (m d : ℕ) : ℕ :=
  match Nat.ble d 21 with
  | true => fLoopC (fDemRow m) d (Nat.add (Nat.div (Nat.sub 76 (Nat.mul 3 d)) 2) 1) 0
  | false => 0

private theorem fMin_eq (x y : ℕ) : fMin x y = min x y := by
  dsimp only [fMin]; cases h : Nat.ble x y
  · rw [min_eq_right]
    have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    omega
  · rw [min_eq_left (Nat.ble_eq.mp h)]

private theorem fMax_eq (x y : ℕ) : fMax x y = max x y := by
  dsimp only [fMax]; cases h : Nat.ble x y
  · rw [max_eq_left]
    have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    omega
  · rw [max_eq_right (Nat.ble_eq.mp h)]

private theorem fRamp_eq (m s n : ℕ) : fRamp m s n = ramp m s n := by
  dsimp only [fRamp, ramp]; rw [fMin_eq]; rfl

private theorem fClippedRamp_eq (m n r f u : ℕ) : fClippedRamp m n r f u = clippedRamp m n r f u := by
  dsimp only [fClippedRamp, clippedRamp]; simp only [fMin_eq, fMax_eq, fRamp_eq]; rfl

private theorem fReverseRamp_eq (m z n r f u : ℕ) : fReverseRamp m z n r f u = reverseRamp m z n r f u := by
  dsimp only [fReverseRamp, reverseRamp]; simp only [fMin_eq, fMax_eq, fRamp_eq]; rfl

private theorem fCapRow_eq (b c d : ℕ) : fCapRow b c d = rowArea 132040 (136*178353-132040) b c d := by
  dsimp only [fCapRow, rowArea, tailLen]
  rw [show 136*178353-132040 = 24123968 from by decide +kernel, fRamp_eq, fMin_eq]; rfl

private theorem fDemRow_eq (m b c d : ℕ) : fDemRow m b c d = rowBill m b c d := by
  dsimp only [fDemRow, rowBill, baseFee, edgeFee, tailLen, Tickets.limit]
  rw [fClippedRamp_eq, fReverseRamp_eq, fReverseRamp_eq]; simp only [fMin_eq]; rfl

private theorem f_loop_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    loop f n = loop g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [loop]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem f_loop_zero (n : ℕ) : loop (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ k ih => simp [loop, ih]

private theorem fLoopB_eq (f : ℕ → ℕ → ℕ → ℕ) (c d n acc : ℕ) :
    fLoopB f c d n acc = acc + loop (fun b => f b c d) n := by
  induction n generalizing acc with
  | zero => simp [fLoopB, loop]
  | succ k ih => rw [fLoopB, ih, loop]; change acc + f k c d + loop (fun b => f b c d) k = _; omega

private theorem fLoopC_eq (f : ℕ → ℕ → ℕ → ℕ) (d n acc : ℕ) :
    fLoopC f d n acc = acc + loop (fun c => loop (fun b => clipped f b c d) (76-3*d-2*c+1)) n := by
  induction n generalizing acc with
  | zero => simp [fLoopC, loop]
  | succ c ih =>
    dsimp only [fLoopC]; cases h : Nat.ble (c + d) 33 <;> dsimp only
    · have hgt : ¬ c + d ≤ 33 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
      rw [ih]; conv_rhs => rw [loop]
      have h0 : loop (fun b => clipped f b c d) (76-3*d-2*c+1) = 0 :=
        (f_loop_congr fun b _ => by simp [clipped, hgt]).trans (f_loop_zero _)
      rw [h0, Nat.add_zero]
    · have hle : c + d ≤ 33 := Nat.ble_eq.mp h
      rw [ih, fLoopB_eq, Nat.zero_add]; conv_rhs => rw [loop]
      have heq : loop (fun b => f b c d) (76 - 3 * d - 2 * c + 1) =
          loop (fun b => clipped f b c d) (76 - 3 * d - 2 * c + 1) :=
        f_loop_congr fun b _ => by simp [clipped, hle]
      change acc + loop (fun b => f b c d) (76 - 3 * d - 2 * c + 1) + _ = _
      rw [heq]; omega

private theorem subtotal_eq_fLoopC (row : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hrow : ∀ b c d, f b c d = row b c d) (d : ℕ) :
    subtotal (clipped row) d = match Nat.ble d 21 with
      | true => fLoopC f d (Nat.add (Nat.div (Nat.sub 76 (Nat.mul 3 d)) 2) 1) 0
      | false => 0 := by
  unfold subtotal
  cases h : Nat.ble d 21 <;> dsimp only
  · have hgt : ¬ d ≤ 21 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    simp [hgt]
  · have hle : d ≤ 21 := Nat.ble_eq.mp h
    rw [if_pos hle, fLoopC_eq, Nat.zero_add]
    refine f_loop_congr fun c _ => f_loop_congr fun b _ => ?_
    dsimp only [clipped]; split <;> [exact (hrow b c d).symm; rfl]

theorem subtotal_cap_fast (d : ℕ) : subtotal capacity d = fastSubtotalCap d := by
  unfold capacity fastSubtotalCap
  exact subtotal_eq_fLoopC _ fCapRow fCapRow_eq d

theorem subtotal_dem_fast (m d : ℕ) : subtotal (demand m) d = fastSubtotalDem m d := by
  unfold demand fastSubtotalDem
  exact subtotal_eq_fLoopC _ (fDemRow m) (fDemRow_eq m) d

end Aster71.Contact.JointSeed.FourthRight
end FourthRightFast
