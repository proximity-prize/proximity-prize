import ProximityPrize.SubmissionLower.P16RegularGauge
import ProximityPrize.SubmissionLower.P16Arc021
import ProximityPrize.SubmissionLower.P16BevelBank
import ProximityPrize.SubmissionLower.P16Slateord10_8
import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.P16Arc020
import ProximityPrize.SubmissionLower.P16JointValuesD

set_option linter.all false
set_option Elab.async false

section UnitBevelPoint
-- MidCost

set_option autoImplicit false

section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.MidCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 144500 63000 63000
def headroom (n g : ℕ) := n ≤ 126643 ∨ g ≤ 63000-notch (144500-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 107530 x
def newFee (x : Shape) :=
  if x.degree ≤ 126643 then old x else
  max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 107530-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 17857).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)

def point (i j d s : ℕ) : Shape :=
  vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 17857 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 144500-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 63000
  omega

theorem covered (hx : x ∈ allBox) (ht : 126643 < x.degree)
    (hj : x 2+2*x 3 < notch (144500-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (144500-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw

  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem off_grid (hx : x ∈ allBox) (hz : x ∉ gridSet.image toPoint) :
    0 ≤ diff x := by
  have ho := full_cost x
  have hw := (entry.mp (show x ∈ entries 144500 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    have hn := notch_hi (144500-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (144500-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=81500-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 144500-(144500-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬144500-i ≤ 126643)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (29405339901726933349:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    29405339901726933349 + ∑ x ∈ kept, newFee x ≤ cost 144500 63000 63000 107530 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 144500 63000 63000 107530 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Pine71.Contact.MidCut
end
end MidCost

section MidBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.MidCut
open Pine71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 126643 then 0 else n-(63000-notch (144500-n))
def tiles := kept

theorem tile : x ∈ tiles ↔ x.degree ≤ 144500 ∧ ord x ≤ 63000 ∧
    x 3 ≤ 63000 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 63000 → d ≤ 63000 →
      h < Tickets.fee 63000 63000 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 126643 ∨ i = q-(63000-notch (144500-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 144500 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 144500 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 144500) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 144500-(a+b+c+d) ≤ 144500-(i+b+c+d) by omega)) 63000)))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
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

theorem collect_physical : collect k d n ≤ physical k 144500 63000 63000 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  rw [tiles,kept,allBox] at ha
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 144500 63000 63000 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 144500 63000 63000 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)


/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 107530 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega

theorem saving : bill 107530 + 29405339901726933349 ≤ cost 144500 63000 63000 107530 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 144500 63000 63000 d n + 3*columns 142598 23527 23527 d n +
      3*columns 140580 21536 21536 d n +
      3*columns 138418 19412 19412 d n +
      3*columns 136067 17118 17118 d n +
      3*columns 133453 14592 14592 d n +
      3*columns 130435 11720 11720 d n +
      3*columns 126643 8225 8225 d n +
      Fintype.card ι * 29405339901726933349 ≤
    3*columns 144500 23527 23527 d n +
      3*columns 142598 21536 21536 d n +
      3*columns 140580 19412 19412 d n +
      3*columns 138418 17118 17118 d n +
      3*columns 136067 14592 14592 d n +
      3*columns 133453 11720 11720 d n +
      3*columns 130435 8225 8225 d n +
      Fintype.card ι * cost 144500 63000 63000 107530 +
      finrank k (vault pin msg 107530 144500 63000 63000 d n) := by
  have he := estimate pin msg 107530 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 63000 ≤ 142598) (by decide : 142598 ≤ 144500)
    (by decide : 39472+23527+1=63000) d n
  have hl1 := lost_bound (by decide : 63000 ≤ 140580) (by decide : 140580 ≤ 142598)
    (by decide : 41463+21536+1=63000) d n
  have hl2 := lost_bound (by decide : 63000 ≤ 138418) (by decide : 138418 ≤ 140580)
    (by decide : 43587+19412+1=63000) d n
  have hl3 := lost_bound (by decide : 63000 ≤ 136067) (by decide : 136067 ≤ 138418)
    (by decide : 45881+17118+1=63000) d n
  have hl4 := lost_bound (by decide : 63000 ≤ 133453) (by decide : 133453 ≤ 136067)
    (by decide : 48407+14592+1=63000) d n
  have hl5 := lost_bound (by decide : 63000 ≤ 130435) (by decide : 130435 ≤ 133453)
    (by decide : 51279+11720+1=63000) d n
  have hl6 := lost_bound (by decide : 63000 ≤ 126643) (by decide : 126643 ≤ 130435)
    (by decide : 54774+8225+1=63000) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 144500 63000 63000 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 144500 63000 142598 39472 ∪
      skipped 142598 63000 140580 41463 ∪
      skipped 140580 63000 138418 43587 ∪
      skipped 138418 63000 136067 45881 ∪
      skipped 136067 63000 133453 48407 ∪
      skipped 133453 63000 130435 51279 ∪
      skipped 130435 63000 126643 54774 := by
    intro x h
    rw [kept,mem_sdiff,mem_filter] at h
    obtain ⟨h,h'⟩ := h
    have hn : ¬headroom x.degree (x 1+x 2+x 3) := fun g => h' ⟨h,g⟩
    rw [allBox,entry] at h
    simp only [mem_union,skipped_iff]
    unfold headroom notch at hn
    split_ifs at hn <;> omega
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun x => n-d*x.degree)
    hu (fun _ _ _ => Nat.zero_le _)
  have sum_union_le (A B : Finset Shape) (f : Shape → ℕ) :
      ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    rw [← Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
    exact Nat.le_add_right ..
  have hm1 := sum_union_le (skipped 144500 63000 142598 39472)
    (skipped 142598 63000 140580 41463) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463)
    (skipped 140580 63000 138418 43587) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587)
    (skipped 138418 63000 136067 45881) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881)
    (skipped 136067 63000 133453 48407) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407)
    (skipped 133453 63000 130435 51279) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407 ∪ skipped 133453 63000 130435 51279)
    (skipped 130435 63000 126643 54774) (fun x => n-d*x.degree)
  omega

end Pine71.Contact.MidCut
end
end MidBridge
end UnitBevelPoint

section UnitHingeShift
-- PrimeSupply
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
noncomputable section
namespace Pine71.Contact.ShortCut
open Pine71.Biv Module
theorem first_178382 :
    3*columns 7619 1199 1199 132140 (5684*178305) +
      3*columns 7556 1128 1128 132140 (5684*178305) +
      3*columns 7483 1047 1047 132140 (5684*178305) +
      3*columns 7399 952 952 132140 (5684*178305) +
      3*columns 7302 842 842 132140 (5684*178305) +
      3*columns 7190 713 713 132140 (5684*178305) +
      3*columns 7062 556 556 132140 (5684*178305) +
        262144*cost 7619 3284 3284 5684 + 12414393310085662296 ≤
    columns 7619 3284 3284 132140 (5684*178305) +
        3*columns 7556 1199 1199 132140 (5684*178305) +
      3*columns 7483 1128 1128 132140 (5684*178305) +
      3*columns 7399 1047 1047 132140 (5684*178305) +
      3*columns 7302 952 952 132140 (5684*178305) +
      3*columns 7190 842 842 132140 (5684*178305) +
      3*columns 7062 713 713 132140 (5684*178305) +
      3*columns 6915 556 556 132140 (5684*178305) +
        262144*8947782165515 := by
  rewrite [primary_cost,
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide)]
  decide +kernel

private theorem combine_first {x y u v p q : ℕ}
    (ha : u+v+p ≤ x+y) (hb : x+y ≤ u+v+q) : p ≤ q :=
  Nat.le_of_add_le_add_left (ha.trans hb)

theorem firstRank {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    12414393310085662296 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132140 (5684*178305)) := by
  have h := corner_bound pin msg 132140 (5684*178305)
  rw [hc] at h
  exact combine_first first_178382 h

end Pine71.Contact.ShortCut
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def compactRow (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 235 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def compactWitness (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 235 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem compactRow.lower (h : compactRow k T y a (j+1) F) : compactRow k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem compactRow.diff (h : compactRow k T y a (j+1) F) : compactRow k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem compactRow.extract (h : compactRow k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    compactWitness k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.compactAux (h : Supply T y a w a (compactRow k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    compactWitness k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

end Pine71.Layers
end
end
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam


def freshSum : ℚ := 33506935581778017515864236/46165

def firstHeight (m j : ℕ) := m*178305-46165*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132140 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132140 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46165) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem firstStage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : firstTier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact firstVault hF hdeg hz
  exact hs hR

structure OpeningSurplus : Prop where
  two : 3*columns 144500 23527 23527 132140 (107530*178305) +
      3*columns 142598 21536 21536 132140 (107530*178305) +
      3*columns 140580 19412 19412 132140 (107530*178305) +
      3*columns 138418 17118 17118 132140 (107530*178305) +
      3*columns 136067 14592 14592 132140 (107530*178305) +
      3*columns 133453 11720 11720 132140 (107530*178305) +
      3*columns 130435 8225 8225 132140 (107530*178305) +
        262144*cost 144500 63000 63000 107530 + 33506935581778017515864236 ≤
    columns 144500 63000 63000 132140 (107530*178305) +
        3*columns 142598 23527 23527 132140 (107530*178305) +
      3*columns 140580 21536 21536 132140 (107530*178305) +
      3*columns 138418 19412 19412 132140 (107530*178305) +
      3*columns 136067 17118 17118 132140 (107530*178305) +
      3*columns 133453 14592 14592 132140 (107530*178305) +
      3*columns 130435 11720 11720 132140 (107530*178305) +
      3*columns 126643 8225 8225 132140 (107530*178305) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46165*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46165*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46165)
  apply he.trans
  have hx : r ≤ 46165*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) :
    columns 144500 63000 63000 132140 (107530*178305) +
        3*columns 142598 23527 23527 132140 (107530*178305) +
      3*columns 140580 21536 21536 132140 (107530*178305) +
      3*columns 138418 19412 19412 132140 (107530*178305) +
      3*columns 136067 17118 17118 132140 (107530*178305) +
      3*columns 133453 14592 14592 132140 (107530*178305) +
      3*columns 130435 11720 11720 132140 (107530*178305) +
      3*columns 126643 8225 8225 132140 (107530*178305) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132140 (107530*178305) +
      3*columns 142598 21536 21536 132140 (107530*178305) +
      3*columns 140580 19412 19412 132140 (107530*178305) +
      3*columns 138418 17118 17118 132140 (107530*178305) +
      3*columns 136067 14592 14592 132140 (107530*178305) +
      3*columns 133453 11720 11720 132140 (107530*178305) +
      3*columns 130435 8225 8225 132140 (107530*178305) +
        262144*cost 144500 63000 63000 107530 +
        46165*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132140 (107530*178305)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132140 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178305) 46165 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107530 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := early_scalar (by unfold freshSum;norm_num) h.two (early_bill ρ fam hdeg)


theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132140 n)
    (hn : n ≤ 5684*178305) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178305+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) (j : ℕ) :
    firstTier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
theorem firstBill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132140 (m*178305)) ≤
      46165*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132140 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178305) 46165 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 12414393310085662296/46165

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5684 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46165)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46165:ℚ) ≠ 0)]
    exact_mod_cast hr


end Pine71.Contact
end
noncomputable section
namespace Pine71.Biv
open Finset Contact
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 30000 in
theorem launch_surplus : Contact.OpeningSurplus := by
  constructor
  rewrite [reserve_cost,
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide)]
  decide +kernel

end Pine71.Biv
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {y h k c z d U W a κ R : ℚ} {i j N m : ℕ}

/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem kink_sum (F : ℕ → ℚ) (hf : ∀ j, 0 ≤ F j) (y : ℚ) (hd : 0 < d)
    (ha : 0 ≤ a) (M N : ℕ)
    (hl : ∀ j, F j ≤ cube (y-(j+1:ℕ)*d))
    (hr : ∀ j, F (M+j) ≤ cube (y-M*d-(j+1:ℕ)*((1+a)*d))) :
    ∑ j ∈ range N,F j ≤ tail y d - a/(1+a)*tail (y-M*d) d := by
  have hq : 0 < (1+a)*d := by positivity
  have head (j : ℕ) :
      F j ≤ tail (y-j*d) d - tail (y-(j+1:ℕ)*d) d := by
    have hs := right_end (y-(j+1:ℕ)*d) hd
    rw [show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
    exact (hl j).trans hs
  have ht := sum_le_sum (s:=range M) (fun j _ => head j)
  rw [sum_range_sub' (fun j : ℕ => tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
  have last (j : ℕ) :
      F (M+j) ≤ tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
        tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d) := by
    have hs := right_end (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
    rw [show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
    exact (hr j).trans hs
  have hlast := telescope (F:=fun j => F (M+j))
    (P:=fun j => tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _ => tail_pos _ hq) last N
  rw [Nat.cast_zero,zero_mul,sub_zero] at hlast
  have hm : range N ⊆ range (M+N) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hm (fun j _ _ => hf j)).trans ?_
  rw [sum_range_add]
  refine (add_le_add ht hlast).trans_eq ?_
  unfold tail
  field_simp
  <;> ring

def meanExtra (S : Finset J) (w : J → ℕ) := (∑ x ∈ S,((w x:ℚ)-1))/(S.card:ℚ)

theorem mean_bounds (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ) :
    0 ≤ meanExtra S w ∧ 6*d*meanExtra S w ≤ 6*d+κ := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  unfold meanExtra
  constructor
  · apply div_nonneg _ hn.le
    exact sum_nonneg (fun x hx => sub_nonneg.mpr (by exact_mod_cast (hw x hx).1))
  have he (e : ℕ) : 6*((e:ℚ)-1) ≤ 6 + ((e:ℚ)-1)*e := by
    by_cases hl : e ≤ 3
    · interval_cases e <;> norm_num
    have hu : (4:ℚ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
    nlinarith
  have hi := sum_le_sum (s:=S) fun x _ => he (w x)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hi
  rw [←mul_div_assoc,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hi hd.le,hb]

theorem mean_first (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (i j : ℕ) :
    (j:ℚ)-i*meanExtra S w ≤ meanDebt S w i (i+j) := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp (x : J) (hx : x ∈ S) : (j:ℚ)-i*((w x:ℚ)-1) ≤ debt (i+j) i (w x) := by
    have hz : i+j ≤ (i+j-i*w x)*w x+i*w x := by
      have hi := Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
      rw [Nat.mul_one] at hi
      omega
    have hz' : (i:ℚ)+j ≤ debt (i+j) i (w x)+i*w x := by unfold debt;exact_mod_cast hz
    linarith only [hz']
  have he := sum_le_sum (s:=S) hp
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
  unfold meanDebt meanExtra
  field_simp
  linarith only [he]

theorem mean_second (hs : S.Nonempty) (hd : 0 < d)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ) (i j : ℕ) :
    (1+meanExtra S w)*d*j-i*κ ≤ d*meanDebt S w i (i+j) := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hp (x : J) : (j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x) ≤ debt (i+j) i (w x) := by
    have hz := Nat.mul_le_mul_right (w x) (show i+j ≤ (i+j-i*w x)+i*w x by omega)
    have hz' : ((i:ℚ)+j)*w x ≤ debt (i+j) i (w x)+i*w x*w x := by
      unfold debt
      rw [Nat.add_mul (i+j-i*w x)] at hz
      exact_mod_cast hz
    linarith only [hz']
  have he := sum_le_sum (s:=S) fun x _ => hp x
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
  unfold meanDebt meanExtra
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]

end Pine71.Layers
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {h k c z d U W a κ A σ : ℚ} {N m M : ℕ}

theorem mean_limit (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hu : U+d*meanExtra S w ≤ k) (ha' : a ≤ meanExtra S w)
    (ht : a = 0 ∨ U+κ ≤ k+M*a*d) (hv : U+M*d ≤ W) (z : ℚ) (i : ℕ) (R : ℕ) :
    ∑ j ∈ range R, cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
      tail (z-i*U) d - a/(1+a)*tail (z-i*W) d := by
  have h₀ (j : ℕ) :
      z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1) ≤ z-i*U-(j+1:ℕ)*d := by
    rw [Nat.add_assoc]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_left (mean_first hs hw i (j+1)) hd.le,
      show (0:ℚ) ≤ (i+(j+1):ℕ)*c by positivity]
  have h₁ (j : ℕ) :
      cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
        cube (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)) := by
    apply cube_mono
    rcases ht with hz|ht
    · subst a
      refine (h₀ (M*i+j)).trans ?_
      push_cast;linarith only
    have h' := mean_second hs hd hb i (M*i+j+1)
    rw [Nat.add_assoc i]
    have h₂ := mul_le_mul_of_nonneg_right ha' (show (0:ℚ) ≤ d*(M*i+j+1:ℕ) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i : (0:ℚ) ≤ i)
    have h₄ : (0:ℚ) ≤ (i+(M*i+j+1):ℕ)*c := by positivity
    push_cast at h' h₂ h₄ ⊢
    linarith only [h',h₂,h₃,h₄]
  refine (kink_sum _ (fun _ => cube_pos _) (z-i*U) hd ha (M*i) R
    (fun j => cube_mono (h₀ j)) h₁).trans ?_
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hd) (by positivity)) _
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i : (0:ℚ) ≤ i)]

theorem mean_cost (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hu : U+d*meanExtra S w ≤ k) (ha' : a ≤ meanExtra S w)
    (ht : a = 0 ∨ U+κ ≤ k+M*a*d) (hv : U+M*d ≤ W) (z : ℚ) (N : ℕ) (h : ℚ) :
    meanBill h k c z d N S w ≤ (gross h z U N - a/(1+a)*gross h z W N)/d := by
  have hh := sum_le_sum (s:=range N)
    (fun i _ => mean_limit hs hw hd hc ha hb hu ha' ht hv z i 144500)
  unfold meanBill meanCell scaled
  simp only [←sum_div]
  refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 6*720*h^2)).trans_eq ?_
  unfold tail fourth
  rw [sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
  ring

end Pine71.Layers
end
end

-- PrimeWindow

set_option autoImplicit false

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Finset

structure SlopeBand where
  hi : ℕ
  cut : ℕ
  before : ℕ
  far : ℕ

variable {h k c z d f κ n m A L p : ℕ} {B : SlopeBand} {σ : ℚ}

def SlopeBand.test (B : SlopeBand) (L A h k z d f κ n p : ℕ) :=
  0 < B.before ∧ 0 < B.far ∧
  B.before*f*1000 + d*B.hi ≤ k*f*1000 ∧
  (p=0 ∨ (B.before+κ)*f*1000 ≤ k*f*1000+B.cut*p*d) ∧
  B.before*f+B.cut*d ≤ B.far*f ∧
  A*normI h*d*(1000+p) + (1000+p)*powerI z B.before n 4*f <
    L*normI h*d*(1000+p) + p*powerI z B.far n 4*f

instance openingSlopeDecision : Decidable (B.test L A h k z d f κ n p) := by
  unfold SlopeBand.test
  infer_instance

theorem SlopeBand.sound (ht : B.test L A h k z d f κ n p)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (hr : meanExtra S w ≤ (B.hi:ℚ)/1000) (c : ℕ) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  obtain ⟨hu,hv,h₁,h₂,h₃,h₄⟩ := ht
  have hf' : (0:ℚ) < f := by positivity
  have hd' : (0:ℚ) < d := by positivity
  have hr' : 0 < (d:ℚ)/f := by positivity
  have h₁' : (B.before:ℚ)+d/(f:ℚ)*meanExtra S w ≤ k := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
    have hi : (B.before:ℚ)*f*1000 + d*B.hi ≤ (k:ℚ)*f*1000 := by exact_mod_cast h₁
    field_simp
    linarith only [hi]
  have h₂' : (p:ℚ)/1000 = 0 ∨ (B.before:ℚ)+κ ≤ k+B.cut*((p:ℚ)/1000)*((d:ℚ)/f) := by
    rcases h₂ with eq|ineq
    · left;simp [eq]
    right
    have hi : ((B.before:ℚ)+κ)*f*1000 ≤ (k:ℚ)*f*1000+B.cut*(p:ℚ)*d := by exact_mod_cast ineq
    field_simp
    linarith only [hi]
  have h₃' : (B.before:ℚ) + B.cut*((d:ℚ)/f) ≤ B.far := by
    have hi : (B.before:ℚ)*f+B.cut*(d:ℚ) ≤ B.far*(f:ℚ) := by exact_mod_cast h₃
    field_simp
    linarith only [hi]
  have he := mean_cost hs hw hr' (Nat.cast_nonneg c) (by positivity : 0 ≤ (p:ℚ)/1000)
    hb h₁' hl h₂' h₃' z n h
  refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
  rw [gross_score hu,gross_score hv]
  have h₄' : (A:ℚ)*normI h*d*(1000+p) + (1000+(p:ℚ))*powerI z B.before n 4*f <
      (L:ℚ)*normI h*d*(1000+p) + (p:ℚ)*powerI z B.far n 4*f := by exact_mod_cast h₄
  have hn : (0:ℚ) < normI h := by unfold normI;positivity
  field_simp
  linarith only [h₄']

def scanSlope (L A h k z d f κ n : ℕ) : ℕ → List SlopeBand → Bool
  | p, [] => decide (6000*d+1000*κ*f ≤ 6*d*p)
  | p, B::bs => decide (B.test L A h k z d f κ n p) && scanSlope L A h k z d f κ n B.hi bs

theorem scanSlope.sound {bs : List SlopeBand} (ht : scanSlope L A h k z d f κ n p bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (c : ℕ) (hp : p = 0 ∨ (p:ℚ)/1000 < meanExtra S w) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  induction bs generalizing p with
  | nil =>
    simp only [scanSlope,decide_eq_true_eq] at ht
    have hi : (6000:ℚ)*d+1000*κ*f ≤ 6*(d:ℚ)*p := by exact_mod_cast ht
    have hr := (mean_bounds hs hw (by positivity) hb).2
    have hf' : (0:ℚ) < f := by positivity
    field_simp at hr
    rcases hp with hp|hp
    · subst p
      rw [Nat.cast_zero,mul_zero] at hi
      exact False.elim ((not_le.mpr (by positivity)) hi)
    have hw' := mul_lt_mul_of_pos_left hp (show (0:ℚ) < d by positivity)
    linarith only [hr,hi,hw']
  | cons B bs ih =>
    simp only [scanSlope,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
    · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
    exact ih ht.2 he.le (Or.inr he)

theorem scanSlope.valid {bs : List SlopeBand}
    (ht : scanSlope L A h k z d f κ n 0 bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f) (hσ : (L:ℚ) < σ) (c m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ σ := by
  intro J S w hs hw hb
  have hl := (mean_bounds hs hw (by positivity) hb).1
  exact lt_trans (scanSlope.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end Pine71.Tests
end
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}

def startBudget := 725808200623373064353

theorem startBudget_lt : (startBudget:ℚ) < freshSum := by norm_num [startBudget,freshSum]

def startPay (A a κ d f : ℕ) := (startBudget-A-a-2)*d/(κ*f)

theorem startPay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ startBudget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*startPay A a κ d f/((d:ℚ)/f) < freshSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : startPay A a κ d f*(κ*f) ≤ (startBudget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (startPay A a κ d f:ℚ)*(κ*f) ≤ ((startBudget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*startPay A a κ d f/((d:ℚ)/f) ≤ ((startBudget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((startBudget-A-a-2:ℕ):ℚ) = (startBudget:ℚ) := by
    exact_mod_cast (show A+a+2+(startBudget-A-a-2)=startBudget by omega)
  linarith only [ha',hx.2,ht',startBudget_lt]
def startCenteredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ startBudget ∧ premiumOK b (premI h z g n) (startPay A b κ d f) q d

instance : Decidable (startCenteredI A h k c z d f κ n) := by
  unfold startCenteredI;dsimp only;infer_instance

theorem startCenteredI.sound (hg : startCenteredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ freshSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (startPay_ok hd hf ha hb κ)
def openingSlopes : ℕ → List SlopeBand
  | _ => []

def startValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (openingSlopes j) = true)
instance : Decidable (startValidI A h k c z d f κ n l j) := by unfold startValidI;infer_instance
theorem startValidI.sound (hv : startValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l

theorem improvedMargin {y : ℕ} (hf : 0 < f) (hq : 0 < q)
    (hh : 117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117820*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117820*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117820*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

def startGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (startGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold startGateI;dsimp only;infer_instance

theorem startGateI.sound (hg : startGateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def startWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 295 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46165 < 12414393310085662296) : l*46165 < 12414393310085662296 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46165 < 12414393310085662296

instance : Decidable (openingLight l u r t z) := by unfold openingLight;infer_instance

theorem openingLight.sound (h : openingLight l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < tinySum := by
  obtain ⟨hb,hu,hh⟩ := h
  replace hh := cheapMixedChain _ hh
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  split at hh
  · rename_i ha
    rw [←occI_eq hb hu ha.1 ha.2,tinySum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · rename_i ha
    rw [occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),tinySum,
        lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh


def peakFee (b u : ℕ) : ℕ :=
  if b ≤ 248 ∧ 15 ≤ u ∧ u ≤ 107 then Trace.fresh (vRate u) false else 7736200000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117820^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)

end Pine71.Tests
end

-- PrimeScan

set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {u b l i : ℕ} {D : Window}
def price7110 (u : ℕ) := 2085*u*1000000000000
def bottom7110 (u : ℕ) : ℕ := ([64, 63, 61, 59, 58, 57, 55, 54, 52, 49, 46, 43, 37, 32, 27, 22, 18, 15, 12, 10] : List ℕ)[u-3]?.getD ((u+2)/3)
def top7110 (u : ℕ) : ℕ := if u ≤ 21 then 295 else if u ≤ 37 then 150 else 0
def enlarged (b u : ℕ) := max u (3*b-757)
def charge15 (b v : ℕ) := max (2280*v+48*b-41061) (min (2280*v+48*b) (1399*v+291*b))
def screenPrice (b u : ℕ) := charge15 b (enlarged b u)*1000000000000
def initialBound (b u : ℕ) := ∃ n, 0 < n ∧ n ≤ screenPrice b u ∧ firstFee b u n

theorem screenPrice_pos (b : ℕ) (hu : 0 < u) : 0 < screenPrice b u := by
  apply Nat.mul_pos _ (by decide)
  unfold charge15 enlarged
  omega
theorem screenPrice_mono (hl : i ≤ b) (u : ℕ) : screenPrice i u ≤ screenPrice b u := by
  apply Nat.mul_le_mul_right
  unfold charge15 enlarged
  omega

def screenI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (D.hi ≤ 248 ∨ 248 < D.lo) ∧
      startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117820^2)

instance : Decidable (screenI u D) := by unfold screenI;infer_instance

theorem screenI.sound (h : screenI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    initialBound b u := by
  refine ⟨screenPrice D.lo u, screenPrice_pos _ (by omega), screenPrice_mono hl _, ?_⟩
  unfold screenI at h
  split at h
  · rename_i hh
    obtain ⟨hc,ht⟩ := h
    have eq : peakFee D.lo u = peakFee b u := by unfold peakFee;split_ifs <;> first | rfl | omega
    rw [eq] at ht
    exact Or.inr ⟨hh.sound hl,ht.sound hu hl hv⟩
  exact Or.inl (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)

def screenCover (u : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (top7110 u<l)
  | l,D::L => decide (D.lo≤l ∧ screenI u D) && screenCover u (D.hi+1) L

theorem screenCover.sound {L : List Window} (hc : screenCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤top7110 u) : initialBound b u := by
  induction L generalizing l with
  | nil =>
    rw [screenCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [screenCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def screenScan : ℕ → List (List Window) → Bool
  | i,[] => decide (37 < i)
  | i,L::M => screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤37) (hh : bottom7110 u ≤ b)
    (hb : b≤top7110 u) : initialBound b u := by
  induction M generalizing i with
  | nil =>
    rw [screenScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [screenScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact screenCover.sound hc.1 hu hh hb
    exact ih hc.2 he

def launch7110 : List (List Window) := [
  [⟨64,99,2520,3920,2922999020,1,1⟩,⟨100,248,3960,9880,5026690082,1,1⟩,⟨249,295,9920,11760,6967209582,1,1⟩],
  [⟨63,170,2480,6760,5143847336,1,1⟩,⟨171,248,6800,9880,7425369167,1,1⟩,⟨249,295,9920,11760,8931987168,1,1⟩],
  [⟨61,112,2400,4440,5206131969,1,1⟩,⟨113,248,4480,9880,8415720782,1,1⟩,⟨249,295,9920,11760,10809491437,1,1⟩],
  [⟨59,69,2320,2720,4887946622,1,1⟩,⟨70,248,2760,9880,9471151315,1,1⟩,⟨249,295,9920,11760,12650437369,1,1⟩],
  [⟨58,67,2280,2640,5619980421,1,1⟩,⟨68,218,2680,8680,10338695913,1,1⟩,⟨219,248,8720,9880,12917081705,1,1⟩,⟨249,295,9920,11760,14482001591,1,1⟩],
  [⟨57,68,2240,2680,6474614695,1,1⟩,⟨69,199,2720,7920,11318003664,1,1⟩,⟨200,248,7960,9880,14352611527,1,1⟩,⟨249,295,9920,11760,16321667256,1,1⟩],
  [⟨55,57,2160,2240,6664964230,1,1⟩,⟨58,97,2280,3840,8744329832,1,1⟩,⟨98,225,3880,8960,13991547398,1,1⟩,⟨226,248,9000,9880,16343443762,1,1⟩,⟨249,295,9920,11760,18182147117,1,1⟩],
  [⟨54,63,2120,2480,7799604122,1,1⟩,⟨64,165,2520,6560,12872545669,1,1⟩,⟨166,248,6600,9880,17296195471,1,1⟩,⟨249,295,9920,11760,20073481595,1,1⟩],
  [⟨52,60,2040,2360,8379643511,1,1⟩,⟨61,137,2400,5440,12878806278,1,1⟩,⟨138,248,5480,9880,18658013669,1,1⟩,⟨249,295,9920,11760,22004046202,1,1⟩],
  [⟨49,52,1920,2040,8511113617,1,1⟩,⟨53,82,2080,3240,10756375112,1,1⟩,⟨83,167,3280,6640,15921482103,1,1⟩,⟨168,248,6680,9880,20815293603,1,1⟩,⟨249,295,9920,11760,23981078854,1,1⟩],
  [⟨46,49,1800,1920,8920616941,1,1⟩,⟨50,75,1960,2960,11149490130,1,1⟩,⟨76,152,3000,6040,16409177880,1,1⟩,⟨153,248,6080,9880,22428789488,1,1⟩,⟨249,295,9920,11760,26010975376,1,1⟩],
  [⟨43,46,1680,1800,9103056508,1,1⟩,⟨47,69,1840,2720,11377701217,1,1⟩,⟨70,141,2760,5600,17004121353,1,1⟩,⟨142,226,5640,9000,22928030718,1,1⟩,⟨227,248,9040,9880,25239225752,1,1⟩,⟨249,295,9920,11760,28099465254,1,1⟩],
  [⟨37,37,1440,1440,9195480953,1,1⟩,⟨38,42,1480,1640,9838916617,1,1⟩,⟨43,67,1680,2640,12737761294,1,1⟩,⟨68,145,2680,5760,20145289283,1,1⟩,⟨146,234,5800,9320,27336315112,1,1⟩,⟨235,248,9360,9880,29493300583,1,1⟩,⟨249,295,9920,11760,30251722457,1,1⟩],
  [⟨32,33,1240,1280,9022556282,1,1⟩,⟨34,41,1320,1600,10140875202,1,1⟩,⟨42,74,1640,2920,14176315897,1,1⟩,⟨75,145,2960,5760,21705767662,1,1⟩,⟨146,227,5800,9040,28855545495,1,1⟩,⟨228,248,9080,9880,31497104462,1,1⟩,⟨249,295,9920,11760,32472439709,1,1⟩],
  [⟨27,29,1131,1131,9546321300,1,1⟩,⟨30,39,1160,1520,11026363605,1,1⟩,⟨40,76,1560,3000,15107862097,1,1⟩,⟨77,142,3040,5640,22969778395,1,1⟩,⟨143,218,5680,8680,30138289375,1,1⟩,⟨219,248,8720,9880,33530878161,1,1⟩,⟨249,293,9920,11680,34626174840,1,1⟩,⟨294,295,11720,11760,72682682366,1,1⟩],
  [⟨22,23,1023,1023,10045908507,1,1⟩,⟨24,31,1209,1209,10287355736,1,1⟩,⟨32,55,1240,2160,13999734175,1,1⟩,⟨56,128,2200,5080,22354359374,1,1⟩,⟨129,200,5120,7960,30421184515,1,1⟩,⟨201,248,8000,9880,35501274125,1,1⟩,⟨249,283,9920,11280,36219636001,1,1⟩,⟨284,295,11320,11760,68804961042,1,1⟩],
  [⟨18,18,1089,1089,10337654691,1,1⟩,⟨19,23,1089,1089,10689837849,1,1⟩,⟨24,40,1485,1560,11452274698,1,1⟩,⟨41,90,1600,3560,18513482096,1,1⟩,⟨91,161,3600,6400,28120663745,1,1⟩,⟨162,224,6440,8920,35056587099,1,1⟩,⟨225,248,8960,9880,38116749200,1,1⟩,⟨249,274,9920,10920,37838605075,1,1⟩,⟨275,295,10960,11760,63527497853,1,1⟩],
  [⟨15,16,1365,1365,10649036851,1,1⟩,⟨17,24,1155,1155,11458372554,1,1⟩,⟨25,48,1680,1880,13169709049,1,1⟩,⟨49,114,1920,4520,22808110004,1,1⟩,⟨115,182,4560,7240,32352365555,1,1⟩,⟨183,235,7280,9360,38612674190,1,1⟩,⟨236,248,9400,9880,40616857112,1,1⟩,⟨249,266,9920,10600,39497251996,1,1⟩,⟨267,295,10640,11760,55283527198,1,1⟩],
  [⟨12,13,1369,1369,11179870425,1,1⟩,⟨14,20,1369,1369,11701941302,1,1⟩,⟨21,43,1665,1680,13005518503,1,1⟩,⟨44,101,1720,4000,22079210263,1,1⟩,⟨102,171,4040,6800,32873693661,1,1⟩,⟨172,222,6840,8840,39396244045,1,1⟩,⟨223,248,8880,9880,42860134094,1,1⟩,⟨249,258,9920,10280,41112091514,1,1⟩,⟨259,264,10320,10520,41832280484,1,1⟩,⟨265,295,10560,11760,54419759040,1,1⟩],
  [⟨10,11,1521,1521,11715395448,1,1⟩,⟨12,17,1521,1521,12179718166,1,1⟩,⟨18,39,1521,1521,13791082452,1,1⟩,⟨40,89,1560,3520,22849862918,1,1⟩,⟨90,150,3560,5960,32019365629,1,1⟩],
  [⟨8,8,1599,1599,12248451538,1,1⟩,⟨9,11,1599,1599,12490717200,1,1⟩,⟨12,20,1599,1599,13213351445,1,1⟩,⟨21,48,1968,1968,15256486056,1,1⟩,⟨49,110,1920,4360,25907680027,1,1⟩,⟨111,150,4400,5960,34006970847,1,1⟩],
  [⟨8,10,1677,1677,13221224959,1,1⟩,⟨11,19,1677,1677,13973177966,1,1⟩,⟨20,47,1935,1935,15913439848,1,1⟩,⟨48,104,1880,4120,26833482278,1,1⟩,⟨105,150,4160,5960,35722406226,1,1⟩],
  [⟨9,13,1755,1755,14351741234,1,1⟩,⟨14,28,1755,1755,15650543518,1,1⟩,⟨29,64,2160,2520,19697686963,1,1⟩,⟨65,131,2700,5200,32722951089,1,1⟩,⟨132,150,5240,5960,37850624879,1,1⟩],
  [⟨9,13,1833,1833,15256620660,1,1⟩,⟨14,27,1833,1833,16537242633,1,1⟩,⟨28,62,2256,2440,20142833429,1,1⟩,⟨63,133,2820,5280,34393255612,1,1⟩,⟨134,150,5320,5960,39735270244,1,1⟩],
  [⟨9,12,1911,1911,16111508204,1,1⟩,⟨13,23,1911,1911,17164223340,1,1⟩,⟨24,54,2205,2205,19685085115,1,1⟩,⟨55,119,2940,4720,32990124596,1,1⟩,⟨120,150,4760,5960,41483438358,1,1⟩],
  [⟨10,13,1989,1989,17200759617,1,1⟩,⟨14,24,1989,1989,18296315522,1,1⟩,⟨25,54,2142,2142,21049182419,1,1⟩,⟨55,125,3060,4960,35523859975,1,1⟩,⟨126,150,5000,5960,43496339574,1,1⟩],
  [⟨10,12,2067,2067,18103699068,1,1⟩,⟨13,19,2067,2067,18855623908,1,1⟩,⟨20,38,2067,2067,20825137242,1,1⟩,⟨39,94,3180,3720,29975339079,1,1⟩,⟨95,150,3760,5960,44576037196,1,1⟩],
  [⟨10,17,2145,2145,21283364166,1,1⟩,⟨18,40,2970,2970,25287078168,1,1⟩,⟨41,109,3850,4320,37203518154,1,1⟩,⟨110,150,4360,5960,51111522135,1,1⟩],
  [⟨11,19,3078,3078,24440663197,1,1⟩,⟨20,51,3078,3078,27749449804,1,1⟩,⟨52,140,3420,5560,46557561563,1,1⟩,⟨141,150,5600,5960,53690970372,1,1⟩],
  [⟨11,22,3186,3186,26059382160,1,1⟩,⟨23,67,3186,3186,30870067443,1,1⟩,⟨68,150,2680,5960,52337882275,1,1⟩],
  [⟨11,24,3294,3294,27657254678,1,1⟩,⟨25,79,3294,3294,33753349546,1,1⟩,⟨80,150,3160,5960,55094132018,1,1⟩],
  [⟨12,29,3402,3402,29686683288,1,1⟩,⟨30,98,3780,3880,39774597908,1,1⟩,⟨99,150,3920,5960,58642393781,1,1⟩],
  [⟨12,31,3510,3510,31438830940,1,1⟩,⟨32,105,3900,4160,43400927449,1,1⟩,⟨106,150,4200,5960,61337978031,1,1⟩],
  [⟨12,31,3618,3618,33047330691,1,1⟩,⟨32,106,4020,4200,45335542750,1,1⟩,⟨107,150,4240,5960,63648777975,1,1⟩],
  [⟨13,34,3726,3726,35125092680,1,1⟩,⟨35,114,4140,4520,49701250367,1,1⟩,⟨115,150,4560,5960,66503029846,1,1⟩]
]

theorem screened : screenScan 3 launch7110 = true := by decide +kernel
end Pine71.Tests
end
end UnitHingeShift

section UnitMapleFocus
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W : Trial}
def bill15 (u : ℕ) := 1370*u*1000000000000
def tier1370 : Trial := ⟨1370,0,0,0,[]⟩
theorem project1370 : checkProjection tier1370 = true := by decide +kernel
theorem bill15_mono (h : i ≤ u) : bill15 i ≤ bill15 u := by unfold bill15;omega
theorem bill15_pos (hu : 0 < u) : 0 < bill15 u := by unfold bill15;omega
theorem bill15_le (he : u ≤ 3*b) (hu : u ≤ 128) : bill15 u ≤ screenPrice b u := by
  unfold screenPrice enlarged charge15 bill15
  omega

theorem bill15_project (hu : 0 < u) (hw : u ≤ 128) :
    2*u-1 < 2*(295-1:ℕ) ∧
    projectedCost 295 u (↑(2*(295-1):ℕ)) (↑(2*u-1:ℕ)) < bill15 u :=
  projection_sound project1370 hu hw
end Pine71.Tests
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

namespace Aperture
open Pine71.Tests
theorem focus (reg : pderiv 3 H ≠ 0 → Accessible (Ideal.span {H})) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b ≤ 295) (hw : u ≤ 128)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : bill15 u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) := by
  have hf : Full f y H b u T := by
    refine ⟨hh,?_,by omega⟩
    by_contra hn
    obtain ⟨h₁,h₂⟩ := bill15_project hu hw
    exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn hb le_rfl h₁))
  exact ⟨hf,reg hf.derivative⟩

end Aperture
end Pine71.Layers
end
end UnitMapleFocus

section UnitMapleHit
set_option autoImplicit false

section Arc181
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
section
/-! Prioritize the largest ordinary cases and then any factor above the intermediate bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests




structure Opening (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Atom R H where
  large : openingPrice H.totalDegree (index H) < (hits f y H).card

theorem Opening.excess (h : Opening f y R H) : Excess f y R 1 H ⟨0,0,0,0,[]⟩ := by
  refine ⟨h.toAtom,by simpa using h.divides,?_⟩
  rw [sites_one]
  exact lt_of_le_of_lt (by simp [Trial.price]) h.large

theorem Opening.rich (h : Opening f y R H) (g : Concrete k f y) (hr : Seed f y R) (hu : index H ≤ 18) :
    Rich f y R H (openingPrice H.totalDegree (index H)) := by
  have he := h.excess
  have hx : bill15 (index H) ≤ (sites f y 1 H).card := by
    rw [sites_one]
    refine le_trans ?_ h.large.le
    have := index_le_degree H
    unfold openingPrice bill15
    omega
  have hd := Reserve.one (W:=focusOnly) f y R rfl rfl
  have hi := h.toAtom.degree hr
  obtain ⟨hf,_⟩ := Aperture.focus (hr.regular H h.toAtom) g he.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive hi (by omega)
    (h.toAtom.box hr) (by decide) hx
  rw [sites_one] at hf
  exact ⟨h.toAtom,hf,h.large⟩

structure First15 (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (openingPrice H.totalDegree (index H)) where
  cap : possible broad H.totalDegree (index H)
  choice : Favored f y R H

end Pine71.Raw
end
end
end Arc181
end UnitMapleHit

section UnitSurfaceShort
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem compactRank {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hc : Fintype.card ι = 262144) :
    8655277815092 ≤ finrank k (vault pin msg 401 540 235 235 132140 (401*178305)) := by
  have h := vault_bound pin msg 401 540 235 235 132140 (401*178305)
  rw [hc] at h
  apply Nat.le_of_add_le_add_left (Nat.le_trans _ h)
  rewrite [Biv.linear_fast (by decide) (by decide),Biv.cost_fast (by decide)]
  decide +kernel

theorem smallRow (hf : F ∈ physical k 540 235 235 132140 n)
    (hn : n ≤ 401*178305) : ShortEq k (toE F) := by
  refine ⟨F,775,401*178305+50*540,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem smallShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) (j : ℕ) :
    firstTier E ρ fam 401 540 235 j ≤
      Submodule.span E {F | compactRow k fam.labels (fieldJet E ρ fam) 540 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    smallRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
def compactSum : ℚ := 8655277815092/46165

def compact_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132140) :
    Supply fam.labels (fieldJet E ρ fam) 540 235 540
      (compactRow k fam.labels (fieldJet E ρ fam) 540) compactSum where
  spaces := firstTier E ρ fam 401 540 235
  proper := fun j _ => firstStage ρ fam hdeg 401 540 235 j
  rows := fun j _ => smallShort ρ fam hdeg j
  lower := by
    have hr := (compactRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 401 540 235)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46165)
    unfold compactSum
    rw [mul_div_cancel₀ _ (by decide : (46165:ℚ) ≠ 0)]
    exact_mod_cast hr

end Pine71.Contact
end
end UnitSurfaceShort

section UnitFourthPrice
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}
def fastSlopes : ℕ → List SlopeBand := fun _ => []

def Finehv (b u s : ℕ) :=
  let v := FinevRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Finemv (b u s a w : ℕ) :=
  let v := FinevRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Finehv_eq (hs : 33*FinevRate u ≤ s) (b : ℕ) : (Finehv b u s:ℚ) = FinecostH b u s := by
  have he : 220*u*FinevRate u ≤ 120*b*FinevRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*FinevRate u),Nat.zero_le (b*FinevRate u)]
  unfold Finehv FinecostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Finemv_eq (hs : 33*FinevRate u ≤ s) (b a w : ℕ) :
    (Finemv b u s a w:ℚ) = FinecostM b u s a w := by
  have he : 220*u*w*FinevRate u ≤ 20*FinevRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*FinevRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*FinevRate u)]
  unfold Finemv FinecostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def fastValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j) = true)
instance : Decidable (fastValidI A h k c z d f κ n l j) := by unfold fastValidI;infer_instance
theorem fastValidI.sound (Finehv : fastValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Finehv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Finemv b u s b u
  let c := Finemv b u s r t
  let y := Finemv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*FinevRate u ≤ s ∧ 9080 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FinevRate u ∧
    117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    fastValidI (occI 144500 63000 b u r t z) (Finehv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound (hg : fastGateI b u r t z n m L₀ s f κ ε p q j) :
    FineGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Finehv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Finemv_eq hs]
    exact_mod_cast hk
  · rw [←Finemv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Finehv_eq hs,←Finemv_eq hs,←Finemv_eq hs,←Finemv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Finehv b u s) (Finemv b u s b u) (Finemv b u s r t)
      (↑(Finemv b u s 144503 63003+ε+z*Finemv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := fastValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def fastWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Finemv D.lo u D.left D.lo u) (Finemv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := FinevRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 295 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Finehv : b ≤ D.hi) :
    FineLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FineLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Finehv



def graphFee (c : ℕ) := 1486200000+8708000*c
def quotientCost (s v : ℕ) := min 270 (max 108 (max ((48500+s-1)/s) ((23000+v-1)/v)))
def goodCost (s v c : ℕ) :=
  188 ≤ s ∧ 108 ≤ c ∧ (270 ≤ c ∨ 48500 ≤ c*s ∧ 23000 ≤ c*v)
instance : Decidable (goodCost s v c) := by unfold goodCost;infer_instance
theorem goodCost.mono (h : goodCost s v c) (hs : s ≤ b) : goodCost b v c :=
  ⟨h.1.trans hs,h.2.1,h.2.2.imp_right fun h => ⟨h.1.trans (Nat.mul_le_mul_left c hs),h.2⟩⟩
def compactI (l u : ℕ) := 0 < l ∧ 0 < u ∧ occI 540 235 l u 0 0 0*46165 < 8655277815092
instance : Decidable (compactI l u) := by unfold compactI;infer_instance
theorem compactI.sound (h : compactI l u) (hl : l ≤ b) :
    (occupancy 540 235 b u 0 0 0 540:ℚ) < compactSum := by
  obtain ⟨hb,hu,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  rw [←occI_eq hb hu (by simp) (by simp),compactSum,lt_div_iff₀ (by norm_num)]
  exact_mod_cast hh

def fastFee (b u : ℕ) :=
  ∃ n c : ℕ, 0 < n ∧ n ≤ screenPrice b u ∧
    (occupancy 540 235 b u 0 0 0 540:ℚ) < compactSum ∧
    goodCost (FinesRate b u) (FinevRate u) c ∧
    FineLicensed 144500 63000 b u 0 0 0 n (graphFee c) freshSum

def fastI (u : ℕ) (D : Window) :=
  let c := quotientCost (FinesRate D.lo u) (FinevRate u)
  compactI D.lo u ∧ goodCost (FinesRate D.lo u) (FinevRate u) c ∧
    fastWindowI D u 0 0 0 (screenPrice D.lo u) (graphFee c)

instance : Decidable (fastI u D) := by unfold fastI;dsimp only;infer_instance

theorem fastI.sound (h : fastI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    fastFee b u := by
  refine ⟨_,_,screenPrice_pos _ (by omega),screenPrice_mono hl _,h.1.sound hl,h.2.1.mono (by unfold FinesRate;omega),h.2.2.sound hu hl hh⟩

def fastCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ fastI u D) && fastCover u v (D.hi+1) L

theorem fastCover.sound {L : List Window} (hc : fastCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : fastFee b u := by
  induction L generalizing l with
  | nil =>
    rw [fastCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he


def fastStart (u : ℕ) := if u ≤ 100 then 275-3*(u-82) else (u+2)/3

def fastScan : ℕ → List (List Window) → Bool
  | i,[] => decide (128 < i)
  | i,L::M => fastCover i 295 (fastStart i) L && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu' : u≤128) (hh : fastStart u ≤ b) (hb : b≤295) (hl : 3≤u) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact fastCover.sound hc.1 hl (by omega) hb
    exact ih hc.2 hi'
def fastRows : List (List Window) := [
  [⟨275,275,9080,9080,688904184540,1,1⟩,⟨276,276,9080,9080,690021505168,1,1⟩,⟨277,277,9080,9080,691138800967,1,1⟩,⟨278,278,9080,9080,692256072057,1,1⟩,⟨279,279,9080,9080,693373318557,1,1⟩,⟨280,285,9080,9080,700007296913,1,1⟩,⟨286,295,9080,9080,740125448881,1,1⟩],
  [⟨272,273,9080,9080,692232068693,1,1⟩,⟨274,275,9080,9080,694473067898,1,1⟩,⟨276,278,9080,9080,697475573447,1,1⟩,⟨279,281,9080,9080,700836856492,1,1⟩,⟨282,295,9080,9080,722876030410,1,1⟩],
  [⟨269,271,9080,9080,695556245614,1,1⟩,⟨272,275,9080,9080,699692139637,1,1⟩,⟨276,279,9080,9080,704186648588,1,1⟩,⟨280,283,9080,9080,708680738924,1,1⟩,⟨284,295,9080,9080,738031775990,1,1⟩],
  [⟨266,270,9080,9080,699644745479,1,1⟩,⟨271,275,9080,9080,705279156900,1,1⟩,⟨276,281,9080,9080,711681273586,1,1⟩,⟨282,295,9080,9080,731455586192,1,1⟩],
  [⟨263,268,9080,9080,702964809813,1,1⟩,⟨269,274,9080,9080,709745144961,1,1⟩,⟨275,281,9080,9080,717296230526,1,1⟩,⟨282,295,9080,9080,735757639294,1,1⟩],
  [⟨260,266,9080,9080,706281175180,1,1⟩,⟨267,274,9080,9080,714988613734,1,1⟩,⟨275,283,9080,9080,724828152656,1,1⟩,⟨284,295,9080,9080,750976604948,1,1⟩],
  [⟨257,264,9080,9080,709593845297,1,1⟩,⟨265,273,9080,9080,719463203471,1,1⟩,⟨274,283,9080,9080,730467368478,1,1⟩,⟨284,295,9080,9080,755307543841,1,1⟩],
  [⟨254,262,9080,9080,712902823757,1,1⟩,⟨263,272,9080,9080,723940424786,1,1⟩,⟨273,284,9080,9080,736897249273,1,1⟩,⟨285,295,9080,9080,765054518725,1,1⟩],
  [⟨251,260,9080,9080,716208114027,1,1⟩,⟨261,272,9080,9080,729205039253,1,1⟩,⟨273,285,9080,9080,743699881457,1,1⟩,⟨286,295,9080,9080,774784025113,1,1⟩],
  [⟨248,258,9080,9080,719509719456,1,1⟩,⟨259,271,9080,9080,733690841609,1,1⟩,⟨272,285,9080,9080,749372108989,1,1⟩,⟨286,295,9080,9080,779151461198,1,1⟩],
  [⟨245,256,9080,9080,722807643272,1,1⟩,⟨257,270,9080,9080,738179269465,1,1⟩,⟨271,286,9080,9080,755845036310,1,1⟩,⟨287,295,9080,9080,788878421805,1,1⟩],
  [⟨242,254,9080,9080,726101888592,1,1⟩,⟨255,269,9080,9080,742670321951,1,1⟩,⟨270,286,9080,9080,761538245764,1,1⟩,⟨287,295,9080,9080,793267848258,1,1⟩],
  [⟨239,252,9080,9080,729392458419,1,1⟩,⟨253,269,9080,9080,747961972150,1,1⟩,⟨270,288,9080,9080,769193559146,1,1⟩,⟨289,295,9080,9080,808285311727,1,1⟩],
  [⟨236,250,9080,9080,732679355647,1,1⟩,⟨251,268,9080,9080,752461579996,1,1⟩,⟨269,288,9080,9080,774910775178,1,1⟩,⟨289,295,9080,9080,812702544923,1,1⟩],
  [⟨233,248,9080,9080,735962583063,1,1⟩,⟨249,267,9080,9080,756963806464,1,1⟩,⟨268,289,9080,9080,781441982367,1,1⟩,⟨290,295,9080,9080,822397725280,1,1⟩],
  [⟨230,245,9080,9080,738434841135,1,1⟩,⟨246,265,9080,9080,760303977417,1,1⟩,⟨266,288,9080,9080,786016002835,1,1⟩,⟨289,295,9080,9080,821560469881,1,1⟩],
  [⟨227,243,9080,9080,741707481660,1,1⟩,⟨244,264,9080,9080,764808312017,1,1⟩,⟨265,288,9080,9080,791759737972,1,1⟩,⟨289,295,9080,9080,826001253494,1,1⟩],
  [⟨224,241,9080,9080,744976462477,1,1⟩,⟨242,263,9080,9080,769315265088,1,1⟩,⟨264,289,9080,9080,798327365995,1,1⟩,⟨290,295,9080,9080,835737393730,1,1⟩],
  [⟨221,232,9080,9080,749991059668,1,1⟩,⟨233,247,9080,9080,766794974460,1,1⟩,⟨248,265,9080,9080,787169892939,1,1⟩,⟨266,286,9080,9080,811111825099,1,1⟩,⟨287,295,9080,9080,832877057935,1,1⟩],
  [⟨34,95,9080,9080,617912518308,1,1⟩,⟨96,182,9080,9080,692967183199,1,1⟩,⟨183,204,9080,9080,716152822016,1,1⟩,⟨205,218,9080,9080,731267225427,1,1⟩,⟨219,237,9080,9080,751860955259,1,1⟩,⟨238,261,9080,9080,778337023038,1,1⟩,⟨262,289,9080,9080,809865094141,1,1⟩,⟨290,295,9080,9080,844669794356,1,1⟩],
  [⟨34,106,9080,9080,633579850783,1,1⟩,⟨107,191,9080,9080,707916256543,1,1⟩,⟨192,212,9080,9080,730229431718,1,1⟩,⟨213,230,9080,9080,749928533924,1,1⟩,⟨231,254,9080,9080,776125650530,1,1⟩,⟨255,283,9080,9080,808569768304,1,1⟩,⟨284,295,9080,9080,828716030873,1,1⟩],
  [⟨35,121,9080,9080,652697879508,1,1⟩,⟨122,200,9080,9080,723167945115,1,1⟩,⟨201,219,9080,9080,743538602585,1,1⟩,⟨220,241,9080,9080,767488588188,1,1⟩,⟨242,269,9080,9080,798490883100,1,1⟩,⟨270,295,9080,9080,829944690048,1,1⟩],
  [⟨35,132,9080,9080,668535494210,1,1⟩,⟨133,209,9080,9080,738248507174,1,1⟩,⟨210,229,9080,9080,759963545239,1,1⟩,⟨230,255,9080,9080,788685329699,1,1⟩,⟨256,287,9080,9080,824511751359,1,1⟩,⟨288,295,9080,9080,847466817336,1,1⟩],
  [⟨35,143,9080,9080,684452354843,1,1⟩,⟨144,217,9080,9080,752561412905,1,1⟩,⟨218,241,9080,9080,778797914895,1,1⟩,⟨242,271,9080,9080,812353418486,1,1⟩,⟨272,295,9080,9080,842994684941,1,1⟩],
  [⟨36,159,9080,9080,704695065985,1,1⟩,⟨160,226,9080,9080,768063800183,1,1⟩,⟨227,254,9080,9080,798907021258,1,1⟩,⟨255,288,9080,9080,837316347574,1,1⟩,⟨289,295,9080,9080,861816829635,1,1⟩],
  [⟨36,170,9080,9080,720786567396,1,1⟩,⟨171,234,9080,9080,782496434245,1,1⟩,⟨235,266,9080,9080,817907749655,1,1⟩,⟨267,295,9080,9080,853614001336,1,1⟩],
  [⟨36,182,9080,9080,737801447500,1,1⟩,⟨183,242,9080,9080,797045793922,1,1⟩,⟨243,277,9080,9080,836145313631,1,1⟩,⟨278,295,9080,9080,863672012233,1,1⟩],
  [⟨37,199,9080,9080,759195819100,1,1⟩,⟨200,251,9080,9080,812792685943,1,1⟩,⟨252,289,9080,9080,855657705301,1,1⟩,⟨290,295,9080,9080,880720851246,1,1⟩],
  [⟨37,210,9080,9080,775548385892,1,1⟩,⟨211,259,9080,9080,827401780325,1,1⟩,⟨260,295,9080,9080,869786788473,1,1⟩],
  [⟨37,222,9080,9080,792833820998,1,1⟩,⟨223,267,9080,9080,842126711127,1,1⟩,⟨268,295,9080,9080,878819699366,1,1⟩],
  [⟨38,231,9080,9080,807693625379,1,1⟩,⟨232,274,9080,9080,855876576423,1,1⟩,⟨275,295,9080,9080,887496659050,1,1⟩],
  [⟨38,237,9080,9080,819980637785,1,1⟩,⟨238,280,9080,9080,868641836298,1,1⟩,⟨281,295,9080,9080,895822042387,1,1⟩],
  [⟨38,242,9080,9080,831449955982,1,1⟩,⟨243,286,9080,9080,881393449404,1,1⟩,⟨287,295,9080,9080,904145959567,1,1⟩],
  [⟨39,248,9080,9080,843883404407,1,1⟩,⟨249,293,9080,9080,895420346526,1,1⟩,⟨294,295,9080,9080,929249833128,1,1⟩],
  [⟨39,253,9080,9080,855433749586,1,1⟩,⟨254,295,9080,9080,905179693087,1,1⟩],
  [⟨39,258,9080,9080,867022789570,1,1⟩,⟨259,295,9080,9080,913203668749,1,1⟩],
  [⟨40,264,9080,9080,879585499764,1,1⟩,⟨265,295,9080,9080,921575900248,1,1⟩],
  [⟨40,269,9080,9080,891254886292,1,1⟩,⟨270,295,9080,9080,929600088930,1,1⟩],
  [⟨40,274,9080,9080,902962640776,1,1⟩,⟨275,295,9080,9080,937625121014,1,1⟩],
  [⟨41,280,9080,9080,915653545151,1,1⟩,⟨281,295,9080,9080,945995651766,1,1⟩],
  [⟨41,285,9080,9080,927440975367,1,1⟩,⟨286,295,9080,9080,954021770684,1,1⟩],
  [⟨41,290,9080,9080,939266451831,1,1⟩,⟨291,295,9080,9080,962049121668,1,1⟩],
  [⟨42,295,9080,9080,951187333209,1,1⟩],
  [⟨42,295,9080,9080,958585831138,1,1⟩],
  [⟨42,295,9080,9080,965988546776,1,1⟩],
  [⟨43,295,9080,9080,973452607474,1,1⟩],
  [⟨43,295,9080,9080,980863781807,1,1⟩]
]

theorem fastReady : fastScan 82 fastRows = true := by decide +kernel

end Pine71.Tests
end
end UnitFourthPrice

section UnitHingePulse
-- PrimeFactor
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_plain (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Setup f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Licensed 144500 63000 b u 0 0 0 n (117820^2) freshSum) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem price_start (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : firstFee b u n) (hu : 3≤u) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.price_plain new g.toSetup hp hd ha h₀ he
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (peak_pos b u).le ?_
  unfold peakFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    obtain ⟨hcap,hu⟩ := hu
    exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,by simp,hsf,hv⟩
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


structure Launch (ρ : K →+* k) (fam : Family) (F : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop where
  ne : F ≠ 0
  low : F.totalDegree ≤ 295
  thin : Raw.index F ≤ 128
  head : altitude 132140 F < 219*178305
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 35 ≤ 128) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46165) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132140 F < 219*178305 := by
  suffices altitude 132140 F ≤ 219*178305-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132140 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤22 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤37) :
    (if u ≤ 21 then 295 else 150) ≤ top7110 u ∧ (u≤22 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((if i+3 ≤ 21 then 295 else 150) ≤ top7110 (i+3) ∧
      (i+3≤22 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 35 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 35 by omega))

end Pine71.Contact
end
end UnitHingePulse
