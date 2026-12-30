import ProximityPrize.SubmissionLower.P16Arc037
set_option Elab.async false
set_option linter.all false

section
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
    3*columns 7619 1199 1199 132102 (5684*178315) +
      3*columns 7556 1128 1128 132102 (5684*178315) +
      3*columns 7483 1047 1047 132102 (5684*178315) +
      3*columns 7399 952 952 132102 (5684*178315) +
      3*columns 7302 842 842 132102 (5684*178315) +
      3*columns 7190 713 713 132102 (5684*178315) +
      3*columns 7062 556 556 132102 (5684*178315) +
        262144*cost 7619 3284 3284 5684 + 13783213987194715708 ≤
    columns 7619 3284 3284 132102 (5684*178315) +
        3*columns 7556 1199 1199 132102 (5684*178315) +
      3*columns 7483 1128 1128 132102 (5684*178315) +
      3*columns 7399 1047 1047 132102 (5684*178315) +
      3*columns 7302 952 952 132102 (5684*178315) +
      3*columns 7190 842 842 132102 (5684*178315) +
      3*columns 7062 713 713 132102 (5684*178315) +
      3*columns 6915 556 556 132102 (5684*178315) +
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
    13783213987194715708 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132102 (5684*178315)) := by
  have h := corner_bound pin msg 132102 (5684*178315)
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
  F.totalDegree ≤ a ∧ WeightCap Fin.val 151 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def compactWitness (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 151 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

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


def freshSum : ℚ := 36956359684761839214604644/46213

def firstHeight (m j : ℕ) := m*178315-46213*j

def firstTier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132102 (firstHeight m j)

theorem firstVault (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132102 (firstHeight m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < firstHeight m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46213) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem firstStage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : firstTier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact firstVault hF hdeg hz
  exact hs hR

structure OpeningSurplus : Prop where
  two : 3*columns 144500 23527 23527 132102 (107530*178315) +
      3*columns 142598 21536 21536 132102 (107530*178315) +
      3*columns 140580 19412 19412 132102 (107530*178315) +
      3*columns 138418 17118 17118 132102 (107530*178315) +
      3*columns 136067 14592 14592 132102 (107530*178315) +
      3*columns 133453 11720 11720 132102 (107530*178315) +
      3*columns 130435 8225 8225 132102 (107530*178315) +
        262144*cost 144500 63000 63000 107530 + 36956359684761839214604644 ≤
    columns 144500 63000 63000 132102 (107530*178315) +
        3*columns 142598 23527 23527 132102 (107530*178315) +
      3*columns 140580 21536 21536 132102 (107530*178315) +
      3*columns 138418 19412 19412 132102 (107530*178315) +
      3*columns 136067 17118 17118 132102 (107530*178315) +
      3*columns 133453 14592 14592 132102 (107530*178315) +
      3*columns 130435 11720 11720 132102 (107530*178315) +
      3*columns 126643 8225 8225 132102 (107530*178315) +
        262144*29405339901726933349
theorem early_scalar {r a b n : ℕ} {s : ℚ} (he : 46213*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46213*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46213)
  apply he.trans
  have hx : r ≤ 46213*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem early_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    columns 144500 63000 63000 132102 (107530*178315) +
        3*columns 142598 23527 23527 132102 (107530*178315) +
      3*columns 140580 21536 21536 132102 (107530*178315) +
      3*columns 138418 19412 19412 132102 (107530*178315) +
      3*columns 136067 17118 17118 132102 (107530*178315) +
      3*columns 133453 14592 14592 132102 (107530*178315) +
      3*columns 130435 11720 11720 132102 (107530*178315) +
      3*columns 126643 8225 8225 132102 (107530*178315) +
        262144*29405339901726933349 ≤
      3*columns 144500 23527 23527 132102 (107530*178315) +
      3*columns 142598 21536 21536 132102 (107530*178315) +
      3*columns 140580 19412 19412 132102 (107530*178315) +
      3*columns 138418 17118 17118 132102 (107530*178315) +
      3*columns 136067 14592 14592 132102 (107530*178315) +
      3*columns 133453 11720 11720 132102 (107530*178315) +
      3*columns 130435 8225 8225 132102 (107530*178315) +
        262144*cost 144500 63000 63000 107530 +
        46213*∑ j ∈ range 144500,finrank E (firstTier E ρ fam 107530 144500 63000 j) := by
  have h := MidCut.corner_bound (grid ρ) (word ρ fam) 132102 (107530*178315)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132102 n))
    (fun j => finrank E (firstTier E ρ fam 107530 144500 63000 j)) (107530*178315) 46213 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def early_supply (h : OpeningSurplus) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) freshSum where
  spaces := firstTier E ρ fam 107530 144500 63000
  proper := fun j _ => firstStage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := early_scalar (by unfold freshSum;norm_num) h.two (early_bill ρ fam hdeg)


theorem firstRow (hf : F ∈ physical k 7619 3284 3284 132102 n)
    (hn : n ≤ 5684*178315) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178315+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem firstShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (j : ℕ) :
    firstTier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
theorem firstBill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132102 (m*178315)) ≤
      46213*∑ j ∈ range a,finrank E (firstTier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132102 n))
    (fun j => finrank E (firstTier E ρ fam m a w j)) (m*178315) 46213 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum : ℚ := 13783213987194715708/46213

def tiny_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
  spaces := firstTier E ρ fam 5684 7619 3284
  proper := fun j _ => firstStage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => firstShort ρ fam hdeg j
  lower := by
    have hr := (ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46213)
    unfold tinySum
    rw [mul_div_cancel₀ _ (by decide : (46213:ℚ) ≠ 0)]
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

def startBudget := 789934151442270780131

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
    (hh : 117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117790*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117790*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117790*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46213 < 13783213987194715708) : l*46213 < 13783213987194715708 := hi

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46213 < 13783213987194715708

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
  if b ≤ 248 ∧ 15 ≤ u ∧ u ≤ 107 then Trace.fresh (vRate u) false else 7718000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117790^2) freshSum ∨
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
def bottom7110 (u : ℕ) : ℕ := ([58, 57, 55, 53, 52, 50, 48, 46, 43, 40, 36, 31, 24, 19, 13, 9, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40] : List ℕ)[u-3]?.getD 1
def top7110 (u : ℕ) : ℕ := ([275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 236, 230, 224, 219, 214, 210, 224, 220, 217, 213, 211, 208, 205, 203, 201, 199, 197, 195, 193, 192, 190, 188, 187, 185, 184, 182, 181, 186, 185, 184, 182, 180, 177, 174, 171, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[u-3]?.getD 0
def enlarged (b u : ℕ) := max u (3*b-705)
def charge15 (b v : ℕ) := max (2285*v-24000) (min (2285*v) (1625*v+200*b))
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
  else startWindowI D u 0 0 0 (screenPrice D.lo u) (117790^2)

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
  | i,[] => decide (120 < i)
  | i,L::M => screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound {M : List (List Window)} (hc : screenScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤120) (hh : bottom7110 u ≤ b)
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

def launch7110 : List (List Window) :=
[  [⟨58,73,2280,2880,2088921904,1,1⟩,⟨74,248,2920,9880,3866904109,1,1⟩,⟨249,275,9920,10960,15231548654,1,1⟩],
  [⟨57,126,2240,5000,3848141680,1,1⟩,⟨127,248,5040,9880,5410670899,1,1⟩,⟨249,275,9920,10960,18426699136,1,1⟩],
  [⟨55,85,2160,3360,4056610276,1,1⟩,⟨86,248,3400,9880,6962028223,1,1⟩,⟨249,275,9920,10960,21154401800,1,1⟩],
  [⟨53,56,2080,2200,4020145825,1,1⟩,⟨57,161,2240,6400,6849139756,1,1⟩,⟨162,248,6440,9880,8529305391,1,1⟩,⟨249,275,9920,10960,23582787370,1,1⟩],
  [⟨52,63,2040,2480,5047002661,1,1⟩,⟨64,204,2520,8120,9154376928,1,1⟩,⟨205,248,8160,9880,10118582191,1,1⟩,⟨249,275,9920,10960,25802830675,1,1⟩],
  [⟨50,52,1960,2040,5296226260,1,1⟩,⟨53,102,2080,4040,7441399765,1,1⟩,⟨103,237,4080,9440,11461949042,1,1⟩,⟨238,248,9480,9880,12419755570,1,1⟩,⟨249,275,9920,10960,27871532931,1,1⟩],
  [⟨48,49,1880,1920,5837676388,1,1⟩,⟨50,76,1960,3000,7282683720,1,1⟩,⟨77,190,3040,7560,11643827121,1,1⟩,⟨191,248,7600,9880,13383572311,1,1⟩,⟨249,275,9920,10960,29828323195,1,1⟩],
  [⟨46,50,1800,1960,6606303420,1,1⟩,⟨51,105,2000,4160,9623469107,1,1⟩,⟨106,208,4200,8280,13726396400,1,1⟩,⟨209,248,8320,9880,15068501547,1,1⟩,⟨249,275,9920,10960,31702531983,1,1⟩],
  [⟨43,44,1680,1720,6866202251,1,1⟩,⟨45,63,1760,2480,8225457383,1,1⟩,⟨64,158,2520,6280,13207125626,1,1⟩,⟨159,248,6320,9880,16794055294,1,1⟩,⟨249,275,9920,10960,33517228009,1,1⟩],
  [⟨40,44,1560,1720,7541165255,1,1⟩,⟨45,83,1760,3280,10401666437,1,1⟩,⟨84,167,3320,6640,14988738350,1,1⟩,⟨168,248,6680,9880,18564177613,1,1⟩,⟨249,275,9920,10960,35291359652,1,1⟩],
  [⟨36,38,1400,1480,7464877845,1,1⟩,⟨39,59,1520,2320,9409313075,1,1⟩,⟨60,145,2360,5760,15209040277,1,1⟩,⟨146,232,5800,9240,19639469947,1,1⟩,⟨233,248,9280,9880,20382581440,1,1⟩,⟨249,275,9920,10960,37041024855,1,1⟩],
  [⟨31,33,1200,1280,7350108028,1,1⟩,⟨34,50,1320,1960,9139649880,1,1⟩,⟨51,139,2000,5520,16163908117,1,1⟩,⟨140,219,5560,8720,20744292992,1,1⟩,⟨220,248,8760,9880,22252754245,1,1⟩,⟨249,275,9920,10960,38780258341,1,1⟩],
  [⟨24,24,920,920,7978322395,1,1⟩,⟨25,29,960,1120,8593023638,1,1⟩,⟨30,54,1160,2120,10901420038,1,1⟩,⟨55,146,2160,5800,19445983408,1,1⟩,⟨147,230,5840,9160,25021222201,1,1⟩,⟨231,248,9200,9880,26119703991,1,1⟩,⟨249,275,9920,10960,40521535580,1,1⟩],
  [⟨19,23,891,891,8703867168,1,1⟩,⟨24,41,920,1600,11520987844,1,1⟩,⟨42,123,1640,4880,18548636545,1,1⟩,⟨124,204,4920,8120,25237151792,1,1⟩,⟨205,248,8160,9880,28239048067,1,1⟩,⟨249,275,9920,10960,42276102928,1,1⟩],
  [⟨13,13,957,957,8729239751,1,1⟩,⟨14,18,957,957,9050185785,1,1⟩,⟨19,35,957,1360,11331844946,1,1⟩,⟨36,105,1400,4160,17843578816,1,1⟩,⟨106,184,4200,7320,25577219269,1,1⟩,⟨185,246,7360,9800,30274632667,1,1⟩,⟨247,248,9840,9880,42048488439,1,1⟩,⟨249,275,9920,10960,44054197445,1,1⟩],
  [⟨9,11,1023,1023,9259387222,1,1⟩,⟨12,25,1023,1023,10189657076,1,1⟩,⟨26,65,1023,2560,16833168978,1,1⟩,⟨66,154,2600,6120,24739037390,1,1⟩,⟨155,221,6160,8800,30491590085,1,1⟩,⟨222,248,8840,9880,32665598128,1,1⟩,⟨249,275,9920,10960,45865195075,1,1⟩],
  [⟨7,14,1089,1089,10175953957,1,1⟩,⟨15,38,1089,1480,13109875968,1,1⟩,⟨39,123,1520,4880,22090429232,1,1⟩,⟨124,196,4920,7800,30357297781,1,1⟩,⟨197,241,7840,9600,34371171786,1,1⟩,⟨242,248,9640,9880,36376787429,1,1⟩,⟨249,275,9920,10960,47717711752,1,1⟩],
  [⟨7,20,1155,1155,11384046648,1,1⟩,⟨21,58,1155,2280,17494469268,1,1⟩,⟨59,160,2320,6360,28320701853,1,1⟩,⟨161,217,6400,8640,34407465485,1,1⟩,⟨218,247,8680,9840,37266086593,1,1⟩,⟨248,248,9880,9880,48956196273,1,1⟩,⟨249,275,9920,10960,49619673554,1,1⟩],
  [⟨7,25,1221,1221,12576013237,1,1⟩,⟨26,74,1221,2920,21271096224,1,1⟩,⟨75,168,2960,6680,31344153460,1,1⟩,⟨169,217,6720,8640,36618037636,1,1⟩,⟨218,242,8680,9640,39201812404,1,1⟩,⟨243,248,9680,9880,41850937878,1,1⟩,⟨249,275,9920,10960,51578366805,1,1⟩],
  [⟨8,31,1287,1287,13921395214,1,1⟩,⟨32,92,1287,3640,25601950927,1,1⟩,⟨93,175,3680,6960,34044386901,1,1⟩,⟨176,217,7000,8640,38890137260,1,1⟩,⟨218,237,8680,9440,41126334298,1,1⟩,⟨238,246,9480,9800,42120467513,1,1⟩,⟨247,248,9840,9880,51070739296,1,1⟩,⟨249,275,9920,10960,53600475560,1,1⟩],
  [⟨8,33,1353,1353,15006652541,1,1⟩,⟨34,96,1353,3800,27687183177,1,1⟩,⟨97,178,3840,7080,36397633566,1,1⟩,⟨179,216,7120,8600,41103911196,1,1⟩,⟨217,232,8640,9240,43035438230,1,1⟩,⟨233,239,9280,9520,43872729863,1,1⟩,⟨240,242,9560,9640,44230226588,1,1⟩,⟨243,248,9680,9880,45616938481,1,1⟩,⟨249,275,9920,10960,55692111645,1,1⟩],
  [⟨8,33,1419,1419,15982214599,1,1⟩,⟨34,94,1419,3720,28712640769,1,1⟩,⟨95,178,3760,7080,38446191493,1,1⟩,⟨179,212,7120,8440,42971740461,1,1⟩,⟨213,227,8480,9040,44924672886,1,1⟩,⟨228,233,9080,9280,45699545414,1,1⟩,⟨234,235,9320,9360,45957088041,1,1⟩,⟨236,236,9400,9400,46085722596,1,1⟩],
  [⟨9,37,1485,1485,17333521360,1,1⟩,⟨38,101,1485,4000,31616203793,1,1⟩,⟨102,180,4040,7160,40834791639,1,1⟩,⟨181,210,7200,8360,45109629612,1,1⟩,⟨211,222,8400,8840,46789374124,1,1⟩,⟨223,227,8880,9040,47484885217,1,1⟩,⟨228,229,9080,9120,47762407854,1,1⟩,⟨230,230,9160,9160,47901026461,1,1⟩],
  [⟨9,35,1551,1551,18215931398,1,1⟩,⟨36,93,1551,3680,31412186677,1,1⟩,⟨94,179,3720,7120,42850820627,1,1⟩,⟨180,207,7160,8240,47122369715,1,1⟩,⟨208,218,8280,8680,48774327394,1,1⟩,⟨219,222,8720,8840,49371862525,1,1⟩,⟨223,223,8880,8880,49520994378,1,1⟩,⟨224,224,8920,8920,49670027276,1,1⟩],
  [⟨9,34,1617,1617,19196472880,1,1⟩,⟨35,88,1617,3480,31722028858,1,1⟩,⟨89,179,3520,7120,45059448197,1,1⟩,⟨180,205,7160,8160,49299657351,1,1⟩,⟨206,214,8200,8520,50746289815,1,1⟩,⟨215,217,8560,8640,51226551940,1,1⟩,⟨218,218,8680,8680,51386431575,1,1⟩,⟨219,219,8720,8720,51546208950,1,1⟩],
  [⟨10,35,1683,1683,20416095329,1,1⟩,⟨36,88,1683,3480,33165860143,1,1⟩,⟨89,179,3520,7120,47160760191,1,1⟩,⟨180,203,7160,8080,51499368788,1,1⟩,⟨204,211,8120,8400,52872622276,1,1⟩,⟨212,213,8440,8480,53214837235,1,1⟩,⟨214,214,8520,8520,53385785768,1,1⟩],
  [⟨10,33,1749,1749,21353300121,1,1⟩,⟨34,81,1749,3200,32798807963,1,1⟩,⟨82,176,3240,7000,48411819380,1,1⟩,⟨177,200,7040,7960,53536501926,1,1⟩,⟨201,207,8000,8240,54818247178,1,1⟩,⟨208,209,8280,8320,55183451721,1,1⟩,⟨210,210,8360,8360,55365891476,1,1⟩],
  [⟨10,38,1815,1815,25016068934,1,1⟩,⟨39,96,1815,3800,41307687265,1,1⟩,⟨97,191,3840,7600,58421929145,1,1⟩,⟨192,214,7640,8520,63272316945,1,1⟩,⟨215,221,8560,8800,64701537283,1,1⟩,⟨222,223,8840,8880,65108883283,1,1⟩,⟨224,224,8920,8920,65312394387,1,1⟩],
  [⟨11,38,1881,1881,26356840873,1,1⟩,⟨39,93,1881,3680,42150508606,1,1⟩,⟨94,189,3720,7520,60365042201,1,1⟩,⟨190,211,7560,8400,65635945282,1,1⟩,⟨212,218,8440,8680,67154618193,1,1⟩,⟨219,220,8720,8760,67587512364,1,1⟩],
  [⟨11,35,1947,1947,27343346659,1,1⟩,⟨36,84,1947,3320,40978830992,1,1⟩,⟨85,185,3360,7360,61533957372,1,1⟩,⟨186,208,7400,8280,67994999415,1,1⟩,⟨209,214,8320,8520,69376379191,1,1⟩,⟨215,216,8560,8600,69835925550,1,1⟩,⟨217,217,8640,8640,70065532495,1,1⟩],
  [⟨11,32,2013,2013,28332389965,1,1⟩,⟨33,77,2013,3040,40165909534,1,1⟩,⟨78,181,3080,7200,62783438702,1,1⟩,⟨182,205,7240,8160,70346238359,1,1⟩,⟨206,211,8200,8400,71809585013,1,1⟩,⟨212,213,8440,8480,72296446726,1,1⟩],
  [⟨12,32,2079,2079,29746374165,1,1⟩,⟨33,79,2079,3120,42317266190,1,1⟩,⟨80,181,3160,7200,65518039719,1,1⟩,⟨182,203,7240,8080,72944626806,1,1⟩,⟨204,209,8120,8320,74491888263,1,1⟩,⟨210,210,8360,8360,74749362636,1,1⟩,⟨211,211,8400,8400,75006725158,1,1⟩],
  [⟨12,28,2145,2145,30623650729,1,1⟩,⟨29,71,2145,2800,40835699827,1,1⟩,⟨72,177,2840,7040,68333498676,1,1⟩,⟨178,201,7080,8000,75557443494,1,1⟩,⟨202,206,8040,8200,76919256471,1,1⟩,⟨207,207,8240,8240,77191273412,1,1⟩,⟨208,208,8280,8280,77463177967,1,1⟩],
  [⟨12,25,2211,2211,31626942129,1,1⟩,⟨26,66,2211,2600,40253982609,1,1⟩,⟨67,174,2640,6920,73657297818,1,1⟩,⟨175,199,6960,7920,78182540618,1,1⟩,⟨200,204,7960,8120,79618707295,1,1⟩,⟨205,205,8160,8160,79905597214,1,1⟩],
  [⟨13,24,2277,2277,32963452284,1,1⟩,⟨25,65,2277,2560,41180462644,1,1⟩,⟨66,172,2600,6840,77601812350,1,1⟩,⟨173,197,6880,7840,80817707491,1,1⟩,⟨198,202,7880,8040,82330445813,1,1⟩,⟨203,203,8080,8080,82632652751,1,1⟩],
  [⟨13,23,2343,2343,34278273687,1,1⟩,⟨24,64,2343,2520,42089409335,1,1⟩,⟨65,171,2560,6800,82022720110,1,1⟩,⟨172,196,6840,7800,83779211007,1,1⟩,⟨197,200,7840,7960,85052206069,1,1⟩,⟨201,201,8000,8000,85370174571,1,1⟩],
  [⟨13,23,2409,2409,35774105427,1,1⟩,⟨24,65,2409,2560,43882449484,1,1⟩,⟨66,170,2600,6760,85387360932,1,1⟩,⟨171,194,6800,7720,86443859078,1,1⟩,⟨195,198,7760,7880,87781668349,1,1⟩,⟨199,199,7920,7920,88115843374,1,1⟩],
  [⟨14,27,2475,2475,38009958102,1,1⟩,⟨28,76,2475,3000,50327340540,1,1⟩,⟨77,172,3040,6840,84404754031,1,1⟩,⟨173,193,6880,7680,89463327917,1,1⟩,⟨194,196,7720,7800,90516463407,1,1⟩,⟨197,197,7840,7840,90867290250,1,1⟩],
  [⟨14,27,2541,2541,39671453397,1,1⟩,⟨28,77,2541,3040,52404335976,1,1⟩,⟨78,171,3080,6800,87769943475,1,1⟩,⟨172,192,6840,7640,92518006039,1,1⟩,⟨193,195,7680,7760,93622100528,1,1⟩],
  [⟨14,27,2607,2607,41468105902,1,1⟩,⟨28,77,2607,3040,54066798054,1,1⟩,⟨78,170,3080,6760,91718793704,1,1⟩,⟨171,190,6800,7560,95221098025,1,1⟩,⟨191,193,7600,7680,96377817256,1,1⟩],
  [⟨15,31,2673,2673,44053173286,1,1⟩,⟨32,88,2673,3480,61364704479,1,1⟩,⟨89,172,3520,6840,91358169892,1,1⟩,⟨173,189,6880,7520,98324927702,1,1⟩,⟨190,191,7560,7600,99131944344,1,1⟩,⟨192,192,7640,7640,99535298650,1,1⟩],
  [⟨15,30,2739,2739,45774109525,1,1⟩,⟨31,86,2739,3400,62223967710,1,1⟩,⟨87,169,3440,6720,95399228021,1,1⟩,⟨170,188,6760,7480,101460057547,1,1⟩,⟨189,190,7520,7560,102303740853,1,1⟩],
  [⟨15,30,2805,2805,47726786618,1,1⟩,⟨31,86,2805,3400,64140796833,1,1⟩,⟨87,168,3440,6680,99401596361,1,1⟩,⟨169,187,6720,7440,104625266290,1,1⟩,⟨188,188,7480,7480,105065941285,1,1⟩],
  [⟨16,33,2871,2871,50360531953,1,1⟩,⟨34,94,2871,3720,70655288161,1,1⟩,⟨95,168,3760,6680,99838995795,1,1⟩,⟨169,185,6720,7360,107359297416,1,1⟩,⟨186,187,7400,7440,108279212445,1,1⟩],
  [⟨16,32,2937,2937,52213299375,1,1⟩,⟨33,91,2937,3600,71135883322,1,1⟩,⟨92,166,3640,6600,104886213807,1,1⟩,⟨167,184,6640,7320,110561197567,1,1⟩,⟨185,185,7360,7360,111040886465,1,1⟩],
  [⟨16,31,3003,3003,54096753980,1,1⟩,⟨32,89,3003,3520,72213247739,1,1⟩,⟨90,163,3560,6480,109040783128,1,1⟩,⟨164,183,6520,7280,113788886855,1,1⟩,⟨184,184,7320,7320,114288712223,1,1⟩],
  [⟨17,33,3069,3069,56729150629,1,1⟩,⟨34,94,3069,3720,77573009883,1,1⟩,⟨95,163,3760,6480,110959805360,1,1⟩,⟨164,181,6520,7200,116520533418,1,1⟩,⟨182,182,7240,7240,117041034090,1,1⟩],
  [⟨17,32,3135,3135,58704084426,1,1⟩,⟨33,91,3135,3600,78035699968,1,1⟩,⟨92,160,3640,6360,115674163256,1,1⟩,⟨161,179,6400,7120,119056852818,1,1⟩,⟨180,181,7160,7200,120316284865,1,1⟩],
  [⟨17,35,3201,3201,64247702533,1,1⟩,⟨36,103,3201,4080,91595638719,1,1⟩,⟨104,168,4120,6680,122436507212,1,1⟩,⟨169,186,6720,7400,131191260697,1,1⟩],
  [⟨18,37,3267,3267,67231850955,1,1⟩,⟨38,107,3267,4240,97201823761,1,1⟩,⟨108,168,4280,6680,125272523639,1,1⟩,⟨169,184,6720,7320,134012263568,1,1⟩,⟨185,185,7360,7360,134730961881,1,1⟩],
  [⟨18,35,3333,3333,69167140955,1,1⟩,⟨36,101,3333,4000,95678846733,1,1⟩,⟨102,164,4040,6520,131173962235,1,1⟩,⟨165,181,6560,7200,135852848564,1,1⟩,⟨182,183,7240,7280,137650593061,1,1⟩,⟨184,184,7320,7320,138098928979,1,1⟩],
  [⟨18,32,3399,3399,70817020810,1,1⟩,⟨33,93,3399,3680,92323144750,1,1⟩,⟨94,160,3720,6360,138150744009,1,1⟩,⟨161,177,6400,7040,136508653378,1,1⟩,⟨178,182,7080,7240,140356936054,1,1⟩],
  [⟨19,33,3465,3465,73696258208,1,1⟩,⟨34,94,3465,3720,95701969717,1,1⟩,⟨95,158,3760,6280,140758006983,1,1⟩,⟨159,175,6320,6960,138219816064,1,1⟩,⟨176,179,7000,7120,141653316358,1,1⟩,⟨180,180,7160,7160,142489041667,1,1⟩],
  [⟨19,30,3531,3531,75370318963,1,1⟩,⟨31,81,3531,3531,91787823848,1,1⟩,⟨82,152,3531,6040,144902163451,1,1⟩,⟨153,171,6080,6800,138569516829,1,1⟩,⟨172,176,6840,7000,142719692470,1,1⟩,⟨177,177,7040,7040,143657038144,1,1⟩],
  [⟨19,26,3597,3597,76697159046,1,1⟩,⟨27,58,3597,3597,87388993136,1,1⟩,⟨59,146,3597,5800,142925209452,1,1⟩,⟨147,167,5840,6640,138840689470,1,1⟩,⟨168,173,6680,6880,143734976587,1,1⟩,⟨174,174,6920,6920,144773272685,1,1⟩],
  [⟨20,25,3663,3663,79024120083,1,1⟩,⟨26,49,3663,3663,87343983074,1,1⟩,⟨50,128,3663,5080,133556743326,1,1⟩,⟨129,161,5120,6400,136929388506,1,1⟩,⟨162,169,6440,6720,144001675573,1,1⟩,⟨170,171,6760,6800,145747259192,1,1⟩],
  [⟨20,21,3729,3729,80306593670,1,1⟩,⟨22,28,3729,3729,82823996971,1,1⟩,⟨29,56,3729,3729,92889312456,1,1⟩,⟨57,142,3729,5640,147091665347,1,1⟩,⟨143,162,5680,6440,141440669314,1,1⟩,⟨163,167,6480,6640,145868915938,1,1⟩,⟨168,168,6680,6680,146842527167,1,1⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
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
theorem allowed_chunk {M : List (List Window)} (hc : scanChunk W true j i M=true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : u < j)
    (hl : lowerI W true u ≤ b) (hv : b ≤ upperI W true) :
    allowed W true u b := by
  induction M generalizing i with
  | nil =>
    rw [scanChunk,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [scanChunk,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered hc.1 hu hl hv
    exact ih hc.2 he

def rate15 (u : ℕ) := if u ≤ 91 then 1690 else if u ≤ 119 then 2024 else 2085
def bill15 (u : ℕ) := rate15 u * u * 1000000000000
def tier1690 : Trial := ⟨1690,0,0,0,[]⟩
theorem project1690 : checkProjection tier1690 = true := by decide +kernel
def far1690 : List (List Window) := [
  [⟨1,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨10,137,0,0,1,0,0⟩],
  [⟨10,137,0,0,1,0,0⟩],
  [⟨10,129,0,0,1,0,0⟩,⟨130,137,5160,5440,28342213510,1,1⟩],
  [⟨11,121,0,0,1,0,0⟩,⟨122,137,4840,5440,29663464116,1,1⟩],
  [⟨11,115,0,0,1,0,0⟩,⟨116,137,4600,5440,31014840367,1,1⟩],
  [⟨11,109,0,0,1,0,0⟩,⟨110,137,4360,5440,32396595443,1,1⟩],
  [⟨12,104,0,0,1,0,0⟩,⟨105,137,4160,5440,33808952278,1,1⟩],
  [⟨12,99,0,0,1,0,0⟩,⟨100,137,3960,5440,35252105399,1,1⟩],
  [⟨12,94,0,0,1,0,0⟩,⟨95,137,3760,5440,36726222658,1,1⟩],
  [⟨13,90,0,0,1,0,0⟩,⟨91,137,3600,5440,38231446881,1,1⟩],
  [⟨13,87,0,0,1,0,0⟩,⟨88,137,3480,5440,39767897428,1,1⟩],
  [⟨13,84,0,0,1,0,0⟩,⟨85,137,3360,5440,41335671655,1,1⟩],
  [⟨14,81,0,0,1,0,0⟩,⟨82,137,3240,5440,44242621660,1,1⟩],
  [⟨14,78,0,0,1,0,0⟩,⟨79,137,3120,5440,47417587748,1,1⟩],
  [⟨14,75,0,0,1,0,0⟩,⟨76,137,3000,5440,50807421805,1,1⟩],
  [⟨15,73,0,0,1,0,0⟩,⟨74,137,2920,5440,54057020070,1,1⟩],
  [⟨15,71,0,0,1,0,0⟩,⟨72,137,2840,5440,57483172772,1,1⟩],
  [⟨15,68,0,0,1,0,0⟩,⟨69,137,2805,5440,60604567236,1,1⟩]]
theorem paired1690 : scanChunk tier1690 true 46 3 far1690=true := by decide +kernel
def tier2024 : Trial := ⟨2024,0,0,0,[]⟩
theorem project2024 : checkProjection tier2024 = true := by decide +kernel
def far2024 : List (List Window) := [
  [⟨1,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨2,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨3,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨4,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨5,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨6,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨7,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨8,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨9,137,0,0,1,0,0⟩],
  [⟨10,137,0,0,1,0,0⟩],
  [⟨10,137,0,0,1,0,0⟩],
  [⟨10,137,0,0,1,0,0⟩],
  [⟨11,137,0,0,1,0,0⟩],
  [⟨11,135,0,0,1,0,0⟩,⟨136,137,5400,5440,32865866133,1,1⟩],
  [⟨11,128,0,0,1,0,0⟩,⟨129,137,5120,5440,34285996441,1,1⟩],
  [⟨12,121,0,0,1,0,0⟩,⟨122,137,4840,5440,35735626079,1,1⟩],
  [⟨12,115,0,0,1,0,0⟩,⟨116,137,4600,5440,37214986596,1,1⟩],
  [⟨12,110,0,0,1,0,0⟩,⟨111,137,4400,5440,38724282899,1,1⟩],
  [⟨13,105,0,0,1,0,0⟩,⟨106,137,4200,5440,40263694704,1,1⟩],
  [⟨13,101,0,0,1,0,0⟩,⟨102,137,4040,5440,41833377919,1,1⟩],
  [⟨13,97,0,0,1,0,0⟩,⟨98,137,3880,5440,43433465964,1,1⟩],
  [⟨14,93,0,0,1,0,0⟩,⟨94,137,3720,5440,45064071028,1,1⟩],
  [⟨14,90,0,0,1,0,0⟩,⟨91,137,3600,5440,46725285261,1,1⟩],
  [⟨14,87,0,0,1,0,0⟩,⟨88,137,3480,5440,49407883051,1,1⟩],
  [⟨15,84,0,0,1,0,0⟩,⟨85,137,3360,5440,52726436937,1,1⟩],
  [⟨15,81,0,0,1,0,0⟩,⟨82,137,3240,5440,56253563001,1,1⟩],
  [⟨15,79,0,0,1,0,0⟩,⟨80,137,3160,5440,59625290280,1,1⟩],
  [⟨16,77,0,0,1,0,0⟩,⟨78,137,3080,5440,63167110101,1,1⟩],
  [⟨16,75,0,0,1,0,0⟩,⟨76,137,3000,5440,66888549073,1,1⟩],
  [⟨16,70,0,0,1,0,0⟩,⟨71,137,3003,5440,69814655782,1,1⟩],
  [⟨17,65,0,0,1,0,0⟩,⟨66,137,3069,5440,72063425527,1,1⟩],
  [⟨17,60,0,0,1,0,0⟩,⟨61,137,3135,5440,74348394494,1,1⟩],
  [⟨17,55,0,0,1,0,0⟩,⟨56,137,3201,5440,76669496862,1,1⟩],
  [⟨18,51,0,0,1,0,0⟩,⟨52,137,3267,5440,79026654173,1,1⟩],
  [⟨18,46,0,0,1,0,0⟩,⟨47,131,3333,5200,78481552870,1,1⟩,⟨132,137,5240,5440,69058009839,1,1⟩],
  [⟨18,42,0,0,1,0,0⟩,⟨43,117,3399,4640,73678104329,1,1⟩,⟨118,137,4680,5440,71457744340,1,1⟩],
  [⟨19,39,0,0,1,0,0⟩,⟨40,107,3465,4240,70486257275,1,1⟩,⟨108,137,4280,5440,77661976404,1,1⟩],
  [⟨19,35,0,0,1,0,0⟩,⟨36,94,3531,3720,65287414563,1,1⟩,⟨95,137,3760,5440,86066802530,1,1⟩],
  [⟨19,31,0,0,1,0,0⟩,⟨32,74,3597,3597,61464370436,1,1⟩,⟨75,137,3597,5440,91349714151,1,1⟩],
  [⟨20,28,0,0,1,0,0⟩,⟨29,54,3663,3663,58939831758,1,1⟩,⟨55,135,3663,5360,92751058060,1,1⟩,⟨136,137,5400,5440,79661138973,1,1⟩],
  [⟨20,25,0,0,1,0,0⟩,⟨26,35,3729,3729,56360512313,1,1⟩,⟨36,76,3729,3729,66217972725,1,1⟩,⟨77,137,3729,5440,96527336057,1,1⟩]]
theorem paired2024 : scanChunk tier2024 true 60 3 far2024=true := by decide +kernel
theorem bill15_mono (h : i ≤ u) : bill15 i ≤ bill15 u := by
  unfold bill15 rate15
  split_ifs <;> omega
theorem bill15_pos (hu : 0 < u) : 0 < bill15 u := by
  unfold bill15 rate15
  split_ifs <;> omega
theorem bill15_le (he : u ≤ 3*b) (hu : u ≤ 120) : bill15 u ≤ screenPrice b u := by
  unfold screenPrice enlarged charge15 bill15 rate15
  split_ifs <;> omega

theorem bill15_project (hu : 0 < u) (hw : u ≤ 120) :
    2*u-1 < 2*(275-1:ℕ) ∧
    projectedCost 275 u (↑(2*(275-1):ℕ)) (↑(2*u-1:ℕ)) < bill15 u := by
  unfold bill15 rate15
  split
  · exact projection_sound project1690 hu hw
  split
  · exact projection_sound project2024 hu hw
  exact projection_sound PassfocusOnly.projection_ok hu hw

theorem bill15_pair (hu : 3 ≤ u) (he : u ≤ 3*b) (hb : 2*b ≤ 275) (hw : 2*u ≤ 120) :
    discard b u < bill15 (2*u) ∨ Plain b u 0 0 0 (bill15 (2*u)) := by
  unfold bill15 rate15
  split
  · exact allowed_chunk (W:=tier1690) (M:=far1690) (i:=3) (j:=46) (u:=u) paired1690 hu hu (by omega) (b:=b) (by simp [lowerI];omega)
      (by change b ≤ (275-0)/2;omega)
  split
  · exact allowed_chunk (W:=tier2024) (M:=far2024) (i:=3) (j:=60) (u:=u) paired2024 hu hu (by omega) (b:=b) (by simp [lowerI];omega)
      (by change b ≤ (275-0)/2;omega)
  exact PassfocusOnly.valid.foreign b u hu he hb hw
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

open Factors
namespace Aperture
open Pine71.Tests
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b ≤ 275) (hw : u ≤ 120) (hx : bill15 u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (bill15_mono hu').trans hx
  rcases bill15_pair hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (bill15_pos (by have := hg.low;omega)) he)

theorem focus (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b ≤ 275) (hw : u ≤ 120)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : bill15 u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) := by
  have hf : Full f y H b u T := by
    refine ⟨hh,?_,by omega⟩
    by_contra hn
    obtain ⟨h₁,h₂⟩ := bill15_project hu hw
    exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn hb le_rfl h₁))
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  exact ⟨hf,ha⟩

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
    unfold openingPrice bill15 rate15
    split_ifs <;> omega
  have hd := Reserve.one (W:=focusOnly) f y R rfl rfl
  have hi := h.toAtom.degree hr
  obtain ⟨hf,_⟩ := Aperture.focus g he.incidence hd.prior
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
    393219273554 ≤ finrank k (vault pin msg 260 348 151 151 132102 (260*178315)) := by
  have h := vault_bound pin msg 260 348 151 151 132102 (260*178315)
  rw [hc] at h
  apply Nat.le_of_add_le_add_left (Nat.le_trans _ h)
  rewrite [Biv.linear_fast (by decide) (by decide),Biv.cost_fast (by decide)]
  decide +kernel

theorem smallRow (hf : F ∈ physical k 348 151 151 132102 n)
    (hn : n ≤ 260*178315) : ShortEq k (toE F) := by
  refine ⟨F,499,260*178315+50*348,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw
theorem smallShort (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (j : ℕ) :
    firstTier E ρ fam 260 348 151 j ≤
      Submodule.span E {F | compactRow k fam.labels (fieldJet E ρ fam) 348 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    smallRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => firstVault hF hdeg hz⟩
def compactSum : ℚ := 393219273554/46213

def compact_supply (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Supply fam.labels (fieldJet E ρ fam) 348 151 348
      (compactRow k fam.labels (fieldJet E ρ fam) 348) compactSum where
  spaces := firstTier E ρ fam 260 348 151
  proper := fun j _ => firstStage ρ fam hdeg 260 348 151 j
  rows := fun j _ => smallShort ρ fam hdeg j
  lower := by
    have hr := (compactRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (firstBill (E:=E) ρ fam hdeg 260 348 151)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46213)
    unfold compactSum
    rw [mul_div_cancel₀ _ (by decide : (46213:ℚ) ≠ 0)]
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

def Fasthv (b u s : ℕ) :=
  let v := FastvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Fastmv (b u s a w : ℕ) :=
  let v := FastvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Fasthv_eq (hs : 33*FastvRate u ≤ s) (b : ℕ) : (Fasthv b u s:ℚ) = FastcostH b u s := by
  have he : 220*u*FastvRate u ≤ 120*b*FastvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
  unfold Fasthv FastcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Fastmv_eq (hs : 33*FastvRate u ≤ s) (b a w : ℕ) :
    (Fastmv b u s a w:ℚ) = FastcostM b u s a w := by
  have he : 220*u*w*FastvRate u ≤ 20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*FastvRate u)]
  unfold Fastmv FastcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def fastValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j) = true)
instance : Decidable (fastValidI A h k c z d f κ n l j) := by unfold fastValidI;infer_instance
theorem fastValidI.sound (Fasthv : fastValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Fasthv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Fastmv b u s b u
  let c := Fastmv b u s r t
  let y := Fastmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*FastvRate u ≤ s ∧ 8840 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*FastvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold fastGateI;dsimp only;infer_instance

theorem fastGateI.sound (hg : fastGateI b u r t z n m L₀ s f κ ε p q j) :
    FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Fasthv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Fastmv_eq hs]
    exact_mod_cast hk
  · rw [←Fastmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
      (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := fastValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def fastWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := FastvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (fastWindowI D u r t z n f) := by
  unfold fastWindowI;dsimp only;infer_instance

theorem fastWindowI.sound (h : fastWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Fasthv : b ≤ D.hi) :
    FastLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv



def graphFee (c : ℕ) := 1483400000+8692100*c
def quotientCost (s v : ℕ) := min 270 (max 132 (max ((68500+s-1)/s) ((30500+v-1)/v)))
def goodCost (s v c : ℕ) :=
  188 ≤ s ∧ 132 ≤ c ∧ (270 ≤ c ∨ 68500 ≤ c*s ∧ 30500 ≤ c*v)
instance : Decidable (goodCost s v c) := by unfold goodCost;infer_instance
theorem goodCost.mono (h : goodCost s v c) (hs : s ≤ b) : goodCost b v c :=
  ⟨h.1.trans hs,h.2.1,h.2.2.imp_right fun h => ⟨h.1.trans (Nat.mul_le_mul_left c hs),h.2⟩⟩
def compactI (l u : ℕ) := 0 < l ∧ 0 < u ∧ occI 348 151 l u 0 0 0*46213 < 393219273554
instance : Decidable (compactI l u) := by unfold compactI;infer_instance
theorem compactI.sound (h : compactI l u) (hl : l ≤ b) :
    (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum := by
  obtain ⟨hb,hu,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  rw [←occI_eq hb hu (by simp) (by simp),compactSum,lt_div_iff₀ (by norm_num)]
  exact_mod_cast hh

def fastFee (b u : ℕ) :=
  ∃ n c : ℕ, 0 < n ∧ n ≤ screenPrice b u ∧
    (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum ∧
    goodCost (FastsRate b u) (FastvRate u) c ∧
    FastLicensed 144500 63000 b u 0 0 0 n (graphFee c) freshSum

def fastI (u : ℕ) (D : Window) :=
  let c := quotientCost (FastsRate D.lo u) (FastvRate u)
  compactI D.lo u ∧ goodCost (FastsRate D.lo u) (FastvRate u) c ∧
    fastWindowI D u 0 0 0 (screenPrice D.lo u) (graphFee c)

instance : Decidable (fastI u D) := by unfold fastI;dsimp only;infer_instance

theorem fastI.sound (h : fastI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    fastFee b u := by
  refine ⟨_,_,screenPrice_pos _ (by omega),screenPrice_mono hl _,h.1.sound hl,h.2.1.mono (by unfold FastsRate;omega),h.2.2.sound hu hl hh⟩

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


def fastScan : ℕ → List (List Window) → Bool
  | i,[] => decide (120 < i)
  | i,L::M => fastCover i 275 ((i+2)/3) L && fastScan (i+1) M

theorem fastScan.sound {M : List (List Window)} (hc : fastScan i M=true)
    (hi : i≤u) (hu' : u≤120) (hh : u≤3*b) (hb : b≤275) (hl : 3≤u) : fastFee b u := by
  induction M generalizing i with
  | nil =>
    rw [fastScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [fastScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact fastCover.sound hc.1 hl (by omega) hb
    exact ih hc.2 hi'
def fastRows : List (List Window) :=
[  [⟨27,109,8840,8840,445958496170,1,1⟩,⟨110,165,8840,8840,482473725061,1,1⟩,⟨166,183,8840,8840,498188468316,1,1⟩,⟨184,200,8840,8840,513100916953,1,1⟩,⟨201,215,8840,8840,526495880460,1,1⟩,⟨216,227,8840,8840,537508321572,1,1⟩,⟨228,237,8840,8840,546577387605,1,1⟩,⟨238,245,8840,8840,553916662606,1,1⟩,⟨246,252,8840,8840,560178788494,1,1⟩,⟨253,257,8840,8840,564923839906,1,1⟩,⟨258,261,8840,8840,568592454202,1,1⟩,⟨262,264,8840,8840,571396656243,1,1⟩,⟨265,275,8840,8840,594509797755,1,1⟩],
  [⟨28,123,8840,8840,460759042042,1,1⟩,⟨124,171,8840,8840,492192492027,1,1⟩,⟨172,192,8840,8840,510498239865,1,1⟩,⟨193,210,8840,8840,526753919191,1,1⟩,⟨211,226,8840,8840,541058330016,1,1⟩,⟨227,239,8840,8840,552970996189,1,1⟩,⟨240,249,8840,8840,562279644394,1,1⟩,⟨250,257,8840,8840,569640576269,1,1⟩,⟨258,264,8840,8840,575922067121,1,1⟩,⟨265,275,8840,8840,598211342922,1,1⟩],
  [⟨28,134,8840,8840,473669850985,1,1⟩,⟨135,177,8840,8840,501955095253,1,1⟩,⟨178,200,8840,8840,522212306005,1,1⟩,⟨201,220,8840,8840,540259542672,1,1⟩,⟨221,237,8840,8840,555691739003,1,1⟩,⟨238,250,8840,8840,567851879206,1,1⟩,⟨251,261,8840,8840,577845925651,1,1⟩,⟨262,269,8840,8840,585439838899,1,1⟩,⟨270,275,8840,8840,627641632230,1,1⟩],
  [⟨28,144,8840,8840,485991047852,1,1⟩,⟨145,183,8840,8840,511761423723,1,1⟩,⟨184,208,8840,8840,533981067355,1,1⟩,⟨209,229,8840,8840,553170379364,1,1⟩,⟨230,246,8840,8840,568861512237,1,1⟩,⟨247,260,8840,8840,581718110049,1,1⟩,⟨261,271,8840,8840,591953516605,1,1⟩,⟨272,275,8840,8840,641404074534,1,1⟩],
  [⟨29,159,8840,8840,501702035670,1,1⟩,⟨160,189,8840,8840,521611363758,1,1⟩,⟨190,216,8840,8840,545804342892,1,1⟩,⟨217,238,8840,8840,566140439707,1,1⟩,⟨239,256,8840,8840,582753996225,1,1⟩,⟨257,270,8840,8840,595859774890,1,1⟩,⟨271,275,8840,8840,640181538816,1,1⟩],
  [⟨29,170,8840,8840,514838837694,1,1⟩,⟨171,201,8840,8840,537036137600,1,1⟩,⟨202,229,8840,8840,562289474234,1,1⟩,⟨230,252,8840,8840,583563725132,1,1⟩,⟨253,270,8840,8840,600436558721,1,1⟩,⟨271,275,8840,8840,643952331642,1,1⟩],
  [⟨29,182,8840,8840,528718767592,1,1⟩,⟨183,215,8840,8840,554195433869,1,1⟩,⟨216,243,8840,8840,579949560809,1,1⟩,⟨244,265,8840,8840,600613880425,1,1⟩,⟨266,275,8840,8840,622088977176,1,1⟩],
  [⟨30,197,8840,8840,544696106320,1,1⟩,⟨198,230,8840,8840,572751546477,1,1⟩,⟨231,257,8840,8840,597906143013,1,1⟩,⟨258,275,8840,8840,615719519001,1,1⟩],
  [⟨30,209,8840,8840,558742592982,1,1⟩,⟨210,243,8840,8840,589412224993,1,1⟩,⟨244,270,8840,8840,614849140144,1,1⟩,⟨271,275,8840,8840,655306260959,1,1⟩],
  [⟨30,217,8840,8840,570153752233,1,1⟩,⟨218,252,8840,8840,602592112192,1,1⟩,⟨253,275,8840,8840,625589250541,1,1⟩],
  [⟨31,222,8840,8840,579574696112,1,1⟩,⟨223,258,8840,8840,613150612143,1,1⟩,⟨259,275,8840,8840,632313060116,1,1⟩],
  [⟨31,228,8840,8840,589717152808,1,1⟩,⟨229,266,8840,8840,625332393513,1,1⟩,⟨267,275,8840,8840,646172670783,1,1⟩],
  [⟨31,233,8840,8840,599214071450,1,1⟩,⟨234,272,8840,8840,635979275158,1,1⟩,⟨273,275,8840,8840,680597383052,1,1⟩],
  [⟨32,238,8840,8840,608747221618,1,1⟩,⟨239,275,8840,8840,644589794992,1,1⟩],
  [⟨32,244,8840,8840,619011002115,1,1⟩,⟨245,275,8840,8840,651342605953,1,1⟩],
  [⟨32,240,8840,8840,626785760931,1,1⟩,⟨241,275,8840,8840,660905659779,1,1⟩],
  [⟨33,245,8840,8840,636495705092,1,1⟩,⟨246,275,8840,8840,667496027344,1,1⟩],
  [⟨33,250,8840,8840,646242112038,1,1⟩,⟨251,275,8840,8840,674088034427,1,1⟩],
  [⟨33,255,8840,8840,656024871892,1,1⟩,⟨256,275,8840,8840,680681800295,1,1⟩],
  [⟨34,260,8840,8840,665843875268,1,1⟩,⟨261,275,8840,8840,687277439631,1,1⟩],
  [⟨34,265,8840,8840,675699013295,1,1⟩,⟨266,275,8840,8840,693875062738,1,1⟩],
  [⟨34,270,8840,8840,685590177636,1,1⟩,⟨271,275,8840,8840,710396784469,1,1⟩],
  [⟨35,275,8840,8840,695517260507,1,1⟩],
  [⟨35,275,8840,8840,701803989793,1,1⟩],
  [⟨35,275,8840,8840,708094477397,1,1⟩],
  [⟨36,275,8840,8840,714388783068,1,1⟩],
  [⟨36,275,8840,8840,720686964406,1,1⟩],
  [⟨36,275,8840,8840,726989076953,1,1⟩],
  [⟨37,275,8840,8840,733295174280,1,1⟩],
  [⟨37,275,8840,8840,739605308067,1,1⟩],
  [⟨37,275,8840,8840,745919528180,1,1⟩],
  [⟨38,275,8840,8840,752237882745,1,1⟩],
  [⟨38,275,8840,8840,758560418218,1,1⟩],
  [⟨38,275,8840,8840,764887179449,1,1⟩],
  [⟨39,275,8840,8840,771218209749,1,1⟩],
  [⟨39,275,8840,8840,777553550948,1,1⟩],
  [⟨39,275,8840,8840,783893243453,1,1⟩],
  [⟨40,275,8840,8840,790237326303,1,1⟩],
  [⟨40,275,8840,8840,796585837222,1,1⟩],
  [⟨40,275,8840,8840,802938812667,1,1⟩]]
theorem fastReady : fastScan 81 fastRows = true := by decide +kernel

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
    (he : Licensed 144500 63000 b u 0 0 0 n (117790^2) freshSum) : T.card < n := by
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
  low : F.totalDegree ≤ 275
  thin : Raw.index F ≤ 120
  head : altitude 132102 F < 204*178315
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 33 ≤ 120) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46213) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132102 F < 204*178315 := by
  suffices altitude 132102 F ≤ 204*178315-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132102 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤18 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤55) :
    (if u ≤ 21 then 275 else 153) ≤ top7110 u ∧ (u≤18 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((if i+3 ≤ 21 then 275 else 153) ≤ top7110 (i+3) ∧
      (i+3≤18 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 53 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 53 by omega))

end Pine71.Contact
end
end UnitHingePulse
end

section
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
def Midhv (b u s : ℕ) :=
  let v := MidvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Midmv (b u s a w : ℕ) :=
  let v := MidvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Midhv_eq (hs : 33*MidvRate u ≤ s) (b : ℕ) : (Midhv b u s:ℚ) = MidcostH b u s := by
  have he : 220*u*MidvRate u ≤ 120*b*MidvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*MidvRate u),Nat.zero_le (b*MidvRate u)]
  unfold Midhv MidcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Midmv_eq (hs : 33*MidvRate u ≤ s) (b a w : ℕ) :
    (Midmv b u s a w:ℚ) = MidcostM b u s a w := by
  have he : 220*u*w*MidvRate u ≤ 20*MidvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*MidvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*MidvRate u)]
  unfold Midmv MidcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def midGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (midGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold midGateI;dsimp only;infer_instance

theorem midGateI.sound (hg : midGateI b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def midWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    midGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    midGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (midWindowI D u r t z n f) := by
  unfold midWindowI;dsimp only;infer_instance

theorem midWindowI.sound (h : midWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv



def midFee (b u : ℕ) :=
  ∃ n c : ℕ, 0 < n ∧ n ≤ screenPrice b u ∧
    (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum ∧
    goodCost (MidsRate b u) (MidvRate u) c ∧
    (b ≤ 137 → u ≤ 61 → 270 ≤ c) ∧
    MidLicensed 144500 63000 b u 0 0 0 n (graphFee c) freshSum

def midI (u : ℕ) (D : Window) :=
  let c := if D.lo ≤ 137 ∧ u ≤ 61 then 270 else quotientCost (MidsRate D.lo u) (MidvRate u)
  compactI D.lo u ∧ goodCost (MidsRate D.lo u) (MidvRate u) c ∧
    (D.lo ≤ 137 → u ≤ 61 → 270 ≤ c) ∧
    midWindowI D u 0 0 0 (screenPrice D.lo u) (graphFee c)

instance : Decidable (midI u D) := by unfold midI;dsimp only;infer_instance

theorem midI.sound (h : midI u D) (hu : 3≤u) (hl : D.lo ≤ b) (hh : b ≤ D.hi) :
    midFee b u := by
  refine ⟨_,_,screenPrice_pos _ (by omega),screenPrice_mono hl _,h.1.sound hl,h.2.1.mono (by unfold MidsRate;omega),fun h₀ => h.2.2.1 (hl.trans h₀),h.2.2.2.sound hu hl hh⟩

def midCover (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v<l)
  | l,D::L => decide (D.lo≤l ∧ midI u D) && midCover u v (D.hi+1) L

theorem midCover.sound {L : List Window} (hc : midCover u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : midFee b u := by
  induction L generalizing l with
  | nil =>
    rw [midCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [midCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he


def midStart (u : ℕ) := if u ≤ 59 then top7110 u+1 else (u+2)/3

def midScan : ℕ → List (List Window) → Bool
  | i,[] => decide (80 < i)
  | i,L::M => midCover i 275 (midStart i) L && midScan (i+1) M

theorem midScan.sound {M : List (List Window)} (hc : midScan i M=true)
    (hi : i≤u) (hu' : u≤80) (hh : midStart u ≤ b) (hb : b≤275) (hl : 3≤u) : midFee b u := by
  induction M generalizing i with
  | nil =>
    rw [midScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [midScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact midCover.sound hc.1 hl (by omega) hb
    exact ih hc.2 hi'
def midRows : List (List Window) :=
[  [],
  [⟨237,248,9440,9880,102923020670,1,1⟩,⟨249,275,9920,10960,132978969538,1,1⟩],
  [⟨231,249,9200,9920,106870703303,1,1⟩,⟨250,275,9960,10960,138993313022,1,1⟩],
  [⟨225,249,8960,9920,110540879210,1,1⟩,⟨250,275,9960,10960,141661099630,1,1⟩],
  [⟨220,250,8760,9960,114542738895,1,1⟩,⟨251,275,10000,10960,147674414424,1,1⟩],
  [⟨215,251,8560,10000,118578250548,1,1⟩,⟨252,275,10040,10960,153658673144,1,1⟩],
  [⟨211,253,8400,10080,122991212618,1,1⟩,⟨254,275,10120,10960,162762526440,1,1⟩],
  [⟨225,260,8960,10360,129230790827,1,1⟩,⟨261,275,10400,10960,186155448464,1,1⟩],
  [⟨221,261,8800,10400,133450620070,1,1⟩,⟨262,275,10440,10960,191405269658,1,1⟩],
  [⟨218,262,8680,10440,137707031828,1,1⟩,⟨263,275,10480,10960,196375763563,1,1⟩],
  [⟨214,263,8520,10480,142000525035,1,1⟩,⟨264,275,10520,10960,201358821797,1,1⟩],
  [⟨212,265,8440,10560,146730956389,1,1⟩,⟨266,275,10600,10960,208354556493,1,1⟩],
  [⟨209,267,8320,10640,151522631513,1,1⟩,⟨268,275,10680,10960,215324904836,1,1⟩],
  [⟨206,268,8200,10680,155953640690,1,1⟩,⟨269,275,10720,10960,220327877846,1,1⟩],
  [⟨204,270,8120,10760,160858069221,1,1⟩,⟨271,275,10800,10960,227281671854,1,1⟩],
  [⟨202,272,8040,10840,165825607525,1,1⟩,⟨273,275,10880,10960,234217401524,1,1⟩],
  [⟨200,274,7960,10920,170856871624,1,1⟩,⟨275,275,10960,10960,241211745078,1,1⟩],
  [⟨198,275,7880,10960,175482358153,1,1⟩],
  [⟨196,244,7800,9720,185119535293,1,1⟩,⟨245,254,9760,10120,190932947255,1,1⟩,⟨255,275,10160,10960,223516937511,1,1⟩],
  [⟨194,246,7720,9800,190505374907,1,1⟩,⟨247,256,9840,10200,196460437584,1,1⟩,⟨257,275,10240,10960,233088371157,1,1⟩],
  [⟨193,249,7680,9920,196573575526,1,1⟩,⟨250,266,9960,10600,209130046418,1,1⟩,⟨267,275,10640,10960,260974029843,1,1⟩],
  [⟨191,251,7600,10000,202118456816,1,1⟩,⟨252,275,10040,10960,224679224856,1,1⟩],
  [⟨189,253,7520,10080,207736730531,1,1⟩,⟨254,275,10120,10960,234575050116,1,1⟩],
  [⟨188,255,7480,10160,213429016069,1,1⟩,⟨256,275,10200,10960,244323260606,1,1⟩],
  [⟨186,257,7400,10240,219195923224,1,1⟩,⟨258,275,10280,10960,253941893008,1,1⟩],
  [⟨185,260,7360,10360,225720897350,1,1⟩,⟨261,275,10400,10960,266326102363,1,1⟩],
  [⟨183,262,7280,10440,231653648184,1,1⟩,⟨263,275,10480,10960,274504563082,1,1⟩],
  [⟨182,264,7240,10520,237662890930,1,1⟩,⟨265,275,10560,10960,282345761286,1,1⟩],
  [⟨187,263,7440,10480,244464132044,1,1⟩,⟨264,275,10520,10960,286916082034,1,1⟩],
  [⟨186,262,7400,10440,251336172113,1,1⟩,⟨263,275,10480,10960,291626234151,1,1⟩],
  [⟨185,261,7360,10400,258277442535,1,1⟩,⟨262,275,10440,10960,296480408131,1,1⟩],
  [⟨183,260,7280,10360,265286340422,1,1⟩,⟨261,275,10400,10960,301186205516,1,1⟩],
  [⟨181,259,7200,10320,272317445314,1,1⟩,⟨260,275,10360,10960,305603779836,1,1⟩],
  [⟨178,256,7080,10200,276231671306,1,1⟩,⟨257,275,10240,10960,304425470652,1,1⟩],
  [⟨175,253,6960,10080,279225618913,1,1⟩,⟨254,261,10120,10400,286799329379,1,1⟩,⟨262,275,10440,10960,325694397627,1,1⟩],
  [⟨172,250,6840,9960,282169822347,1,1⟩,⟨251,259,10000,10320,291650276027,1,1⟩,⟨260,275,10360,10960,328258925043,1,1⟩],
  [⟨169,247,6720,9840,285062117658,1,1⟩,⟨248,257,9880,10240,296478670180,1,1⟩,⟨258,275,10280,10960,328490346054,1,1⟩],
  [⟨20,98,3795,3880,163950974849,1,1⟩,⟨99,225,3920,8960,304805658687,1,1⟩,⟨226,256,9000,10200,304459731594,1,1⟩,⟨257,275,10240,10960,330036819979,1,1⟩],
  [⟨21,102,3861,4040,172970370595,1,1⟩,⟨103,224,4080,8920,307253657290,1,1⟩,⟨225,257,8960,10240,314717160128,1,1⟩,⟨258,275,10280,10960,344059362245,1,1⟩],
  [⟨21,102,3927,4040,177121327709,1,1⟩,⟨103,222,4080,8840,314154558088,1,1⟩,⟨223,257,8880,10240,323817942586,1,1⟩,⟨258,275,10280,10960,351746696665,1,1⟩],
  [⟨21,103,3993,4080,182650216141,1,1⟩,⟨104,221,4120,8800,320601326895,1,1⟩,⟨222,258,8840,10280,333909758203,1,1⟩,⟨259,275,10320,10960,365558714026,1,1⟩],
  [⟨22,106,4059,4200,191059325489,1,1⟩,⟨107,220,4240,8760,324358637346,1,1⟩,⟨221,258,8800,10280,344150870946,1,1⟩,⟨259,275,10320,10960,374449409242,1,1⟩],
  [⟨22,106,4125,4200,195481462181,1,1⟩,⟨107,218,4240,8680,331223608563,1,1⟩,⟨219,259,8720,10320,354749105032,1,1⟩,⟨260,275,10360,10960,388788831275,1,1⟩],
  [⟨22,106,4191,4200,199940954605,1,1⟩,⟨107,216,4240,8600,338093742832,1,1⟩,⟨217,259,8640,10320,363811715876,1,1⟩,⟨260,275,10360,10960,396494999578,1,1⟩],
  [⟨23,108,4257,4280,207453266170,1,1⟩,⟨109,215,4320,8560,343149927591,1,1⟩,⟨216,258,8600,10280,372293013854,1,1⟩,⟨259,275,10320,10960,399021519681,1,1⟩],
  [⟨23,107,4323,4323,212471882523,1,1⟩,⟨108,212,4323,8440,348638721479,1,1⟩,⟨213,257,8480,10240,380555158282,1,1⟩,⟨258,264,10280,10520,391282628473,1,1⟩,⟨265,275,10560,10960,438712991430,1,1⟩],
  [⟨23,104,4389,4389,216837691912,1,1⟩,⟨105,210,4389,8360,352697959090,1,1⟩,⟨211,256,8400,10200,388305976724,1,1⟩,⟨257,261,10240,10400,396193717388,1,1⟩,⟨262,275,10440,10960,433756491075,1,1⟩],
  [⟨24,107,4455,4455,225109755771,1,1⟩,⟨108,209,4455,8320,358493594817,1,1⟩,⟨210,255,8360,10160,397218613457,1,1⟩,⟨256,262,10200,10440,408055260321,1,1⟩,⟨263,275,10480,10960,447759550539,1,1⟩],
  [⟨24,103,4521,4521,228934003809,1,1⟩,⟨104,208,4521,8280,364284173294,1,1⟩,⟨209,254,8320,10120,405396240588,1,1⟩,⟨255,262,10160,10440,418276459377,1,1⟩,⟨263,275,10480,10960,456436375267,1,1⟩],
  [⟨24,99,4587,4587,232722305514,1,1⟩,⟨100,207,4587,8240,370068840378,1,1⟩,⟨208,253,8280,10080,413685783415,1,1⟩,⟨254,262,10120,10440,428680559792,1,1⟩,⟨263,275,10480,10960,465270582577,1,1⟩],
  [⟨25,100,4653,4653,240024441172,1,1⟩,⟨101,206,4653,8200,375846724448,1,1⟩,⟨207,253,8240,10080,423157579124,1,1⟩,⟨254,262,10120,10440,439270969182,1,1⟩,⟨263,275,10480,10960,474265385337,1,1⟩],
  [⟨25,95,4719,4719,243104921364,1,1⟩,⟨96,204,4719,8120,380419989306,1,1⟩,⟨205,251,8160,10000,430413234120,1,1⟩,⟨252,262,10040,10440,450051182875,1,1⟩,⟨263,275,10480,10960,483424041994,1,1⟩],
  [⟨25,90,4785,4785,246099094034,1,1⟩,⟨91,203,4785,8080,386153435072,1,1⟩,⟨204,251,8120,10000,440174049788,1,1⟩,⟨252,262,10040,10440,461024787719,1,1⟩,⟨263,275,10480,10960,492749859971,1,1⟩],
  [⟨26,90,4851,4851,252876552077,1,1⟩,⟨91,201,4851,8000,390622468901,1,1⟩,⟨202,249,8040,9920,447599679803,1,1⟩,⟨250,262,9960,10440,472040023681,1,1⟩,⟨263,275,10480,10960,502246199162,1,1⟩],
  [⟨26,84,4917,4917,254998672624,1,1⟩,⟨85,200,4917,7960,396306377623,1,1⟩,⟨201,249,8000,9920,457657645078,1,1⟩,⟨250,261,9960,10400,481571603340,1,1⟩,⟨262,271,10440,10800,502201845521,1,1⟩,⟨272,275,10840,10960,554325432650,1,1⟩],
  [⟨26,77,4983,4983,256156484877,1,1⟩,⟨78,198,4983,7880,400664582060,1,1⟩,⟨199,248,7920,9880,466479285860,1,1⟩,⟨249,260,9920,10360,491038584485,1,1⟩,⟨261,262,10400,10440,495143274937,1,1⟩,⟨263,275,10480,10960,521764164931,1,1⟩],
  [⟨27,75,5049,5049,261334071529,1,1⟩,⟨76,197,5049,7840,406293722505,1,1⟩,⟨198,246,7880,9800,473273646728,1,1⟩,⟨247,258,9840,10280,498031990986,1,1⟩,⟨259,261,10320,10400,504170189822,1,1⟩,⟨262,266,10440,10600,514251493851,1,1⟩,⟨267,275,10640,10960,550194354603,1,1⟩],
  [⟨27,69,5115,5115,263525192864,1,1⟩,⟨70,195,5115,7760,411331271939,1,1⟩,⟨196,245,7800,9760,482277149759,1,1⟩,⟨246,257,9800,10240,507699289953,1,1⟩,⟨258,260,10280,10360,513953289203,1,1⟩,⟨261,261,10400,10400,515839459775,1,1⟩,⟨262,263,10440,10480,520231424046,1,1⟩,⟨264,275,10520,10960,545781286728,1,1⟩]]
theorem midReady : midScan 23 midRows = true := by decide +kernel

end Pine71.Tests
end
end
