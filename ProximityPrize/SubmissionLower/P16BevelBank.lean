import ProximityPrize.SubmissionLower.P16Arc029
set_option Elab.async false
set_option linter.all false

section
section UnitJointBridge
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 344. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 344-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 224 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 224 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 275 120 33).filter
  (fun x => x 2 + x 3 ≤ 52 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 275 ∧ ord x ≤ 120 ∧
    x 3 ≤ 33 ∧ x 2 + x 3 ≤ 52 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 120 33 52 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 120 → d ≤ 33 → c+d ≤ 52 →
      h < Tickets.Joint.fee 120 33 52 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 224 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 275 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 275 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 120 33 52 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 275) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 275 120 33 d n := by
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

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 275 120 33 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 275 120 33 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ vault pin msg m 275 120 33 d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m 275 120 33 d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Pine71.Contact.JointSeed
end
end UnitJointBridge

section UnitJointRamp
set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp (m z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j)

theorem reverse_ranges (m z n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
      (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j) =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem reverse_eq (m z n r f u : ℕ) (hr : r ≤ f) :
    reverseRamp m z n r f u =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 120-(b+2*c+3*d)
  let f := 52-(c+d)
  let r := min (33-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (225-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (225-(b+c+d)),Tickets.Joint.fee 120 33 52 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Pine71.Contact.JointSeed
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 224 the edge n + b + c + d = 344 cuts each row once. -/
def tailLen (g : ℕ) := min (275-224) (120-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 52 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 120 →
      row b c d = ∑ i ∈ range (225-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 120 33 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 52
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 225-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 275+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 275+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (225-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 120 33 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 120-(b+2*c+3*d)
  let f := 52-(c+d)
  let r := min (33-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 344 (120-g) r f u -
    reverseRamp (m+2*g) 344 (120-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 120) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (225-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 120-(b+2*c+3*d)
  let f := 52-(c+d)
  let r := min (33-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 344 (120-g) r f u - reverseRamp (m+2*g) 344 (120-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 120-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 120 := by unfold g;omega
  let i := 120-g-1-j
  let a := 225-g+j
  have he : a+b+c+d=225+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(225+j)-344 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(225+j)-344) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (33-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(344+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 120 33 52 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(225+j)-344)+i=344 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (33-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 120 33 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 120 33 52 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 33 then
    loop (fun c => loop (fun b => g b c d) (120-3*d-2*c+1)) ((120-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (204*178315))
def demand := clipped (rowBill 204)

def lnJ {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
theorem lnJ_eq {α : Type} (x : ℕ) (f : ℕ → α) : lnJ x f = f x := by cases x <;> rfl
def leastJ (a b : ℕ) : ℕ := if Nat.ble a b then a else b
def mostJ (a b : ℕ) : ℕ := if Nat.ble a b then b else a
theorem leastJ_eq (x y : ℕ) : leastJ x y = min x y := by
  unfold leastJ
  cases h : Nat.ble x y
  · have hn : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (Nat.min_eq_right (Nat.le_of_not_ge hn)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
theorem mostJ_eq (x y : ℕ) : mostJ x y = max x y := by
  unfold mostJ
  cases h : Nat.ble x y
  · have hn : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (Nat.max_eq_left (Nat.le_of_not_ge hn)).symm
  · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm

def lineJ (m s n : ℕ) : ℕ :=
  lnJ (leastJ n (Nat.add (Nat.div m s) 1)) fun j =>
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2
theorem lineJ_eq (m s n : ℕ) : lineJ m s n = ramp m s n := by
  unfold lineJ ramp; simp only [lnJ_eq, leastJ_eq]; rfl

def firstJ (m n r f u : ℕ) : ℕ :=
  lnJ (leastJ n (Nat.add (leastJ r (Nat.div u 3)) 1)) fun l =>
  lnJ (leastJ n (mostJ l (Nat.add (leastJ f (Nat.div (Nat.sub u r) 2)) 1))) fun h =>
  lnJ (leastJ n (mostJ h (Nat.add (Nat.sub u (Nat.add f r)) 1))) fun j =>
  Nat.add (Nat.add (Nat.add (lineJ m 4 l)
    (lineJ (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (lineJ (Nat.sub (Nat.sub m (Nat.add f r)) (Nat.mul 2 h)) 2 (Nat.sub j h)))
    (lineJ (Nat.sub (Nat.sub m u) j) 1 (Nat.sub n j))
theorem firstJ_eq (m n r f u : ℕ) : firstJ m n r f u = clippedRamp m n r f u := by
  unfold firstJ clippedRamp; simp only [lnJ_eq, leastJ_eq, mostJ_eq, lineJ_eq]; rfl

def revJ (m z n r f u : ℕ) : ℕ :=
  lnJ (leastJ n (Nat.add (leastJ r (Nat.div u 3)) 1)) fun l =>
  lnJ (leastJ n (mostJ l (Nat.add (leastJ f (Nat.div (Nat.sub u r) 2)) 1))) fun h =>
  lnJ (leastJ n (mostJ h (Nat.add (Nat.sub u (Nat.add f r)) 1))) fun j =>
  Nat.add (Nat.add (Nat.add (lineJ (Nat.sub m z) 2 l)
    (lineJ (Nat.sub (Nat.sub (Nat.sub m z) r) l) 1 (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub (Nat.sub m z) (Nat.add f r))))
    (lineJ (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) 1 (Nat.sub n j))
theorem revJ_eq (m z n r f u : ℕ) : revJ m z n r f u = reverseRamp m z n r f u := by
  unfold revJ reverseRamp; simp only [lnJ_eq, leastJ_eq, mostJ_eq, lineJ_eq]; rfl

private theorem rev_zeroJ (m z n r f u : ℕ) (hm : m ≤ z) (hn : m + n ≤ z + u + 1) :
    reverseRamp m z n r f u = 0 := by
  have h (s n : ℕ) : ramp 0 s n = 0 := by simp [ramp]
  simp [reverseRamp, Nat.sub_eq_zero_of_le hm, show m + n - 1 - z - u = 0 by omega, h]

def backJ (m z n r f u : ℕ) : ℕ :=
  if Nat.ble m z && Nat.ble (Nat.add m n) (Nat.add (Nat.add z u) 1) then 0
  else revJ m z n r f u
theorem backJ_eq (m z n r f u : ℕ) : backJ m z n r f u = reverseRamp m z n r f u := by
  unfold backJ
  split
  · rename_i h; simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact (rev_zeroJ m z n r f u h.1 h.2).symm
  · exact revJ_eq ..

def limJ (b c s e : ℕ) : ℕ :=
  leastJ (leastJ (leastJ (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) e))
    (leastJ (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) e)))
    (leastJ (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) e) 3))
theorem limJ_eq (b c s e : ℕ) : limJ b c s e = Tickets.limit b c s e := by
  unfold limJ Tickets.limit; simp only [leastJ_eq]; rfl

def loopJ (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => lnJ (Nat.add acc (f n)) fun acc' => loopJ f n acc'
theorem loopJ_eq (f : ℕ → ℕ) (n acc : ℕ) : loopJ f n acc = acc + loop f n := by
  induction n generalizing acc with
  | zero => simp [loopJ, loop]
  | succ n ih =>
    rw [loopJ, lnJ_eq, ih, loop]
    change acc + f n + loop f n = acc + (loop f n + f n)
    omega

private theorem loop_zero (n : ℕ) : loop (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, ih]

def billRowJ (w half deg cap m r f b c d : ℕ) : ℕ :=
  lnJ (Nat.add (Nat.add b c) d) fun g =>
  lnJ (Nat.sub w (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))) fun s =>
  lnJ (leastJ (limJ b c s r) (leastJ (Nat.add (Nat.add s f) r)
    (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))) fun u =>
  lnJ (Nat.add m (Nat.mul 2 g)) fun k =>
  lnJ (Nat.sub w g) fun n =>
  lnJ (leastJ (Nat.sub deg half) n) fun tl =>
  Nat.add (firstJ m (Nat.sub (Nat.add half 1) g) r f u)
    (Nat.sub (backJ k cap n r f u) (backJ k cap (Nat.sub n tl) r f u))

def costJ (w limD limCD half deg cap m d : ℕ) : ℕ :=
  if Nat.ble d limD then
    lnJ (Nat.sub w (Nat.mul 3 d)) fun wd =>
    lnJ (Nat.sub limD d) fun ld =>
    loopJ (fun c =>
      if Nat.ble (Nat.add c d) limCD then
        lnJ (Nat.sub limCD (Nat.add c d)) fun f =>
        lnJ (leastJ ld f) fun r =>
        loopJ (fun b => billRowJ w half deg cap m r f b c d)
          (Nat.add (Nat.sub wd (Nat.mul 2 c)) 1) 0
      else 0)
      (Nat.add (Nat.div wd 2) 1) 0
  else 0

def capRowJ (w half deg p q b c d : ℕ) : ℕ :=
  lnJ (Nat.add (Nat.add b c) d) fun g =>
  lineJ (Nat.sub q (Nat.mul g p)) p
    (Nat.add (Nat.sub (Nat.add half 1) g) (leastJ (Nat.sub deg half) (Nat.sub w g)))

def capJ (w limD limCD half deg p q d : ℕ) : ℕ :=
  if Nat.ble d limD then
    lnJ (Nat.sub w (Nat.mul 3 d)) fun wd =>
    loopJ (fun c =>
      if Nat.ble (Nat.add c d) limCD then
        loopJ (fun b => capRowJ w half deg p q b c d)
          (Nat.add (Nat.sub wd (Nat.mul 2 c)) 1) 0
      else 0)
      (Nat.add (Nat.div wd 2) 1) 0
  else 0

private theorem loop_congr {f g : ℕ → ℕ} (h : ∀ i, f i = g i) (n : ℕ) : loop f n = loop g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, loop, ih, h]

theorem costJ_eq (d : ℕ) : costJ 120 33 52 224 275 344 204 d = subtotal demand d := by
  unfold costJ subtotal
  by_cases hd : d ≤ 33
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [lnJ_eq, loopJ_eq, Nat.zero_add]
    refine loop_congr (fun c => ?_) _
    by_cases hc : c + d ≤ 52
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 52 from hc))]
      simp only [lnJ_eq, leastJ_eq, loopJ_eq, Nat.zero_add]
      refine loop_congr (fun b => ?_) _
      unfold billRowJ demand clipped rowBill baseFee edgeFee tailLen
      rw [if_pos hc]
      simp only [lnJ_eq, leastJ_eq, limJ_eq, firstJ_eq, backJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 52 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]
      symm
      calc loop (fun b => demand b c d) (120 - 3 * d - 2 * c + 1)
          = loop (fun _ => 0) (120 - 3 * d - 2 * c + 1) :=
            loop_congr (fun b => by unfold demand clipped; rw [if_neg hc]) _
        _ = 0 := loop_zero _
  · have hdb : ¬ (Nat.ble d 33 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]

theorem capJ_eq (d : ℕ) : capJ 120 33 52 224 275 132102 (204*178315) d = subtotal capacity d := by
  unfold capJ subtotal
  by_cases hd : d ≤ 33
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [lnJ_eq, loopJ_eq, Nat.zero_add]
    refine loop_congr (fun c => ?_) _
    by_cases hc : c + d ≤ 52
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 52 from hc))]
      refine loop_congr (fun b => ?_) _
      unfold capRowJ capacity clipped rowArea tailLen
      rw [if_pos hc]
      simp only [lnJ_eq, leastJ_eq, lineJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 52 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]
      symm
      calc loop (fun b => capacity b c d) (120 - 3 * d - 2 * c + 1)
          = loop (fun _ => 0) (120 - 3 * d - 2 * c + 1) :=
            loop_congr (fun b => by unfold capacity clipped; rw [if_neg hc]) _
        _ = 0 := loop_zero _
  · have hdb : ¬ (Nat.ble d 33 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]


end Pine71.Contact.JointSeed
end
end JointRows
end UnitJointRamp

section UnitJointValuesA
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 11368118778738 ∧ subtotal demand 0 = 37995825 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum7 : subtotal capacity 7 = 8101705440228 ∧ subtotal demand 7 = 29449966 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum11 : subtotal capacity 11 = 6427937823600 ∧ subtotal demand 11 = 24616910 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum12 : subtotal capacity 12 = 6032944232838 ∧ subtotal demand 12 = 23415521 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum18 : subtotal capacity 18 = 3875180346870 ∧ subtotal demand 18 = 16330922 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum21 : subtotal capacity 21 = 2952811814220 ∧ subtotal demand 21 = 12981585 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum25 : subtotal capacity 25 = 1904767497678 ∧ subtotal demand 25 = 8871820 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum30 : subtotal capacity 30 = 901947726720 ∧ subtotal demand 30 = 4532502 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum33 : subtotal capacity 33 = 470945501928 ∧ subtotal demand 33 = 2492622 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed
end
end UnitJointValuesA

section UnitFourthLeft
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 279. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 279-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 183 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 183 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 222 96 26).filter
  (fun x => x 2 + x 3 ≤ 41 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 222 ∧ ord x ≤ 96 ∧
    x 3 ≤ 26 ∧ x 2 + x 3 ≤ 41 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 96 26 41 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 96 → d ≤ 26 → c+d ≤ 41 →
      h < Tickets.Joint.fee 96 26 41 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 183 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 222 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 222 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 96 26 41 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 222) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 222 96 26 d n := by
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

end Pine71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 96-(b+2*c+3*d)
  let f := 41-(c+d)
  let r := min (26-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (184-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (184-(b+c+d)),Tickets.Joint.fee 96 26 41 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Pine71.Contact.JointSeed.FourthLeft
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 183 the edge n + b + c + d = 279 cuts each row once. -/
def tailLen (g : ℕ) := min (222-183) (96-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 41 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 96 →
      row b c d = ∑ i ∈ range (184-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 96 26 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 41
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 184-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 222+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 222+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (184-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 96 26 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 96-(b+2*c+3*d)
  let f := 41-(c+d)
  let r := min (26-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 279 (96-g) r f u -
    reverseRamp (m+2*g) 279 (96-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 96) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (184-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 96-(b+2*c+3*d)
  let f := 41-(c+d)
  let r := min (26-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 279 (96-g) r f u - reverseRamp (m+2*g) 279 (96-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 96-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 96 := by unfold g;omega
  let i := 96-g-1-j
  let a := 184-g+j
  have he : a+b+c+d=184+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(184+j)-279 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(184+j)-279) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (26-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(279+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 96 26 41 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(184+j)-279)+i=279 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (26-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 96 26 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 96 26 41 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 26 then
    loop (fun c => loop (fun b => g b c d) (96-3*d-2*c+1)) ((96-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (165*178315-0))
def demand (m : ℕ) := clipped (rowBill m)

theorem costJ_eq (m d : ℕ) : JointSeed.costJ 96 26 41 183 222 279 m d = subtotal (demand m) d := by
  unfold JointSeed.costJ subtotal
  by_cases hd : d ≤ 26
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [JointSeed.lnJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
    have hlc : ∀ (f g : ℕ → ℕ), (∀ i, f i = g i) → ∀ n, loop f n = loop g n := by
      intro f g h n; induction n with | zero => rfl | succ n ih => rw [loop, loop, ih, h]
    have hlz : ∀ n, loop (fun _ => 0) n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [loop, ih]
    refine hlc _ _ (fun c => ?_) _
    by_cases hc : c + d ≤ 41
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 41 from hc))]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
      refine hlc _ _ (fun b => ?_) _
      unfold JointSeed.billRowJ demand clipped rowBill baseFee edgeFee tailLen
      rw [if_pos hc]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.limJ_eq, JointSeed.firstJ_eq, JointSeed.backJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 41 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]; symm
      exact (hlc _ _ (fun b => by unfold demand clipped; rw [if_neg hc]) _).trans (hlz _)
  · have hdb : ¬ (Nat.ble d 26 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]

theorem capJ_eq (d : ℕ) : JointSeed.capJ 96 26 41 183 222 132102 (165*178315-0) d = subtotal capacity d := by
  unfold JointSeed.capJ subtotal
  by_cases hd : d ≤ 26
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [JointSeed.lnJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
    have hlc : ∀ (f g : ℕ → ℕ), (∀ i, f i = g i) → ∀ n, loop f n = loop g n := by
      intro f g h n; induction n with | zero => rfl | succ n ih => rw [loop, loop, ih, h]
    have hlz : ∀ n, loop (fun _ => 0) n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [loop, ih]
    refine hlc _ _ (fun c => ?_) _
    by_cases hc : c + d ≤ 41
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 41 from hc))]
      refine hlc _ _ (fun b => ?_) _
      unfold JointSeed.capRowJ capacity clipped rowArea tailLen
      rw [if_pos hc]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.lineJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 41 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]; symm
      exact (hlc _ _ (fun b => by unfold capacity clipped; rw [if_neg hc]) _).trans (hlz _)
  · have hdb : ¬ (Nat.ble d 26 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]


end Pine71.Contact.JointSeed.FourthLeft
end
end JointRows
end UnitFourthLeft

section UnitFourthLeft0
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 4818720468408 ∧ subtotal (demand 165) 0 = 16159821 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum7 : subtotal capacity 7 = 3122918456490 ∧ subtotal (demand 165) 7 = 11640026 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum11 : subtotal capacity 11 = 2285399987970 ∧ subtotal (demand 165) 11 = 9100912 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum12 : subtotal capacity 12 = 2092205405280 ∧ subtotal (demand 165) 12 = 8474151 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum18 : subtotal capacity 18 = 1087511190426 ∧ subtotal (demand 165) 18 = 4889937 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum21 : subtotal capacity 21 = 698177543607 ∧ subtotal (demand 165) 21 = 3314907 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum25 : subtotal capacity 25 = 307433687418 ∧ subtotal (demand 165) 25 = 1578796 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft0
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 10876748042430 ∧ subtotal demand 1 = 36765990 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum6 : subtotal capacity 6 = 8542823449440 ∧ subtotal demand 6 = 30663625 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum10 : subtotal capacity 10 = 6832465181388 ∧ subtotal demand 10 = 25821465 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum13 : subtotal capacity 13 = 5647638850770 ∧ subtotal demand 13 = 22217894 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum16 : subtotal capacity 16 = 4551396373410 ∧ subtotal demand 16 = 18655345 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum23 : subtotal capacity 23 = 2402389113288 ∧ subtotal demand 23 = 10868872 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum27 : subtotal capacity 27 = 1461367420380 ∧ subtotal demand 27 = 7011342 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum28 : subtotal capacity 28 = 1261318668330 ∧ subtotal demand 28 = 6143872 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum34 : subtotal capacity 34 = 0 ∧ subtotal demand 34 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum35 : subtotal capacity 35 = 0 ∧ subtotal demand 35 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum36 : subtotal capacity 36 = 0 ∧ subtotal demand 36 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum37 : subtotal capacity 37 = 0 ∧ subtotal demand 37 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum38 : subtotal capacity 38 = 0 ∧ subtotal demand 38 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum39 : subtotal capacity 39 = 0 ∧ subtotal demand 39 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum40 : subtotal capacity 40 = 0 ∧ subtotal demand 40 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 10393366656468 ∧ subtotal demand 2 = 35539961 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum5 : subtotal capacity 5 = 8992703017338 ∧ subtotal demand 5 = 31879270 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum9 : subtotal capacity 9 = 7246371864534 ∧ subtotal demand 9 = 27028710 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum14 : subtotal capacity 14 = 5272176119064 ∧ subtotal demand 14 = 21024745 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum17 : subtotal capacity 17 = 4206388242798 ∧ subtotal demand 17 = 17481126 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum22 : subtotal capacity 22 = 2671938899868 ∧ subtotal demand 22 = 11916052 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum26 : subtotal capacity 26 = 1677065811630 ∧ subtotal demand 26 = 7927410 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum29 : subtotal capacity 29 = 1073618408034 ∧ subtotal demand 29 = 5310573 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum32 : subtotal capacity 32 = 600429848460 ∧ subtotal demand 32 = 3120018 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed
end
end

section UnitJointValuesD
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 9918129062520 ∧ subtotal demand 3 = 34317134 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum4 : subtotal capacity 4 = 9451189702254 ∧ subtotal demand 4 = 33097025 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum8 : subtotal capacity 8 = 7669503431370 ∧ subtotal demand 8 = 28238289 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum15 : subtotal capacity 15 = 4906710479388 ∧ subtotal demand 15 = 19836910 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum19 : subtotal capacity 19 = 3554617080804 ∧ subtotal demand 19 = 15191203 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum20 : subtotal capacity 20 = 3248222607180 ∧ subtotal demand 20 = 14079317 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum24 : subtotal capacity 24 = 2147746819890 ∧ subtotal demand 24 = 9858805 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum31 : subtotal capacity 31 = 742979536740 ∧ subtotal demand 31 = 3795025 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed
end
end UnitJointValuesD

section UnitJointTable
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (11368118778738,37995825),
  (10876748042430,36765990),
  (10393366656468,35539961),
  (9918129062520,34317134),
  (9451189702254,33097025),
  (8992703017338,31879270),
  (8542823449440,30663625),
  (8101705440228,29449966),
  (7669503431370,28238289),
  (7246371864534,27028710),
  (6832465181388,25821465),
  (6427937823600,24616910),
  (6032944232838,23415521),
  (5647638850770,22217894),
  (5272176119064,21024745),
  (4906710479388,19836910),
  (4551396373410,18655345),
  (4206388242798,17481126),
  (3875180346870,16330922),
  (3554617080804,15191203),
  (3248222607180,14079317),
  (2952811814220,12981585),
  (2671938899868,11916052),
  (2402389113288,10868872),
  (2147746819890,9858805),
  (1904767497678,8871820),
  (1677065811630,7927410),
  (1461367420380,7011342),
  (1261318668330,6143872),
  (1073618408034,5310573),
  (901947726720,4532502),
  (742979536740,3795025),
  (600429848460,3120018),
  (470945501928,2492622),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<41) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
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
  · exact sum30
  · exact sum31
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35
  · exact sum36
  · exact sum37
  · exact sum38
  · exact sum39
  · exact sum40

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<41 → subtotal g i = data i) :
    rows 120 33 g = loop data 41 := by
  unfold rows
  rw [show 120/3+1=41 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+12578506852) :
    a = 262144*b+12578506852 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132102 (204*178315) = 262144 * bill 204 + 12578506852 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132102 by decide) (204*178315)).symm.trans hc
  have hb := (fee_rows 204).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 204 275 120 33 132102 (204*178315),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Pine71.Contact.JointSeed
end
end UnitJointTable

section UnitFourthRight
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 277. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 277-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 185 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 185 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 221 92 25).filter
  (fun x => x 2 + x 3 ≤ 40 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 221 ∧ ord x ≤ 92 ∧
    x 3 ≤ 25 ∧ x 2 + x 3 ≤ 40 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 92 25 40 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 92 → d ≤ 25 → c+d ≤ 40 →
      h < Tickets.Joint.fee 92 25 40 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 185 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 221 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 221 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 92 25 40 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 221) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 221 92 25 d n := by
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

end Pine71.Contact.JointSeed.FourthRight
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 92-(b+2*c+3*d)
  let f := 40-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (186-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (186-(b+c+d)),Tickets.Joint.fee 92 25 40 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Pine71.Contact.JointSeed.FourthRight
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 185 the edge n + b + c + d = 277 cuts each row once. -/
def tailLen (g : ℕ) := min (221-185) (92-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 40 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 92 →
      row b c d = ∑ i ∈ range (186-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 92 25 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 40
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 186-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 221+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 221+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (186-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 92 25 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 92-(b+2*c+3*d)
  let f := 40-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 277 (92-g) r f u -
    reverseRamp (m+2*g) 277 (92-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 92) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (186-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 92-(b+2*c+3*d)
  let f := 40-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 277 (92-g) r f u - reverseRamp (m+2*g) 277 (92-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 92-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 92 := by unfold g;omega
  let i := 92-g-1-j
  let a := 186-g+j
  have he : a+b+c+d=186+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(186+j)-277 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(186+j)-277) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (25-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(277+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 92 25 40 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(186+j)-277)+i=277 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (25-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 92 25 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 92 25 40 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 25 then
    loop (fun c => loop (fun b => g b c d) (92-3*d-2*c+1)) ((92-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (165*178315-132102))
def demand (m : ℕ) := clipped (rowBill m)

theorem costJ_eq (m d : ℕ) : JointSeed.costJ 92 25 40 185 221 277 m d = subtotal (demand m) d := by
  unfold JointSeed.costJ subtotal
  by_cases hd : d ≤ 25
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [JointSeed.lnJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
    have hlc : ∀ (f g : ℕ → ℕ), (∀ i, f i = g i) → ∀ n, loop f n = loop g n := by
      intro f g h n; induction n with | zero => rfl | succ n ih => rw [loop, loop, ih, h]
    have hlz : ∀ n, loop (fun _ => 0) n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [loop, ih]
    refine hlc _ _ (fun c => ?_) _
    by_cases hc : c + d ≤ 40
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 40 from hc))]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
      refine hlc _ _ (fun b => ?_) _
      unfold JointSeed.billRowJ demand clipped rowBill baseFee edgeFee tailLen
      rw [if_pos hc]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.limJ_eq, JointSeed.firstJ_eq, JointSeed.backJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 40 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]; symm
      exact (hlc _ _ (fun b => by unfold demand clipped; rw [if_neg hc]) _).trans (hlz _)
  · have hdb : ¬ (Nat.ble d 25 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]

theorem capJ_eq (d : ℕ) : JointSeed.capJ 92 25 40 185 221 132102 (165*178315-132102) d = subtotal capacity d := by
  unfold JointSeed.capJ subtotal
  by_cases hd : d ≤ 25
  · rw [if_pos (Nat.ble_eq.mpr hd), if_pos hd]
    simp only [JointSeed.lnJ_eq, JointSeed.loopJ_eq, Nat.zero_add]
    have hlc : ∀ (f g : ℕ → ℕ), (∀ i, f i = g i) → ∀ n, loop f n = loop g n := by
      intro f g h n; induction n with | zero => rfl | succ n ih => rw [loop, loop, ih, h]
    have hlz : ∀ n, loop (fun _ => 0) n = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [loop, ih]
    refine hlc _ _ (fun c => ?_) _
    by_cases hc : c + d ≤ 40
    · rw [if_pos (Nat.ble_eq.mpr (show Nat.add c d ≤ 40 from hc))]
      refine hlc _ _ (fun b => ?_) _
      unfold JointSeed.capRowJ capacity clipped rowArea tailLen
      rw [if_pos hc]
      simp only [JointSeed.lnJ_eq, JointSeed.leastJ_eq, JointSeed.lineJ_eq]; rfl
    · have hcb : ¬ (Nat.ble (Nat.add c d) 40 = true) := by rw [Nat.ble_eq]; exact hc
      rw [if_neg hcb]; symm
      exact (hlc _ _ (fun b => by unfold capacity clipped; rw [if_neg hc]) _).trans (hlz _)
  · have hdb : ¬ (Nat.ble d 25 = true) := by rw [Nat.ble_eq]; exact hd
    rw [if_neg hdb, if_neg hd]


end Pine71.Contact.JointSeed.FourthRight
end
end JointRows
end UnitFourthRight
end

section
section UnitBevelBank
-- BriefSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.BriefTrim
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 1138) (hj : j < y) :
    (∑ s ∈ range (1642-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 1138) (hr : 1349 ≤ r) (hr' : r ≤ 1996) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) := if i < 185 then 1138 else if i < 395 then 932 else 684

theorem notch_hi (i : ℕ) : notch i ≤ 1138 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((1349+i:ℕ):ℤ) j

theorem credit : 16*8812806547418 ≤ ∑ i ∈ range 647,gainRow i := by
  rw [show 647=185+(210+252) by decide,sum_range_add,sum_range_add]
  have h₀ := total_sum 1349 1138 185
  have h₁ := total_sum 1534 932 210
  have h₂ := total_sum 1744 684 252
  have g₀ : ∑ i ∈ range 185, gainRow i =
      ∑ i ∈ range 185, ∑ j ∈ range 1138, income 1138 ((1349+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch i = 1138 := ite_eq_left (mem_range.mp hi)
    rw [gainRow,hh]
    rfl
  have g₁ : ∑ i ∈ range 210, gainRow (185+i) =
      ∑ i ∈ range 210, ∑ j ∈ range 932, income 932 ((1534+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (185+i) = 932 := by
      rw [mem_range] at hi
      unfold notch
      split_ifs <;> omega
    rw [gainRow,hh,show 1349+(185+i)=1534+i by omega]
    rfl
  have g₂ : ∑ i ∈ range 252, gainRow (185+(210+i)) =
      ∑ i ∈ range 252, ∑ j ∈ range 684, income 684 ((1744+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (185+(210+i)) = 684 := by unfold notch;split_ifs <;> omega
    rw [gainRow,hh,show 1349+(185+(210+i))=1744+i by omega]
    rfl
  rw [g₀,g₁,g₂]
  have ht : 72*(16*8812806547418:ℤ) ≤
      allIncome 1138 1349 185 + allIncome 932 1534 210 + allIncome 684 1744 252 := by
    decide +kernel
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  norm_num only [Nat.cast_ofNat] at h₀ h₁ h₂
  rw [mul_add,mul_add,h₀,h₁,h₂,← add_assoc]
  exact ht

theorem total_bound :
    (8812806547418:ℤ) ≤
      ∑ i ∈ range 647, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 647) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=1349+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Pine71.Contact.BriefTrim
end
end UnitBevelBank

section UnitBevelActual
-- BriefCost

set_option autoImplicit false

section BriefCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.BriefTrim
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 7619 3284 3284
def headroom (n g : ℕ) := n ≤ 6972 ∨ g ≤ 3284-notch (7619-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 3284 3284 5684 x
def newFee (x : Shape) :=
  if x.degree ≤ 6972 then old x else
  max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 5684-(x 0+3*(3284-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 647).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (1642-j)

def point (i j d s : ℕ) : Shape :=
  vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 647 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (1642-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 647) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (point i j d s).degree = 7619-i ∧ ord (point i j d s)=3284-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=3284-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 4335-i+s+j+(3284-s-2*j+d)+(j-2*d)+d=7619-i ∧
    3284-s-2*j+d+2*(j-2*d)+3*d=3284-s ∧
    3284-s-2*j+d+(j-2*d)+d=3284-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨7619-(7619-i),j-2*d+2*d,d,3284-(3284-s)⟩ : Tag) = _
  rw [show 7619-(7619-i)=i by omega,show j-2*d+2*d=j by omega,
    show 3284-(3284-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 3284
  omega

theorem covered (hx : x ∈ allBox) (ht : 6972 < x.degree)
    (hj : x 2+2*x 3 < notch (7619-x.degree)) (hs : 3284-ord x < 1642-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (7619-x.degree)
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
  have hw := (entry.mp (show x ∈ entries 7619 3284 3284 by rwa [allBox] at hx)).2.1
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
    have hn := notch_hi (7619-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (7619-x.degree)
    · have hs : 1642-(x 2+2*x 3) ≤ 3284-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 647) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=4335-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 7619-(7619-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬7619-i ≤ 6972)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (8812806547418:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 647, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (1642-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    8812806547418 + ∑ x ∈ kept, newFee x ≤ cost 7619 3284 3284 5684 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 7619 3284 3284 5684 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Pine71.Contact.BriefTrim
end
end BriefCost

section BriefBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.BriefTrim
open Pine71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 6972 then 0 else n-(3284-notch (7619-n))
def tiles := kept

theorem tile : x ∈ tiles ↔ x.degree ≤ 7619 ∧ ord x ≤ 3284 ∧
    x 3 ≤ 3284 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 3284 3284 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 3284 → d ≤ 3284 →
      h < Tickets.fee 3284 3284 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 6972 ∨ i = q-(3284-notch (7619-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 7619 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 7619 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 3284 3284 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 7619) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 7619-(a+b+c+d) ≤ 7619-(i+b+c+d) by omega)) 3284)))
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

theorem collect_physical : collect k d n ≤ physical k 7619 3284 3284 d n := by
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
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 7619 3284 3284 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 7619 3284 3284 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)


/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 5684 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega

theorem saving : bill 5684 + 8812806547418 ≤ cost 7619 3284 3284 5684 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 7619 3284 3284 d n + 3*columns 7434 1137 1137 d n +
      3*columns 7224 931 931 d n +
      3*columns 6972 683 683 d n +
      Fintype.card ι * 8812806547418 ≤
    3*columns 7619 1137 1137 d n +
      3*columns 7434 931 931 d n +
      3*columns 7224 683 683 d n +
      Fintype.card ι * cost 7619 3284 3284 5684 +
      finrank k (vault pin msg 5684 7619 3284 3284 d n) := by
  have he := estimate pin msg 5684 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 3284 ≤ 7434) (by decide : 7434 ≤ 7619)
    (by decide : 2146+1137+1=3284) d n
  have hl1 := lost_bound (by decide : 3284 ≤ 7224) (by decide : 7224 ≤ 7434)
    (by decide : 2352+931+1=3284) d n
  have hl2 := lost_bound (by decide : 3284 ≤ 6972) (by decide : 6972 ≤ 7224)
    (by decide : 2600+683+1=3284) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 7619 3284 3284 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 7619 3284 7434 2146 ∪
      skipped 7434 3284 7224 2352 ∪ skipped 7224 3284 6972 2600 := by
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
  have hm := sum_union_le (skipped 7619 3284 7434 2146 ∪ skipped 7434 3284 7224 2352)
    (skipped 7224 3284 6972 2600) (fun x => n-d*x.degree)
  have hm' := sum_union_le (skipped 7619 3284 7434 2146)
    (skipped 7434 3284 7224 2352) (fun x => n-d*x.degree)
  omega

end Pine71.Contact.BriefTrim
end
end BriefBridge

section BriefTable
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
namespace Pine71.Contact.BriefTrim
open Pine71.Biv

theorem brief_178382 :
    3*columns 7619 1137 1137 132102 (5684*178315) +
      3*columns 7434 931 931 132102 (5684*178315) +
      3*columns 7224 683 683 132102 (5684*178315) +
        262144*cost 7619 3284 3284 5684 + 13766672592932805280 ≤
    columns 7619 3284 3284 132102 (5684*178315) +
        3*columns 7434 1137 1137 132102 (5684*178315) +
      3*columns 7224 931 931 132102 (5684*178315) +
      3*columns 6972 683 683 132102 (5684*178315) +
        262144*8812806547418 := by
  rewrite [primary_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel

theorem brief_178373 :
    3*columns 7619 1137 1137 132102 (5684*178315) +
      3*columns 7434 931 931 132102 (5684*178315) +
      3*columns 7224 683 683 132102 (5684*178315) +
        262144*cost 7619 3284 3284 5684 + 13766672592932805280 ≤
    columns 7619 3284 3284 132102 (5684*178315) +
        3*columns 7434 1137 1137 132102 (5684*178315) +
      3*columns 7224 931 931 132102 (5684*178315) +
      3*columns 6972 683 683 132102 (5684*178315) +
        262144*8812806547418 := by
  rewrite [primary_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel
end Pine71.Contact.BriefTrim
end BriefTable

section BriefVault
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
noncomputable section
namespace Pine71.Contact.BriefTrim
open Module

private theorem subtract_common {x y u v p q : ℕ}
    (ha : u+v+p ≤ x+y) (hb : x+y ≤ u+v+q) : p ≤ q :=
  Nat.le_of_add_le_add_left (ha.trans hb)

theorem rank178382 {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    13766672592932805280 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132102 (5684*178315)) := by
  have h := corner_bound pin msg 132102 (5684*178315)
  rw [hc] at h
  exact subtract_common brief_178382 h

theorem rank178373 {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    13766672592932805280 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132102 (5684*178315)) := by
  have h := corner_bound pin msg 132102 (5684*178315)
  rw [hc] at h
  exact subtract_common brief_178373 h
end Pine71.Contact.BriefTrim
end
end BriefVault
end UnitBevelActual

section UnitBentcrop6_15
-- ArcSupply
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSmallSource71 -/
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

def grid (ρ : K →+* k) := fun i => ρ (P1.node i)
def word (ρ : K →+* k) (fam : Family) := fun i => ρ (fam.r i)
def fieldJet (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (z : K) := point E ((fam.g z).map ρ)

theorem grid_inj (ρ : K →+* k) : Function.Injective (grid ρ) :=
  ρ.injective.comp P1.node.injective

variable [CharP k 2130706433]

theorem sample_order {g : ℕ} (hz : z ∈ fam.labels)
    (hp : (fam.g z).natDegree ≤ d) (hg : d+g = 178315)
    (hf : altitude d F + g*j < m*178315) (ha : accepts (grid ρ) (word ρ fam) m F) :
    toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
    (hc.trans hg.symm) ?_ (by rw [hc];exact hf) ha
  intro i hi
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem new_seed (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (hcount : 250150000000000000 = fam.labels.card) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ accepts (grid ρ) (word ρ fam) 204 F := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 33 ≤ 120) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_,hcount⟩,ha⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46213) hz (hdeg hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

end Pine71.Contact
end
end

/- AsterBoundaryRow71 -/
section
/-! The weighted leading coefficient identifies the successive layers of physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {ι : Type} {pin msg : ι → k}

def boundaryRow (k : Type) [Field k] (d n : ℕ) : Form k →ₗ[k] (Shape → k) where
  toFun R x := (R.coeff x).coeff (n-d*x.degree)
  map_add' R S := by
    ext x : 1
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
  map_smul' c R := by
    ext x : 1
    rw [inner_smul,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]

theorem physical_height (hp : F ∈ physical k a w l d (n+1)) (x : Shape) :
    (F.coeff x).natDegree ≤ n-d*x.degree := by
  by_cases hx : x ∈ F.support
  · have := (phys_mem.mp hp _ hx).2
    omega
  rw [notMem_support_iff.mp hx,Polynomial.natDegree_zero]
  exact Nat.zero_le _

theorem boundary_fall (hf : F ∈ vault pin msg m a w l d (n+1))
    (he : boundaryRow k d n F = 0) : F ∈ vault pin msg m a w l d n := by
  obtain ⟨hp,ha⟩ := mem_vault.mp hf
  refine mem_vault.mpr ⟨phys_mem.mpr fun x hx => ?_,ha⟩
  obtain ⟨hb,hh⟩ := phys_mem.mp hp _ hx
  refine ⟨hb,?_⟩
  by_contra he'
  have h₀ : (F.coeff x).coeff (n-d*x.degree) = 0 := congrFun he x
  rw [show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
  exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀

theorem boundary_rank (pin msg : ι → k) (m a w l d n : ℕ) :
    finrank k (vault pin msg m a w l d (n+1)) ≤
      finrank k ((vault pin msg m a w l d (n+1)).map (boundaryRow k d n)) +
      finrank k (vault pin msg m a w l d n) :=
  cut_dim _ fun _ hf he => boundary_fall hf he

end Pine71.Contact
end
end

/- AsterBoundaryLift71 -/
section
/-! A linear dependence over the fraction field would induce one among the boundary rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {ι : Type} [Fintype ι] {W : ι → Form k}

theorem physical_relation (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i)))
    (p : ι → Polynomial k) (hh : ∑ i,cc (p i)*W i = 0) (i : ι) : p i = 0 := by
  by_contra he
  let S := Finset.univ.filter (fun j => p j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun j => (p j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hj' := (mem_filter.mp hj).2
  have hle (i : ι) : (p i).natDegree ≤ (p j).natDegree := by
    by_cases h : p i = 0
    · rw [h,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply Polynomial.leadingCoeff_ne_zero.mpr hj'
  rw [←Polynomial.coeff_natDegree]
  refine Fintype.linearIndependent_iff.mp hi (fun i => (p i).coeff (p j).natDegree) ?_ j
  ext x : 1
  have hh' := congrArg (fun P : Form k =>
    (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
  rw [Finset.sum_apply]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh'
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (physical_height (hf i) x)]
  rfl

theorem boundary_independent (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i))) :
    LinearIndependent E (fun i => toE (W i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨q,hq,p,hp⟩ := clear_scalar (E:=k) c
  have hh : ∑ j,cc (p j)*W j = 0 := by
    apply base_inj (E:=E)
    rw [map_sum,map_zero]
    have he := congrArg (fun F : MvPolynomial Coord E => ν q • F) hc
    rw [smul_zero,Finset.smul_sum] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
  have he := physical_relation hf hi p hh i
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [he,map_zero]))).resolve_left hq

end Pine71.Contact
end
end

/- AsterVaultLayers71 -/
section
/-! Passing from a physical height step to the rational function span of any larger height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {ι : Type} {pin msg : ι → k}

def strata (E : Type) [Field E] [Algebra (Polynomial k) E] (pin msg : ι → k) (m a w d n : ℕ) :=
  Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
    (vault pin msg m a w w d n : Set (Form k)))

theorem vault_cap (hF : F ∈ vault pin msg m a w w d n) :
    toE F ∈ flat.frame E a w := by
  rw [flat_mem,base_degree,base_index]
  exact full_box.mp (phys_le (mem_vault.mp hF).1)

theorem strata_cap : strata E pin msg m a w d n ≤ flat.frame E a w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_cap hF

instance strata_finite : Module.Finite E (strata E pin msg m a w d n) :=
  Submodule.finiteDimensional_of_le strata_cap

theorem strata_step (hn : n < t) :
    finrank k (vault pin msg m a w w d (n+1)) ≤
      finrank E (strata E pin msg m a w d t) + finrank k (vault pin msg m a w w d n) := by
  refine (boundary_rank ..).trans (Nat.add_le_add_right ?_ _)
  let V := vault pin msg m a w w d (n+1)
  let W := V.map (boundaryRow k d n)
  let B := Module.finBasis k W
  have hm (i : Fin (finrank k W)) :
      ∃ p ∈ V,boundaryRow k d n p = (B i).val := (B i).property
  choose p hp he using hm
  have hi : LinearIndependent k (fun i => boundaryRow k d n (p i)) := by
    simp_rw [he]
    exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hj := boundary_independent (E:=E) (fun i => (mem_vault.mp (hp i)).1) hi
  have hs : Submodule.span E (Set.range fun i => toE (p i)) ≤ strata E pin msg m a w d t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.subset_span ⟨p i,?_,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_vault.mp (hp i)
    obtain ⟨h₃,h₄⟩ := (physical_iff (Nat.succ_pos _)).mp h₁
    exact mem_vault.mpr ⟨(physical_iff ((Nat.zero_le _).trans_lt hn)).mpr
      ⟨h₃,h₄.trans_le hn⟩,h₂⟩
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hj,Fintype.card_fin] at h
  exact h

end Pine71.Contact
end
end

/- AsterSampleStage71 -/
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

def heightAt (m j : ℕ) := m*178315-46213*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132102 (heightAt m j)

theorem short_row (hf : F ∈ physical k 7619 3284 3284 132102 n)
    (hn : n ≤ 5684*178315) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178315+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw

variable [CharP k 2130706433]

theorem vault_order (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132102 (heightAt m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46213) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order hF hdeg hz
  exact hs hR

theorem tier_short (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (j : ℕ) :
    tier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => vault_order hF hdeg hz⟩

end Pine71.Contact
end
end

/- AsterLayerTally71 -/
section
/-! Telescope the physical height filtration and charge each block of heights to its rational span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

theorem tally_step {U : ℕ → ℕ} (h : ∀ i < n,U (i+1) ≤ m+U i) (hj : j ≤ n) :
    U n ≤ U j+(n-j)*m := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    have hh := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
    rw [Nat.succ_sub hle,Nat.succ_mul]
    exact (h n (Nat.lt_succ_self _)).trans (by omega)

theorem tally (U V : ℕ → ℕ) (n g N : ℕ) (h₀ : U 0=0)
    (h : ∀ j,∀ i < n-g*j,U (i+1) ≤ V j + U i) (hl : V N=0) :
    U n ≤ g * ∑ j ∈ range N,V j := by
  have hh (a : ℕ) : U n ≤ U (n-g*a) + g * ∑ j ∈ range a,V j := by
    induction a with
    | zero => simp
    | succ a ih =>
      have he := tally_step (h a)
        (show n-g*(a+1) ≤ n-g*a by rw [Nat.mul_succ];omega)
      have hb : n-g*a-(n-g*(a+1)) ≤ g := by rw [Nat.mul_succ];omega
      rw [sum_range_succ,mul_add g _ (V a)]
      have hm := Nat.mul_le_mul_right (V a) hb
      omega
  have he := tally_step (h N) (Nat.zero_le _)
  rw [hl,h₀,mul_zero,add_zero] at he
  have := hh N
  omega

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433]

theorem tier_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132102 (m*178315)) ≤
      46213*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132102 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178315) 46213 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

end Pine71.Contact
end
end

/- AsterSampleFlow71 -/
section
/-! The ordinary derivatives in the contact argument give the full jet data for the geometric estimates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {δ : Derivation ℤ E E}

theorem point_aligned (hd : NaturalDeriv k δ) (P : Polynomial k) :
    Aligned δ (point E P) 3 := by
  intro i hi
  unfold point
  rw [hd]
  fin_cases i <;> first | rfl | exact (lt_irrefl _ hi).elim

theorem sample_init (ρ : K →+* k) (fam : Family) (z : K) :
    fieldJet E ρ fam z 0 =
      (translate ((lifted E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0 := by
  rw [translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
  rfl

theorem sample_inj (ρ : K →+* k) (fam : Family) :
    Set.InjOn (fun z => fieldJet E ρ fam z 0) (fam.labels : Set K) := by
  intro x hx y hy he
  exact fam.inj hx hy
    (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))

theorem sample_fresh (ρ : K →+* k) (i : I) :
    nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i ≠ 0 := by
  intro he
  exact Polynomial.X_ne_C (ρ (P1.node i))
    (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)

variable [CharP E 2130706433]

theorem sample_char (n : ℕ) (hn : n+1 < 2130706433) : (n+1:E) ≠ 0 := by
  rw [←Nat.cast_add_one]
  exact fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
    ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)

theorem sample_base (ρ : K →+* k) (hd : NaturalDeriv k δ) :
    PhysicalBase k δ ((lifted E).comp ρ) 2130706433 :=
  ⟨⟨ρ,rfl⟩,hd,sample_char,by decide,le_rfl⟩

theorem sample_data (ρ : K →+* k) (hd : NaturalDeriv k δ) (fam : Family) :
    JetData fam ((lifted E).comp ρ) (ν Polynomial.X) δ (fieldJet E ρ fam)
      fam.labels 3 2130706433 :=
  ⟨fun c => hd.constant (ρ c),hd.var,sample_char,sample_fresh ρ,Subset.rfl,
    sample_inj ρ fam,fun z _ => sample_init ρ fam z,fun _ _ => point_aligned hd _⟩

end Pine71.Contact
end
end

end
end UnitBentcrop6_15

section UnitArc034
-- ArcCounting

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterScaleBridge71 -/
section
/-! The only input for the two generic interpolation spaces is the numerical surplus in each box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

structure TwoSurpluses : Prop where
  one : ∀ {K₀ I : Type} [Field K₀] [Fintype I] (pin msg : I → K₀),
    Fintype.card I = 262144 →
      13766672592932805280 ≤ finrank K₀ (vault pin msg 5684 7619 3284 3284 132102 (5684*178315))
  two : 3*columns 144500 22367 22367 132102 (107530*178315) +
      3*columns 140415 17885 17885 132102 (107530*178315) +
      3*columns 135677 12414 12414 132102 (107530*178315) +
        262144*cost 144500 63000 63000 107530 + 36882795867559211072071774 ≤
    columns 144500 63000 63000 132102 (107530*178315) +
        3*columns 140415 22367 22367 132102 (107530*178315) +
      3*columns 135677 17885 17885 132102 (107530*178315) +
      3*columns 129667 12414 12414 132102 (107530*178315) +
        262144*28345171074405416078

theorem step_scalar {r a b n : ℕ} {s : ℚ} (he : 46213*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46213*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46213)
  apply he.trans
  have hx : r ≤ 46213*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem long_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    columns 144500 63000 63000 132102 (107530*178315) +
        3*columns 140415 22367 22367 132102 (107530*178315) +
      3*columns 135677 17885 17885 132102 (107530*178315) +
      3*columns 129667 12414 12414 132102 (107530*178315) +
        262144*28345171074405416078 ≤
      3*columns 144500 22367 22367 132102 (107530*178315) +
      3*columns 140415 17885 17885 132102 (107530*178315) +
      3*columns 135677 12414 12414 132102 (107530*178315) +
        262144*cost 144500 63000 63000 107530 +
        46213*∑ j ∈ range 144500,finrank E (tier E ρ fam 107530 144500 63000 j) := by
  have h := UpperCut.corner_bound (grid ρ) (word ρ fam) 132102 (107530*178315)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132102 n))
    (fun j => finrank E (tier E ρ fam 107530 144500 63000 j)) (107530*178315) 46213 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def long_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) longSum where
  spaces := tier E ρ fam 107530 144500 63000
  proper := fun j _ => tier_stage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := step_scalar (by unfold longSum;norm_num) h.two (long_bill ρ fam hdeg)

def short_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
  spaces := tier E ρ fam 5684 7619 3284
  proper := fun j _ => tier_stage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => tier_short ρ fam hdeg j
  lower := by
    have hr := (h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (tier_bill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46213)
    unfold shortSum
    rw [mul_div_cancel₀ _ (by decide : (46213:ℚ) ≠ 0)]
    exact_mod_cast hr

theorem realized (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132102) :
    Nonempty (Concrete k fam (fieldJet E ρ fam)) := by
  obtain ⟨δ,hd⟩ := natural_exists k E
  obtain ⟨B⟩ := fam.basis
  obtain ⟨rate,hr⟩ := Rate.valid B.range
  exact ⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
    long_supply h ρ fam hdeg⟩,rfl,sample_base ρ hd,⟨inferInstance,ρ,fun _ hz => hdeg hz,rfl⟩,short_supply h ρ fam hdeg⟩⟩

end Pine71.Contact
end
end

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterLineCut71 -/
section
/-! Trim the unbounded formula along the degree axis. The first correction is a triangle. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def wedge (x : ℤ) : ℚ :=
  if 0 ≤ x then (x:ℚ)*(x+1)/2 else 0

theorem line_cut (a b : ℕ) :
    (line a b : ℚ) = ((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1) := by
  by_cases h : b ≤ a
  · rw [line_eq h,wedge,ite_eq_right (by omega),add_zero]
  have h₀ : line a b = line a a := by
    unfold line
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hn
    rw [mem_range] at hi hn
    omega
  rw [h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
  push_cast
  ring

theorem slice_zero (b : ℕ) : slice 0 b = 1 := by
  unfold slice
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    intros;omega
  intro i _ hn
  exact sum_eq_zero fun j _ => by omega

theorem raw_zero (b : ℕ) : raw 1 3 0 b = 1 := by
  unfold raw
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa only [slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
  intro i _ hn
  exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => by omega

def firstCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0

def secondCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0

def stair (x : ℤ) : ℤ := if 0 ≤ x then 144*x*(x+1)*(x+2) else 0

theorem stair_diff (x : ℤ) :
    (stair x : ℚ) - stair (x-1) = 864*wedge x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [stair,wedge,h.not_ge,show ¬1 ≤ x by omega]
  · norm_num [stair,wedge]
  simp only [stair,wedge,ite_eq_left h.le,ite_eq_left (show 0 ≤ x-1 by omega)]
  push_cast
  ring

theorem first_diff (x : ℤ) : firstCut x - firstCut (x-2) = stair x := by
  by_cases h : x < 0
  · simp [firstCut,stair,h.not_ge,show ¬2 ≤ x by omega]
  by_cases h' : x < 2
  · interval_cases x <;> decide
  simp only [firstCut,stair,ite_eq_left (show 0 ≤ x by omega),ite_eq_left (show 0 ≤ x-2 by omega),
    show (x-2)%2=x%2 by omega]
  ring

end Pine71.Census
end
end

/- AsterSliceCut71 -/
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def rail (x : ℤ) := secondCut x - secondCut (x-1)

theorem start_slice (b : ℕ) :
    1 = tri 0 b (b%2:ℕ) + ((stair (b-1):ℚ)-rail (b-2))/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [tri,stair,rail,secondCut]
  have he : ((b:ℤ)-2)%2 = ↑(b%2:ℕ) := by omega
  have he' : ((b:ℤ)-2-1)%2 = 1-↑(b%2:ℕ) := by omega
  simp only [tri,stair,rail,secondCut,ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2-1 by omega),he,he']
  generalize hq : b%2=r
  push_cast
  ring

theorem slice_cut (a b : ℕ) :
    (slice a b:ℚ) = tri a b (b%2:ℕ) +
      ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864 := by
  induction a generalizing b with
  | zero =>
    rw [slice_zero,Nat.cast_one,Nat.cast_zero]
    simpa only [Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
  | succ a ih =>
    by_cases hb : b < 2
    · rw [slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
        ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
      norm_num
    obtain ⟨b,rfl⟩ : ∃ t,b=t+2 := ⟨b-2,by omega⟩
    rw [slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
    rw [show ((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
      show ((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
    unfold tri
    push_cast
    linear_combination -(1/864)*stair_diff ((b:ℤ)-a)

end Pine71.Census
end
end

/- AsterCutBase71 -/
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefD : ℕ → ℤ
  | 0 => 0 | 1 => -22 | 2 => 64 | 3 => -54 | 4 => 32 | _ => 10

def thirdCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0

def extra (a b : ℤ) :=
  firstCut (b-(a+1)) - secondCut (b-2*(a+1)) + thirdCut (b-3*(a+1))

theorem start_raw (b : ℕ) :
    1 = portion 0 b (b%6) + (extra 0 b:ℚ)/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [portion,quartic,coefA,coefB,coefC,
      extra,firstCut,secondCut,thirdCut,coefD]
  have he : ((b:ℤ)-1)%2 = ↑((b%6+1)%2:ℕ) := by omega
  have hf : ((b:ℤ)-2)%2 = ↑((b%6)%2:ℕ) := by omega
  have hg : ((b:ℤ)-3)%3 = ↑((b%6)%3:ℕ) := by omega
  have hh : (((b:ℤ)-3)%6).toNat = (b%6+3)%6 := by omega
  simp only [extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
    ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-3 by omega),he,hf,hg,hh]
  have hb : b%6 < 6 := by omega
  generalize b%6=r at hb ⊢
  interval_cases r <;> norm_num [portion,quartic,coefA,coefB,coefC,coefD] <;> ring

theorem extra_diff (a b : ℤ) :
    extra (a+1) (b+3) - extra a b = stair (b-a+1) - rail (b-2*a-1) := by
  unfold extra rail
  rw [←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
    show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
    show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
  ring

end Pine71.Census
end
end

/- AsterCutCount71 -/
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem raw_cut (a b : ℕ) :
    (raw 1 3 a b:ℚ) = portion a b (b%6) + (extra a b:ℚ)/864 := by
  induction a generalizing b with
  | zero =>
    rw [raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
    exact start_raw b
  | succ a ih =>
    by_cases hb : b ≤ a+1
    · rw [raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
        ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
      norm_num
    by_cases hb' : b < 3
    · obtain rfl : a=0 := by omega
      obtain rfl : b=2 := by omega
      rw [show raw 1 3 (0+1) 2 = 4 by decide]
      norm_num [portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
    obtain ⟨b,rfl⟩ : ∃ t,b=t+3 := ⟨b-3,by omega⟩
    rw [raw_step (by decide),Nat.cast_add,slice_cut,ih,show (b+3)%6=(b%6+3)%6 by omega,
      show (b+3)%2=(b%6+3)%2 by omega]
    rw [show ((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
      show ((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
    have he := congrArg (Int.cast (R := ℚ)) (extra_diff (a:ℤ) b)
    simp only [Int.cast_sub] at he
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [portion_step _ _ _ (by omega)]
    linarith only [he]

end Pine71.Census
end
end

end
end UnitArc034

section UnitArc031
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterNewton71 -/
section
/-! Sum any sequence with vanishing fifth differences from just five samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def Fourth (n : ℕ) (f : ℕ → ℤ) :=
  ∀ i : ℕ, i+5 < n → f (i+5)+10*f (i+3)+5*f (i+1) =
      f i + 5*f (i+4)+10*f (i+2)

def interp (a b c d e p q r s t : ℤ) : ℤ :=
  a*p + b*(q-p) + c*(r-2*q+p) + d*(s-3*r+3*q-p) + e*(t-4*s+6*r-4*q+p)

def mid (n : ℕ) (f : ℕ → ℤ) :=
  interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)

theorem mid_succ {f : ℕ → ℤ} (h : Fourth (n+1) f) :
    mid (n+1) f = mid n (fun i => f (i+1))+f 0 := by
  have he : (n.choose 5:ℤ) * (f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2)) = 0 := by
    by_cases hn : 5 ≤ n
    · rw [h 0 (by omega),sub_self,mul_zero]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  unfold mid interp
  simp only [show ∀ i, (n+1).choose (i+1) = n.choose i + n.choose (i+1) from
    fun i => Nat.choose_succ_succ' n i, Nat.choose_one_right]
  push_cast
  linear_combination -he

theorem mid_eq {f : ℕ → ℤ} (h : Fourth n f) :
    mid n f = ∑ i ∈ range n,f i := by
  induction n generalizing f with
  | zero => simp [mid,interp]
  | succ n ih =>
    rw [mid_succ h,sum_range_succ',ih]
    intro i hi
    simpa only [Nat.add_right_comm _ 1] using h (i+1) (by omega)

end Pine71.Census
end
end

/- AsterSeries71 -/
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

abbrev PairN := ℕ × ℕ
def amt (x : PairN) : ℤ := (x.1:ℤ)-x.2
def flipN (x : PairN) : PairN := (x.2,x.1)
def plusN (x y : PairN) : PairN := (x.1+y.1,x.2+y.2)
def timesN (x y : PairN) : PairN := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN (f : ℕ → PairN) : ℕ → PairN
  | 0 => (0,0)
  | n+1 => plusN (totalN f n) (f n)

theorem amt_flip (x : PairN) : amt (flipN x) = -amt x := by
  unfold amt flipN;dsimp only;ring

theorem amt_plus (x y : PairN) : amt (plusN x y) = amt x+amt y := by
  unfold amt plusN;dsimp only;push_cast;ring

theorem amt_times (x y : PairN) : amt (timesN x y) = amt x*amt y := by
  unfold amt timesN;dsimp only;push_cast;ring

theorem amt_total (f : ℕ → PairN) (n : ℕ) :
    amt (totalN f n) = ∑ i ∈ range n,amt (f i) := by
  induction n with
  | zero => simp [totalN,amt]
  | succ n ih => rw [totalN,amt_plus,ih,sum_range_succ]

def bin (n k : ℕ) := n.descFactorial k / k.factorial

def series (n : ℕ) (f : ℕ → PairN) : PairN :=
  if n=0 then (0,0) else
  let b := bin n 2
  let c := bin n 3
  let d := bin n 4
  let e := bin n 5
  plusN (timesN (n+c+e,b+d) (f 0))
    (plusN (timesN (b+3*d,2*c+4*e) (f 1))
      (plusN (timesN (c+6*e,3*d) (f 2))
        (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))

theorem amt_series {f : ℕ → PairN} (h : Fourth n (fun i => amt (f i))) :
    amt (series n f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [series,amt]
  rw [series,ite_eq_right hn,←mid_eq h]
  simp only [amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
  unfold amt
  push_cast
  ring

end Pine71.Census
end
end

/- AsterLane71 -/
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def lane (n m r : ℕ) := (n+m-1-r)/m

theorem lane_lt (hm : 0 < m) : j < lane n m r ↔ r+m*j < n := by
  change j+1 ≤ (n+m-1-r)/m ↔ _
  rw [Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
  omega

theorem by_lane {M : Type} [AddCommMonoid M] (hm : 0 < m) (f : ℕ → M) (n : ℕ) :
    ∑ r ∈ range m,∑ j ∈ range (lane n m r),f (r+m*j) = ∑ i ∈ range n, f i := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => x.1 + m*x.2) (fun i _ => ⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
  · intro i hi
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
      ((lane_lt hm).mpr (by rw [Nat.mod_add_div];exact mem_range.mp hi))⟩
  · rintro ⟨r,j⟩ hx
    have hr : r < m := mem_range.mp (mem_sigma.mp hx).1
    dsimp only
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hr,zero_add]
  · exact fun i _ => Nat.mod_add_div i m
  exact fun _ _ => rfl

def grouped (n m : ℕ) (f : ℕ → PairN) :=
  if n=0 then (0,0) else
    totalN (fun r => series (lane n m r) (fun i => f (r+m*i))) m

theorem amt_grouped {f : ℕ → PairN} (hm : 0 < m)
    (h : ∀ r : ℕ, r < m → Fourth (lane n m r) (fun i => amt (f (r+m*i)))) :
    amt (grouped n m f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [grouped,amt]
  rw [grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i => amt (f i)) n]
  exact sum_congr rfl fun r hr => amt_series (h r (mem_range.mp hr))

end Pine71.Census
end
end

/- AsterCutPair71 -/
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefPlus : ℕ → ℕ
  | 0 => 54 | 1 => 32 | 2 => 118 | 3 => 0 | 4 => 86 | _ => 64

theorem plus_eq (r : ℕ) : (coefPlus r:ℤ)-54 = coefD r := by
  by_cases hr : r < 5
  · interval_cases r <;> decide
  obtain ⟨r,rfl⟩ : ∃ i,r=i+5 := ⟨r-5,by omega⟩
  rfl

def adjOne (x : ℕ) : PairN :=
  (18*x*(x+2)^2*(x+4)+54*(x%2),0)

def adjTwo (x : ℕ) : PairN :=
  (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)

def adjThree (x : ℕ) : PairN :=
  (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)

theorem amt_one (x : ℕ) :
    amt (adjOne x) = 18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ) := by
  simp only [adjOne,amt];push_cast;ring

theorem amt_two (x : ℕ) :
    amt (adjTwo x) = 9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x) := by
  simp only [adjTwo,amt];push_cast;ring

theorem amt_three (x : ℕ) :
    amt (adjThree x) = 2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6) := by
  simp only [adjThree,amt,←plus_eq];push_cast;ring

def adjust (f : ℕ → PairN) (x y : ℕ) : PairN :=
  if y ≤ x then f (x-y) else (0,0)

theorem adjust_eq {F : ℤ → ℤ} {f : ℕ → PairN} (ht : ∀ x : ℕ,amt (f x) = F x)
    (hn : ∀ x : ℤ, x < 0 → F x = 0) (x y : ℕ) :
    amt (adjust f x y) = F ((x:ℤ)-y) := by
  unfold adjust
  split
  · rw [ht,Nat.cast_sub (by assumption)]
  rw [hn _ (by omega)]
  rfl

theorem adj_one : ∀ x : ℕ,amt (adjOne x) = firstCut x := by
  intro x
  rw [amt_one,firstCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_two : ∀ x : ℕ,amt (adjTwo x) = secondCut x := by
  intro x
  rw [amt_two,secondCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_three : ∀ x : ℕ,amt (adjThree x) = thirdCut x := by
  intro x
  rw [amt_three,thirdCut,ite_eq_left (by omega)]
  push_cast
  rw [show ((x:ℤ)%6).toNat = x%6 by omega]

end Pine71.Census
end
end

/- AsterRubric71 -/
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def gradeA : ℕ → ℕ
  | 0 => 864 | 1 => 660 | 2 => 672 | 3 => 756 | 4 => 768 | _ => 564

def gradeB : ℕ → ℕ
  | 0 => 360 | 1 => 446 | 2 => 424 | 3 => 414 | 4 => 392 | _ => 478

def gradeC : ℕ → ℕ
  | 0 => 864 | 1 => 655 | 2 => 608 | 3 => 783 | 4 => 736 | _ => 527

def sourceN (a b : ℕ) : PairN :=
  let r := b%6
  (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)

def rubric (a b : ℕ) : PairN :=
  plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
    (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))

theorem amt_source (a b : ℕ) :
    amt (sourceN a b) =
      a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6)) + b*gradeB (b%6)+gradeC (b%6)
      -(11*b^4+94*b^3+132*b^2) := by
  simp only [amt,sourceN]
  push_cast
  ring

theorem grade_eq (hr : r < 6) :
    (gradeA r:ℚ) = coefA r ∧ (gradeB r:ℚ) = coefB r ∧ (gradeC r:ℚ) = coefC r := by
  interval_cases r <;> norm_num [gradeA,gradeB,gradeC,coefA,coefB,coefC]

theorem source_eq (a b : ℕ) :
    (amt (sourceN a b):ℚ) = 864*portion a b (b%6) := by
  obtain ⟨ha,hb,hc⟩ := grade_eq (show b%6 < 6 by omega)
  rw [amt_source]
  unfold portion quartic
  push_cast
  rw [ha,hb,hc]
  ring

theorem amt_rubric (a b : ℕ) : amt (rubric a b) = 864*raw 1 3 a b := by
  simp only [rubric,amt_plus,amt_flip,
    adjust_eq adj_one (fun x hx => by rw [firstCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_two (fun x hx => by rw [secondCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_three (fun x hx => by rw [thirdCut,ite_eq_right hx.not_ge])]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [source_eq,raw_cut,extra]
  push_cast
  ring

end Pine71.Census
end
end

/- AsterFourth71 -/
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem Fourth.transfer {f g : ℕ → ℤ} (h : Fourth n g)
    (he : ∀ i : ℕ,i<n → f i = g i) : Fourth n f := by
  intro i hi
  rw [he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
    he (i+4) (by omega),he (i+2) (by omega)]
  exact h i hi

theorem lane_mod {x : ℕ} {z t : ℤ} (hx : (x:ℤ) = z + m*t) :
    x%m = (z%m).toNat := by
  rw [←Int.toNat_natCast (x%m)]
  simp only [Int.natCast_emod,hx,Int.add_mul_emod_self_left]

def Regular (m : ℕ) (f : ℕ → PairN) :=
  ∀ {n : ℕ} {x : ℕ → ℕ} (z t : ℤ),
    (∀ i : ℕ,i<n → (x i:ℤ) = z+m*(i*t)) → Fourth n (fun i => amt (f (x i)))

theorem reg_one : Regular 2 adjOne := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    18*y*(y+2)^2*(y+4)+54*r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_two : Regular 2 adjTwo := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_three : Regular 6 adjThree := by
  intro n x z t hx
  let r := (z%6).toNat
  let s := (z%3).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+6*(i*t)
    2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  have he : (x i:ℤ) = z+(↑(3:ℕ):ℤ)*(2*(i*t)) := by rw [hx i hi];push_cast;ring
  rw [amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
  rfl

end Pine71.Census
end
end

/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem reg_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+(↑(6:ℕ):ℤ)*(i*t)) :
    Fourth n (fun i => amt (sourceN (x i) (y i))) := by
  let r := (z%6).toNat
  apply Fourth.transfer (g := fun i =>
    let w : ℤ := z+6*(i*t)
    (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
      -(11*w^4+94*w^3+132*w^2))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_source,lane_mod (m:=6) (hy i hi)]
  push_cast
  rw [hx i hi,hy i hi]
  rfl

theorem grouped_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+i*t) :
    amt (grouped n 6 (fun i => sourceN (x i) (y i))) =
      ∑ i ∈ range n,amt (sourceN (x i) (y i)) := by
  apply amt_grouped (by decide)
  intro r _
  apply reg_source (a+r*b) (6*b) (z+r*t) t
  · intro i hi
    rw [hx _ ((lane_lt (by decide)).mp hi)];push_cast;ring
  intro i hi
  rw [hy _ ((lane_lt (by decide)).mp hi)];push_cast;ring

theorem Regular.group {f : ℕ → PairN} {x : ℕ → ℕ} (h : Regular m f) (hm : 0 < m)
    (z t : ℤ) (hx : ∀ i : ℕ,i<n → (x i:ℤ)=z+i*t) :
    amt (grouped n m (fun i => f (x i))) = ∑ i ∈ range n,amt (f (x i)) := by
  apply amt_grouped hm
  intro r _
  apply h (z+r*t) t
  intro i hi
  rw [hx _ ((lane_lt hm).mp hi)];push_cast;ring

end Pine71.Census
end
end

/- AsterWindowBounds71 -/
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def enter (a b p q : ℕ) :=
  if q < p then (b-a+(p-q)-1)/(p-q) else 0

def leave (a b p q n : ℕ) :=
  if p < q then min n ((a+(q-p)-b)/(q-p))
    else if p=q ∧ a<b then 0 else n

theorem clip (a b p q i n : ℕ) :
    enter a b p q ≤ i ∧ i < leave a b p q n ↔ i < n ∧ b+i*q ≤ a+i*p := by
  unfold enter leave
  rcases lt_trichotomy p q with h|rfl|h
  · rw [ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
      Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
      Nat.add_mul,one_mul,Nat.mul_sub]
    have he := Nat.mul_le_mul_left i h.le
    omega
  · split_ifs <;> omega
  rw [ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
    ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
  have he := Nat.mul_le_mul_left i h.le
  omega

theorem sum_interval {M : Type} [AddCommMonoid M] {lo hi : ℕ} {g : ℕ → M}
    (hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n)
    (hz : ∀ i : ℕ,i < n → ¬(lo ≤ i ∧ i < hi) → g i = 0) :
    ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ range n,g j := by
  let s := (range n).filter (fun j => lo ≤ j ∧ j < hi)
  have he : ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ s,g j := by
    refine sum_bij' (fun x _ => lo+x) (fun y _ => y-lo) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_range] at hx
      exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
    · intro y hy
      have := (mem_filter.mp hy).2
      rw [mem_range];omega
    · intros;omega
    intro y hy
    have := (mem_filter.mp hy).2
    omega
  rw [he]
  refine sum_subset (filter_subset _ _) fun i hi hn => hz i (mem_range.mp hi) ?_
  exact fun h => hn (mem_filter.mpr ⟨hi,h⟩)

end Pine71.Census
end
end

/- AsterClipSeries71 -/
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def clipped (f : ℕ → PairN) (m a b p q n : ℕ) : PairN :=
  let lo := enter a b p q
  let hi := leave a b p q n
  grouped (hi-lo) m (fun i => f (a+(lo+i)*p-(b+(lo+i)*q)))

theorem amt_clipped {f : ℕ → PairN} (hf : Regular m f) (hm : 0 < m)
    {x y : ℕ → ℕ} (hxy : ∀ i : ℕ,i < n → x i+(b+i*q)=y i+(a+i*p)) :
    amt (clipped f m a b p q n) = ∑ i ∈ range n,amt (adjust f (x i) (y i)) := by
  let lo := enter a b p q
  let hi := leave a b p q n
  have hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n ∧ b+i*q ≤ a+i*p :=
    fun i h₁ h₂ => (clip a b p q i n).mp ⟨h₁,h₂⟩
  have hz : ∀ i : ℕ,i<n → ¬(lo ≤ i ∧ i < hi) → amt (adjust f (x i) (y i)) = 0 := by
    intro i hn hi
    rw [clip] at hi
    have := hxy i hn
    rw [adjust,ite_eq_right (by omega)]
    rfl
  rw [←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂ => (hc i h₁ h₂).1) hz]
  unfold clipped
  dsimp only
  rw [hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
  · refine sum_congr rfl fun i hi' => ?_
    rw [mem_range] at hi'
    obtain ⟨hn,he⟩ := hc (lo+i) (by omega) (by omega)
    have hh := hxy (lo+i) hn
    rw [adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
  intro i hi'
  obtain ⟨_,he⟩ := hc (lo+i) (by omega) (by omega)
  rw [Nat.cast_sub he]
  push_cast
  ring

end Pine71.Census
end
end

/- AsterProgression71 -/
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def running (a w b u n : ℕ) : PairN :=
  plusN (plusN (grouped n 6 (fun i => sourceN (a-i*b) (w-i*u)))
    (clipped adjOne 2 w (a+1) b u n))
    (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
      (clipped adjThree 6 w (3*(a+1)) (3*b) u n))

theorem amt_running (ha : ∀ i : ℕ,i<n → i*b ≤ a) (hw : ∀ i : ℕ,i<n → i*u ≤ w) :
    amt (running a w b u n) = ∑ i ∈ range n,amt (rubric (a-i*b) (w-i*u)) := by
  have hs := grouped_source (x:=fun i => a-i*b) (y:=fun i => w-i*u) (n:=n)
    a (-(b:ℤ)) w (-(u:ℤ))
    (fun i hi => by rw [Nat.cast_sub (ha i hi)];push_cast;ring)
    (fun i hi => by rw [Nat.cast_sub (hw i hi)];push_cast;ring)
  have hx : ∀ i : ℕ,i<n → w-i*u+(a+1+i*u) = (a-i*b+1)+(w+i*b) := by
    intro i hi
    have := ha i hi
    have := hw i hi
    omega
  have h₁ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => a-i*b+1)
    (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one (by decide) hx
  have hh (t : ℕ) : ∀ i : ℕ,i<n → w-i*u+(t*(a+1)+i*u) = t*(a-i*b+1)+(w+i*(t*b)) := by
    intro i hi
    have he := Nat.sub_add_cancel (hw i hi)
    have hf := congrArg (fun v => t*v) (Nat.sub_add_cancel (ha i hi))
    linarith only [he,hf]
  have h₂ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 2*(a-i*b+1))
    (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two (by decide) (hh 2)
  have h₃ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 3*(a-i*b+1))
    (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three (by decide) (hh 3)
  simp only [running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]

end Pine71.Census
end
end

/- AsterTailCount71 -/
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def debitI (a w c d : ℕ) : PairN :=
  if c ≤ a ∧ d ≤ w then rubric (a-c) (w-d) else (0,0)

theorem debitI_eq (a w c d : ℕ) : amt (debitI a w c d) = 864*debit a w c d := by
  unfold debitI debit
  split
  · rw [amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) (by decide)]
  simp [amt]

def tailI (a w b u n : ℕ) :=
  running (a-b) (w-u) b u (min n (min (a/b) (w/u)))

theorem tailI_eq (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailI a w b u n) =
      864*∑ i ∈ range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ) := by
  let m := min n (min (a/b) (w/u))
  have hc (i : ℕ) : i < m ↔ i<n ∧ (i+1)*b ≤ a ∧ (i+1)*u ≤ w := by
    unfold m
    rw [lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
    rfl
  have ha (i : ℕ) (hi : i<m) : i*b ≤ a-b := by
    have := ((hc i).mp hi).2.1
    rw [Nat.add_mul,one_mul] at this
    omega
  have hw (i : ℕ) (hi : i<m) : i*u ≤ w-u := by
    have := ((hc i).mp hi).2.2
    rw [Nat.add_mul,one_mul] at this
    omega
  change amt (running (a-b) (w-u) b u m) = _
  rw [amt_running ha hw,mul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (show m ≤ n from min_le_left ..)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨_,hg⟩ := (hc i).mp (mem_range.mp hi)
    rw [←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    rw [show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
  intro i hi hn
  rw [mem_range] at hi hn
  rw [hc] at hn
  rw [debit,ite_eq_right (by tauto)]
  simp

end Pine71.Tests
end
end

end
end UnitArc031

section UnitArc032
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterFloorCount71 -/
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

/-- Evaluate a long prefix in residue classes, by the same quartic
formula as for the tail. Keep direct addition on short prefixes. -/
def headI (a w b u z : ℕ) : PairN :=
  if z ≤ 24 then totalN (fun i => debitI a w ((i+1)*b) ((i+1)*u)) z
  else tailI a w b u z

theorem headI_eq (hb : 0 < b) (hu : 0 < u) (a w z : ℕ) :
    amt (headI a w b u z) =
    ∑ i ∈ range z, amt (debitI a w ((i+1)*b) ((i+1)*u)) := by
  unfold headI
  split
  · exact amt_total _ _
  rw [tailI_eq hb hu,mul_sum]
  exact sum_congr rfl (fun _ _ => (debitI_eq ..).symm)

def floorN (a w b u r t z : ℕ) : PairN :=
  plusN (headI a w b u z)
    (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))

def occI (a w b u r t z : ℕ) :=
  let x := floorN a w b u r t z
  (x.1-x.2)/864

theorem roomAt_tail (ha : z*b ≤ a) (hw : z*u ≤ w) (r t i : ℕ) :
    roomAt a w b u r t z (z+i+1) =
      debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)) := by
  rw [roomAt,show z+i+1-z=i+1 by omega,
    show (i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
    show (i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
  unfold debit
  simp only [show z*b+(i+1)*(b+r) ≤ a ↔ (i+1)*(b+r) ≤ a-z*b by omega,
    show z*u+(i+1)*(u+t) ≤ w ↔ (i+1)*(u+t) ≤ w-z*u by omega,
    Nat.sub_add_eq]

theorem floorN_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    amt (floorN a w b u r t z) = 864*occupancy a w b u r t z a := by
  have hz := (Nat.le_mul_of_pos_right z hb).trans ha
  have he : ∀ f : ℕ → ℕ,∑ i ∈ range a,f i = (∑ i ∈ range z,f i)+
      ∑ j ∈ range (a-z),f (z+j) := fun f => by
    rw [←sum_range_add,Nat.add_sub_of_le hz]
  rw [floorN,amt_plus,headI_eq hb hu,tailI_eq (by omega) (by omega),occupancy,he]
  simp only [Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1 ≤ z from hi)]
  simp

theorem occI_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    occI a w b u r t z = occupancy a w b u r t z a := by
  have he := floorN_eq hb hu ha hw r t
  unfold amt at he
  unfold occI
  dsimp only
  omega

end Pine71.Tests
end
end

/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {k : ℕ}

/-- Sum a positive part by telescoping two natural polynomials. The last
argument of each polynomial stays nonnegative, including the zero term. -/
private theorem sum_endpoints (P Q : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hk : 0 < k)
    (z n m : ℕ) (hm : 0 < m)
    (step : ∀ x, P (x+k) + Q x = Q (x+k) + P x + d*x^m) :
    (P (z+k) + Q (z+k-min n (z/k+1)*k) -
        (Q (z+k) + P (z+k-min n (z/k+1)*k))) / d =
      ∑ i ∈ range n,(z-i*k)^m := by
  have total (l : ℕ) (hl : l ≤ z/k+1) :
      P (z+k) + Q (z+k-l*k) =
        Q (z+k) + P (z+k-l*k) + d*(∑ i ∈ range l,(z-i*k)^m) := by
    induction l with
    | zero => simp [add_comm]
    | succ l ih =>
      have he := ih (by omega)
      have hz : l*k ≤ z := (Nat.le_div_iff_mul_le hk).mp (by omega)
      have hb := step (z-l*k)
      rw [show z+k-l*k=z-l*k+k by omega] at he
      rw [show z+k-(l+1)*k=z-l*k by rw [Nat.add_mul,one_mul]; omega,
          sum_range_succ, Nat.mul_add]
      omega
  have hh := total (min n (z/k+1)) (min_le_right ..)
  rw [hh,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  have hx : z < i*k := by
    rw [← not_le, ← Nat.le_div_iff_mul_le hk]
    omega
  rw [Nat.sub_eq_zero_of_le hx.le, zero_pow hm.ne']

def fourthPos (k x : ℕ) := 6*x^5+10*k^2*x^3
def fourthNeg (k x : ℕ) := 15*k*x^4+k^4*x
def thirdPos (k x : ℕ) := x^4+k^2*x^2
def thirdNeg (k x : ℕ) := 2*k*x^3

def powerI (z k n m : ℕ) :=
  let x := z+k
  let y := x-(n-(n-(z/k+1)))*k
  if m=4 ∧ 0<k then
    (fourthPos k x + fourthNeg k y - (fourthNeg k x + fourthPos k y))/(30*k)
  else if m=3 ∧ 0<k then
    (thirdPos k x + thirdNeg k y - (thirdNeg k x + thirdPos k y))/(4*k)
  else
    let g := series (min n (z/k+1)) (fun i => ((z-i*k)^m,0))
    g.1-g.2

theorem powerI_eq (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    powerI z k n m = ∑ i ∈ range n,(z-i*k)^m := by
  dsimp only [powerI]
  have low (i j : ℕ) : i-(i-j) = min i j := by omega
  rw [low]
  rcases hm with rfl|rfl
  · rw [ite_eq_right (by omega),ite_eq_left (And.intro rfl hk)]
    apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
    intro x
    unfold thirdPos thirdNeg
    ring
  rw [ite_eq_left (And.intro rfl hk)]
  apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
  intro x
  unfold fourthPos fourthNeg
  ring

theorem powerI_score (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    (powerI z k n m:ℚ) = powers z k n m := by
  rw [powerI_eq hk hm,powers,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow]
  by_cases h : i*k ≤ z
  · rw [Nat.cast_sub h,Nat.cast_mul,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
  exact sub_nonpos.mpr (by exact_mod_cast (show z ≤ i*k by omega))

end Pine71.Tests
end
end

/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k : ℕ}

theorem cast_pospart (a b : ℕ) :
    ((a-b:ℕ):ℚ) = max 0 ((a:ℚ)-b) := by
  by_cases he : b ≤ a
  · rw [Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
    max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega)))]

theorem powerI_scale (hk : 0 < k) (hf : 0 < f) (z q n : ℕ) :
    (powerI (z*f-q) (k*f) n 4:ℚ) =
      powers (z-(q:ℚ)/f) k n 4 * (f:ℚ)^4 := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
    zero_mul]
  push_cast
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
  congr 2
  ring

def normI (h : ℕ) := 24*720*h^2

theorem gross_score (hk : 0 < k) (h z n : ℕ) :
    gross h z k n = (powerI z k n 4:ℚ)/normI h := by
  rw [gross,←powerI_score hk (Or.inr rfl),normI]
  norm_num

theorem gross_shift (hk : 0 < k) (hf : 0 < f) (h z q n : ℕ) :
    gross h (z-(q:ℚ)/(2*f)) k n =
      (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4) := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [gross,powerI_scale hk (show 0<2*f by omega),normI]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (2*(f:ℚ))^4 ≠ 0)]
  norm_num

end Pine71.Tests
end
end

/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k h : ℕ}

def Step (n : ℕ) (x : ℚ) := (n:ℚ) ≤ x ∧ x ≤ (n:ℚ)+1

theorem band_div (a : ℕ) (hb : 0 < b) : Step (a/b) ((a:ℚ)/b) := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ hb']
  have h₁ : a < (a/b+1)*b := by
    by_contra! hn
    have := (Nat.le_div_iff_mul_le hb).mpr hn
    omega
  exact_mod_cast h₁.le

def grossI (h z k n : ℕ) := powerI z k n 4 / normI h

def rawI (h z k f q n : ℕ) :=
  powerI z k n 4*f/(normI h*q)

def centerI (h z k f q n : ℕ) :=
  powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)

theorem normI_pos (hh : 0 < h) : 0 < normI h := by unfold normI; positivity

theorem grossI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    Step (grossI h z k n) (gross h z k n) := by
  rw [grossI,gross_score hk]
  exact band_div _ (normI_pos hh)

theorem rawI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)) := by
  rw [rawI,gross_score hk]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
  simpa only [Nat.cast_mul] using he

theorem centerI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n) := by
  rw [centerI,basic,div_div,show (q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
    gross_shift hk hf]
  have hx := normI_pos hh
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
    (show 0 < normI h*(2*f)^4*q by positivity)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he

end Pine71.Tests
end
end

/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ} {x : ℚ}

def premI (h z k n : ℕ) :=
  (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1

theorem premI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    premium h z k n ≤ premI h z k n := by
  have he := (band_div (z*powerI z k n 3-powerI z k n 4)
    (show 0 < 6*720*k*h^2 by positivity)).2
  rw [premI,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ he
  rw [premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
    cast_pospart,Nat.cast_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)

def budget := 788332775752267071935

theorem budget_lt : (budget:ℚ) < longSum := by norm_num [budget,longSum]

def pay (A a κ d f : ℕ) := (budget-A-a-2)*d/(κ*f)

theorem pay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ budget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f) < longSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : pay A a κ d f*(κ*f) ≤ (budget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (pay A a κ d f:ℚ)*(κ*f) ≤ ((budget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*pay A a κ d f/((d:ℚ)/f) ≤ ((budget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ) = (budget:ℚ) := by
    exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
  linarith only [ha',hx.2,ht',budget_lt]

end Pine71.Tests
end
end

/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q : ℕ} {x y : ℚ}

def premiumOK (b p t q d : ℕ) :=
  p ≤ t ∨ p^2*q ≤ 4*b*t*d

instance : Decidable (premiumOK b p t q d) := by unfold premiumOK;infer_instance

theorem premiumOK.sound (ht : premiumOK b p t q d) (hf : 0 < f)
    (hp : x ≤ p) (hx : 0 ≤ x) (hb : Step b y) :
    x ≤ t ∨ x^2*((q:ℚ)/f) ≤ 4*y*t*((d:ℚ)/f) := by
  rcases ht with ht|ht
  · left;exact hp.trans (by exact_mod_cast ht)
  right
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht' : (p:ℚ)^2*q ≤ 4*(b:ℚ)*t*d := by exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
    (Nat.cast_nonneg q)).trans (ht'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))

def centeredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ budget ∧ premiumOK b (premI h z g n) (pay A b κ d f) q d

instance : Decidable (centeredI A h k c z d f κ n) := by
  unfold centeredI;dsimp only;infer_instance

theorem add_ratio (hf : 0 < f) (c d : ℕ) :
    (((c*f+d:ℕ):ℚ)/f) = c+(d:ℚ)/f := by
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem centeredI.sound (hg : centeredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ longSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)

end Pine71.Tests
end
end

/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q e : ℕ} {x y : ℚ}

theorem surcharge (hx : Step u x) (hy : Step v y)
    (he : d*(u+1) ≤ d*(e*v)+p) :
    d*(x-e*y) ≤ (p:ℚ) := by
  have he' : (d:ℚ)*(u+1) ≤ d*(e*v)+p := by exact_mod_cast he
  have h₁ := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
  have h₂ := mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ (d:ℚ)*e by positivity)
  linarith only [he',h₁,h₂]

def insideI (a h k c z d f n t e : ℕ) :=
  d*(a+1) ≤ d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f

def outsideI (h k c z d f n t e : ℕ) :=
  d*(grossI h z (k+c) n+1) ≤
    d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)

instance : Decidable (insideI a h k c z d f n t e) := by unfold insideI;infer_instance
instance : Decidable (outsideI h k c z d f n t e) := by unfold outsideI;infer_instance

theorem insideI.sound (hg : insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
    (hh : 0 < h) (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
      (t:ℚ)*c*e*((e:ℚ)-1) := by
  have hi := surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
    (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
    (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
  rw [add_ratio hf,add_ratio hf] at hi
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [←mul_div_assoc] using hi

theorem outsideI.sound (hg : outsideI h k c z d f n t e) (hh : 0 < h)
    (hk : 0 < k) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
      (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1) := by
  have hg' := hg
  unfold outsideI at hg'
  have hi := surcharge (grossI_ok hh (show 0<k+c by omega) z n)
    (grossI_ok hh (show 0<k+e*c by omega) z n)
    (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [one_mul] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine hi.trans_eq ?_
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  field_simp

end Pine71.Tests
end
end

/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ}

def splitI (A h k c z d f κ n m l : ℕ) :=
  let b := rawI h z (k+c) f (c*f+d) n
  let t := pay A b κ d f
  0 < c ∧ 2 ≤ m ∧ A+b+2 ≤ budget ∧
    check (fun i => decide (insideI b h k c z d f n t (i+2))) (m-2) = true ∧
    (m ≤ l → outsideI h k c z d f n t m)

instance : Decidable (splitI A h k c z d f κ n m l) := by unfold splitI;dsimp only;infer_instance

theorem splitI.sound (hg : splitI A h k c z d f κ n m l) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hc,hm,ha,hi,ho⟩ := hg
  have hb := rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
  rw [add_ratio hf,Nat.cast_add] at hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  refine (split_bound (by positivity : (0:ℚ)<c) hr (by positivity : (0:ℚ)<h) hm
    (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
    ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
  · intro e he he'
    obtain ⟨i,rfl⟩ : ∃ i,e=i+2 := ⟨e-2,by omega⟩
    exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
  exact fun hm' => (ho hm').sound hh hk hf hm

def validI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j ≤ 2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)

instance : Decidable (validI A h k c z d f κ n l j) := by unfold validI;infer_instance

theorem validI.sound (hg : validI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hh,hk,hd,hf,he⟩ := hg
  split at he
  · exact centeredI.sound he hh hk hd hf l
  exact splitI.sound he hh hk hd hf

end Pine71.Tests
end
end

/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

theorem density_eq (n f : ℕ) : density f n = (↑(720*n:ℕ):ℚ)/f := by
  rw [density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]

theorem marginI (hf : 0 < f) (hq : 0 < q)
    (hh : 117790*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    117790*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have he : 117790*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

theorem horizontalI (hq : 0 < q) (hh : 144503*20*q ≤ p*s) :
    ((144500+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem verticalI (hq : 0 < q) (hh : 63003*q ≤ p*v) :
    ((63000+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

end Pine71.Tests
end
end

/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

variable {L₀ : ℕ}

def gateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117790*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
    validI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (gateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold gateI;dsimp only;infer_instance

theorem gateI.sound (hg : gateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact marginI hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'

end Pine71.Tests
end
end

/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

structure Window where
  lo : ℕ
  hi : ℕ
  left : ℕ
  right : ℕ
  eps : ℕ
  first : ℕ
  last : ℕ

variable {D : Window} {f : ℕ}

def windowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    gateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    gateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (windowI D u r t z n f) := by
  unfold windowI;dsimp only;infer_instance

theorem windowI.sound (h : windowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

/-- If the initial segment already exhausts a box, later
shifts have no effect on its occupancy. -/
theorem occupancy_unshifted {a w b u z : ℕ}
    (h : ¬ (z*b ≤ a ∧ z*u ≤ w)) (r t n : ℕ) :
    occupancy a w b u r t z n = occupancy a w b u 0 0 0 n := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h₁ : i+1 ≤ z
  · simp [roomAt,Nat.sub_eq_zero_of_le h₁]
  have hb := Nat.mul_le_mul_right b (le_of_not_ge h₁)
  have hu := Nat.mul_le_mul_right u (le_of_not_ge h₁)
  have hp : ¬ ((i+1-z)*r+(i+1)*b ≤ a ∧ (i+1-z)*t+(i+1)*u ≤ w) := by omega
  have hq : ¬ ((i+1)*b ≤ a ∧ (i+1)*u ≤ w) := by omega
  unfold roomAt debit
  rw [if_neg hp]
  simp only [Nat.mul_zero,Nat.zero_add,if_neg hq]

private theorem cheapArc032 (l : ℕ) (hi : l*46204 < 13585919402752646752) : l*46213 < 13766672592932805280 := by
  by_contra hn
  have hx := Nat.mul_le_mul_right 46204 (le_of_not_gt hn)
  rw [Nat.mul_right_comm l 46213 46204] at hx
  exact (not_lt_of_ge hx) ((Nat.mul_lt_mul_of_pos_right hi (by decide : 0 < 46213)).trans (by decide))

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46204 < 13585919402752646752

instance : Decidable (light l u r t z) := by unfold light;infer_instance

theorem light.sound (h : light l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum := by
  obtain ⟨hb,hu,hh⟩ := h
  replace hh := cheapArc032 _ hh
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  split at hh
  · rename_i ha
    rw [←occI_eq hb hu ha.1 ha.2,shortSum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · rename_i ha
    rw [occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),shortSum,
        lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh


theorem fee_mono (h : b ≤ v) (u : ℕ) : fee b u b u ≤ fee v u v u := by
  unfold fee mv originRate
  dsimp only
  gcongr

end Pine71.Tests
end
end

/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {D : Window} {foreign : Bool} {L : List Window}

def prize (W : Trial) (foreign : Bool) (u : ℕ) := W.price (if foreign then 2*u else u)

def testI (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) :=
  let n := prize W foreign u
  if foreign = true ∧ D.first=0 then Below D.hi u D.hi u n
  else if foreign = false ∧ light D.lo u W.r W.t W.z then
    windowI D u W.r W.t W.z n (tierFee D.hi u)
  else windowI D u W.r W.t W.z n (117790^2)

instance : Decidable (testI W foreign u D) := by unfold testI;dsimp only;infer_instance

def allowed (W : Trial) (foreign : Bool) (u b : ℕ) :=
  let n := prize W foreign u
  if foreign then discard b u < n ∨ Plain b u W.r W.t W.z n
  else Afford b u W.r W.t W.z n

theorem testI.sound (h : testI W foreign u D)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) : allowed W foreign u b := by
  unfold testI at h
  dsimp only at h
  split at h
  · rename_i hh
    rw [allowed,hh.1]
    left
    exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa [hh.1] using
      (show fee D.hi u D.hi u < 720*prize W foreign u from h)))
  split at h
  · rename_i hh
    rw [hh.1] at h ⊢
    exact Or.inr (Or.inr ⟨hh.2.sound hl,D.hi,hv,by exact h.sound hu hl hv⟩)
  have he : Plain b u W.r W.t W.z (prize W foreign u) := by
    simpa only [Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
  cases foreign
  · exact Or.inr (Or.inl he)
  exact Or.inr he

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ testI W foreign u D) && coverI W foreign u v (D.hi+1) L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b := by
  induction L generalizing l with
  | nil =>
    have := of_decide_eq_true (show decide (v < l) = true from h)
    omega
  | cons D L ih =>
    rw [coverI,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt b D.hi with he|he
    · exact h.1.2.sound hu (h.1.1.trans hl) he
    exact ih h.2 he

end Pine71.Tests
end
end

/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (275-W.r)/2 else 275-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (120 < weightI foreign i+W.t)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanI W foreign (i+1) M

def scanChunk (W : Trial) (foreign : Bool) (stop : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (i=stop)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanChunk W foreign stop (i+1) M

theorem scanJoin {j : ℕ}
    (h : scanChunk W foreign j i L=true) (g : scanI W foreign j M=true) :
    scanI W foreign i (L++M)=true := by
  induction L generalizing i with
  | nil =>
    rw [scanChunk,decide_eq_true_eq] at h
    rwa [List.nil_append,h]
  | cons x xs ih =>
    rw [scanChunk,Bool.and_eq_true] at h
    rw [List.cons_append,scanI,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem scan_ok (h : scanI W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 120)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanI,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanI,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def scans (W : Trial) (L M : List (List Window)) :=
  decide (0 < W.c) && scanI W false 3 L && scanI W true 3 M

theorem verify_trial (hp : trials.all checkProjection = true) (hw : W ∈ trials) (h : scans W L M = true) : W.Checked := by
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,complete_projection hp hw,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pine71.Tests
end
end

end
end UnitArc032

section UnitArc033
set_option autoImplicit false

section Arc033
set_option autoImplicit false
/- AsterSurpluses71 -/
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources : Contact.TwoSurpluses := by
  constructor
  · exact @Contact.BriefTrim.rank178382
  rewrite [reserve_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel

end Pine71.Biv
end
end
end Arc033

section Arc034
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨2085,0,0,0,List.replicate 118 275⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home : List (List Window) := List.replicate 118 []
def far : List (List Window) := [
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
  [⟨11,137,0,0,1,0,0⟩],
  [⟨11,131,0,0,1,0,0⟩,⟨132,137,5240,5440,34619932554,1,1⟩],
  [⟨12,124,0,0,1,0,0⟩,⟨125,137,4960,5440,36076393211,1,1⟩],
  [⟨12,118,0,0,1,0,0⟩,⟨119,137,4720,5440,37562401086,1,1⟩],
  [⟨12,113,0,0,1,0,0⟩,⟨114,137,4520,5440,39078166819,1,1⟩],
  [⟨13,108,0,0,1,0,0⟩,⟨109,137,4320,5440,40623875888,1,1⟩],
  [⟨13,103,0,0,1,0,0⟩,⟨104,137,4120,5440,42199689959,1,1⟩],
  [⟨13,99,0,0,1,0,0⟩,⟨100,137,3960,5440,43805748181,1,1⟩],
  [⟨14,95,0,0,1,0,0⟩,⟨96,137,3800,5440,45442168419,1,1⟩],
  [⟨14,92,0,0,1,0,0⟩,⟨93,137,3680,5440,47109048423,1,1⟩],
  [⟨14,89,0,0,1,0,0⟩,⟨90,137,3560,5440,49242345619,1,1⟩],
  [⟨15,86,0,0,1,0,0⟩,⟨87,137,3440,5440,52519906607,1,1⟩],
  [⟨15,83,0,0,1,0,0⟩,⟨84,137,3320,5440,55999943305,1,1⟩],
  [⟨15,81,0,0,1,0,0⟩,⟨82,137,3240,5440,59328907713,1,1⟩],
  [⟨16,78,0,0,1,0,0⟩,⟨79,137,3120,5440,63224633859,1,1⟩],
  [⟨16,76,0,0,1,0,0⟩,⟨77,137,3040,5440,66927871274,1,1⟩],
  [⟨16,73,0,0,1,0,0⟩,⟨74,137,3003,5440,70309471378,1,1⟩],
  [⟨17,68,0,0,1,0,0⟩,⟨69,137,3069,5440,72563734188,1,1⟩],
  [⟨17,63,0,0,1,0,0⟩,⟨64,137,3135,5440,74854073309,1,1⟩],
  [⟨17,58,0,0,1,0,0⟩,⟨59,137,3201,5440,77180428013,1,1⟩],
  [⟨18,53,0,0,1,0,0⟩,⟨54,137,3267,5440,79542724768,1,1⟩],
  [⟨18,49,0,0,1,0,0⟩,⟨50,137,3333,5440,81940877896,1,1⟩],
  [⟨18,45,0,0,1,0,0⟩,⟨46,131,3399,5200,81323852785,1,1⟩,⟨132,137,5240,5440,71564371435,1,1⟩],
  [⟨19,41,0,0,1,0,0⟩,⟨42,117,3465,4640,76290946342,1,1⟩,⟨118,137,4680,5440,74725749469,1,1⟩],
  [⟨19,37,0,0,1,0,0⟩,⟨38,104,3531,4120,71291956835,1,1⟩,⟨105,137,4160,5440,82317860391,1,1⟩],
  [⟨19,34,0,0,1,0,0⟩,⟨35,94,3597,3720,67510400976,1,1⟩,⟨95,137,3760,5440,89876118392,1,1⟩],
  [⟨20,30,0,0,1,0,0⟩,⟨31,71,3663,3663,63404620359,1,1⟩,⟨72,137,3663,5440,94465715120,1,1⟩],
  [⟨20,27,0,0,1,0,0⟩,⟨28,51,3729,3729,60743831755,1,1⟩,⟨52,129,3729,5120,92231479726,1,1⟩,⟨130,137,5160,5440,82525069679,1,1⟩],
  [⟨20,24,0,0,1,0,0⟩,⟨25,32,3795,3795,58028962106,1,1⟩,⟨33,65,3795,3795,66249752412,1,1⟩,⟨66,137,3795,5440,99722449391,1,1⟩]]
theorem coverage : scans focusOnly home far = true := by decide +kernel
theorem valid : focusOnly.Checked := by
  have h := coverage
  let W := focusOnly
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassfocusOnly

def broad : Trial := ⟨2085,0,0,0,[45, 42, 40, 38, 36, 33, 30, 30, 30, 27]⟩

end Pine71.Tests
end
end Arc034

section TrimTrial
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def limitA (W : Trial) (a : ℕ) := if a=0 then 275-W.r else a
def limitU (W : Trial) (v : ℕ) := if v=0 then 120-W.t else v
def flood (W : Trial) : Trial := ⟨W.c,W.r,W.t,W.z,List.replicate 118 275⟩

structure Trimmed (W : Trial) (a v : ℕ) : Prop where
  globalCheck : (flood W).Checked
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

theorem Trimmed.checked (h : Trimmed W 0 0) : W.Checked := by
  refine ⟨h.globalCheck.rate,h.globalCheck.project,?_,h.globalCheck.foreign⟩
  rintro b u ⟨hu,hb,hr,ht⟩ hl
  exact h.charge b u hu hb (by simp [limitA];omega) (by simp [limitU];omega) hl

def scanHere (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => coverI W false i (limitA W a) (lowerI W false i) L &&
    scanHere W a v (i+1) M

theorem scanHere.sound {M : List (List Window)} (h : scanHere W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [scanHere,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [scanHere,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def trimTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && scanHere W a v 3 M && scanI W true 3 N

theorem trimTest.sound {M N : List (List Window)} (h : trimTest W a v M N = true) :
    Trimmed W a v := by
  simp only [trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb
    change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

end Pine71.Tests
end
end TrimTrial
end UnitArc033

section UnitSlateord10_9
-- ShortSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.ShortCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 1200) (hj : j < y) :
    (∑ s ∈ range (1642-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 1200) (hr : 1349 ≤ r) (hr' : r ≤ 2053) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 63 then 1200 else
  if i < 136 then 1129 else
  if i < 220 then 1048 else
  if i < 317 then 953 else
  if i < 429 then 843 else
  if i < 557 then 714 else 557

theorem notch_hi (i : ℕ) : notch i ≤ 1200 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((1349+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (1349+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*8947782165515 ≤ ∑ i ∈ range 704,gainRow i := by
  have step0 := add_band 0 63 1200 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 63 73 1129 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 136 84 1048 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 220 97 953 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 317 112 843 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 429 128 714 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 557 147 557 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 704 = 557+147 by decide, step6,
      show 557 = 429+128 by decide, step5,
      show 429 = 317+112 by decide, step4,
      show 317 = 220+97 by decide, step3,
      show 220 = 136+84 by decide, step2,
      show 136 = 63+73 by decide, step1,
      show 63 = 0+63 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (8947782165515:ℤ) ≤
      ∑ i ∈ range 704, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 704) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=1349+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Pine71.Contact.ShortCut
end
end UnitSlateord10_9

section UnitBevelReserve
-- MidSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.MidCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23600) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23600) (hr : 26030 ≤ r) (hr' : r ≤ 44000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 1902 then 23528 else
  if i < 3920 then 21537 else
  if i < 6082 then 19413 else
  if i < 8433 then 17119 else
  if i < 11047 then 14593 else
  if i < 14065 then 11721 else 8226

theorem notch_hi (i : ℕ) : notch i ≤ 23600 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((26030+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (26030+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*29405339901726933349 ≤ ∑ i ∈ range 17857,gainRow i := by
  have step0 := add_band 0 1902 23528 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 1902 2018 21537 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 3920 2162 19413 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 6082 2351 17119 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 8433 2614 14593 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 11047 3018 11721 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 14065 3792 8226 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 17857 = 14065+3792 by decide, step6,
      show 14065 = 11047+3018 by decide, step5,
      show 11047 = 8433+2614 by decide, step4,
      show 8433 = 6082+2351 by decide, step3,
      show 6082 = 3920+2162 by decide, step2,
      show 3920 = 1902+2018 by decide, step1,
      show 1902 = 0+1902 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (29405339901726933349:ℤ) ≤
      ∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 17857) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=26030+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Pine71.Contact.MidCut
end
end UnitBevelReserve

section UnitTrialChoice
set_option autoImplicit false
section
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




def priority (b u : ℕ) := if b=3 ∧ u=9 then 1055 else 211*u+b

def ShortPick (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  (∀ G,Atom R G → (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G)) → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)) ∧
  (∀ G,Atom R G → G.totalDegree = H.totalDegree → index G = index H →
    (hits f y G).card ≤ (hits f y H).card)

end Pine71.Raw
end
end
end UnitTrialChoice
end

section
section
set_option autoImplicit false
namespace Pine71.Tests

/-- Each packed interval gives its left boundary, selector pair and precision.
The right boundary is either the left one or the upper grid point. -/
def decodeWindow (lo hi x : ℕ) : Window :=
  let l := Nat.mod x 16384
  ⟨lo,hi,l,if Nat.ble 16384 (Nat.mod x 32768) then l else Nat.mul (Nat.sub hi 1) 40,
    Nat.mod (Nat.shiftRight x 32) 1099511627776,
    Nat.mod (Nat.shiftRight x 15) 2048,Nat.mod (Nat.shiftRight x 26) 64⟩

def decodeIntervals (hi : ℕ) : ℕ → ℕ → ℕ → List Window
  | 0, _, _ => []
  | 1, lo, x => [decodeWindow lo hi x]
  | n+2, lo, x =>
    let b := Nat.mod (Nat.shiftRight x 72) 256
    decodeWindow lo b x :: decodeIntervals hi (n+1) (Nat.add b 1) (Nat.shiftRight x 80)

def decodeWindows (hi : ℕ) (rows : List ℕ) : List (List Window) :=
  rows.map fun x =>
    if Nat.ble x 255 then [⟨x,hi,0,0,1,0,0⟩]
    else decodeIntervals hi (Nat.mod (Nat.shiftRight x 8) 32) (Nat.mod x 256) (Nat.shiftRight x 13)
end Pine71.Tests
end

namespace Pine71.Tests
private def wShapeChunk (q : Nat) : Nat :=
  match Nat.div q 16 with
  | 0 => match Nat.mod q 16 with | 0 => 0x804114610c00000000000080410c210c000000000000804103e10c0000000000008040daa10a0000000000008040d2610a0000000000008040ca2109000000000000804098a1070000000000008040f3610b0000000000008040e2e10a0000000000008040eb210b0000000000008040c1e1090000000000008040a0e1080000000000008040fba10b0000000000008040b9a1090000000000008040a921080000000000008040b16108 | 1 => 0x804077a1060000000000020040114102000000000000801077a106000000000000804166e11000000000000080415ea10f000000000000804156610f00000000000080407fe10600000000000080414e210f000000000000804145e10e00000000000080413da10e0000000000008040882107000000000000804135610e00000000000080412d210d000000000000804124e10d00000000000080411ca10d0000000000008040906107 | 2 => 0x200403de1040000000000008051a8e1120000000000008051902111000000000000805187e11100000000000080512d210d00000000000200404e61040000000000008051b12113000000000000805177611000000000000080416f21100000000000020040462104000000000000801088210700000000000080106f610600000000000080107fe106000000000000805114610c000000000000805124e10d00000000000080511ca10d | 3 => 0x8010906107000000000000beec560114000000000000805135610e0000000000008040672105000000000002004035a10300000000000080514e210f00000000000080515ea10f000000000000805166e1100000000000008051986112000000000000801067210500000000000080510c210c00000000000080517fa1110000000000008051b9611300000000000080516f211000000000000080406f61060000000000008051a0a112 | 4 => 0x801056a1050000000000008051d22114000000000000804177611000000000000280407fe10600000000000080105ee105000000000000805103e10c00000000000200405ee10500000000000380513c410a0000000000020040672105000000000000805145e10e00000000000080513da10e0000000000008051c9e114000000000002004056a1050000000000028040882107000000000000805156610f0000000000008051c1a113 | 5 => 0x80621c61170000000000008051eae115000000000000801098a10700000000000200406f6106000000000003806153410b000000000002804098a1070000000000009f91da61140000000000028040a0e1080000000000008051e2a11500000000000380615ec10b00000000000380616a410c0000000000008051da61140000000000008050f3610b0000000000008050fba10b0000000000028040906107000000000002804077a106 | 6 => 0x804035a1030000000000009f91f321150000000000008010a0e10800000000000080104e61040000000000008050eb210b0000000000009f91eae115000000000000806224a11700000000000280406f6106000000000003806175c10c00000000000080114e210f00000000000080620be11600000000000080621421170000000000009f91e2a11500000000000080404621040000000000028040a92108000000000003805147c10b | 7 => 0x8051e8c10f00000000000080403de104000000000000806203a1160000000000008051f32115000000000000805216c1110000000000008051f4411000000000000080417fa11100000000000080623521180000000000008051ffc11000000000000080402d610300000000000080404e610400000000000080522dc1110000000000028040672105000000000002004025210300000000000080622ce11800000000000080520b4110 | 8 => 0x801145e10e00000000000080522241110000000000009fa1f321150000000000009fa1e2a115000000000003806181410c0000000000008051fb611600000000000400513c410a00000000000080113da10e000000000002004077a106000000000004005147c10b0000000000009fa20be1160000000000009f91fb611600000000000080405ee1050000000000009fa1eae11500000000000200402d61030000000000028040b16108 | 9 => 0xbe9c560120000000000004005153410b0000000000009f9203a116000000000000be9c56011e000000000000804056a1050000000000009fa2142117000000000004805119c1090000000000008010a92108000000000000801046210400000000000080623d6118000000000000be9c56011f0000000000028040b9a1090000000000008051dd410f000000000000801135610e00000000000480510e41090000000000009fa203a116 | 10 => 0x80103de104000000000004005119c1090000000000008051d1c10f000000000003805153410b000000000000801156610f0000000000008061fb61160000000000008050e2e10a000000000003806147c10b000000000004005125410a000000000000be9c56011d00000000000080111ca10d000000000004805102c1090000000000009fa1fb61160000000000009fa1da6114000000000000805239411200000000000280405ee105 | 11 => 0x9f920be116000000000000805244c1120000000000048050f741080000000000008010b9a1090000000000008010b1610800000000000400515ec10b0000000000009fa245a119000000000000801124e10d0000000000008051c6410e0000000000009fb21421170000000000009fa235211800000000000400510e41090000000000009fa23d6118000000000000befc5601140000000000028040c1e10900000000000200407fe106 | 12 => 0x9fa224a1170000000000008041c6410e00000000000080525041120000000000008041a3c10d000000000004805125410a0000000000009fa25621190000000000008041bac10e000000000000be9c56011a0000000000008061f321150000000000009fa21c611700000000000400516a410c0000000000009fa24de119000000000000be9c56011c000000000000805203a116000000000004006181410c0000000000009fa22ce118 | 13 => 0x8051bac10e000000000000801103e10c000000000000804025210300000000000200401ce1020000000000008010fba10b000000000000804181410c0000000000008041902111000000000004805130c10a00000000000080401ce1020000000000009fa25e611a000000000000be9c56011b000000000000804198410d000000000004005130c10a00000000000080112d210d000000000000806245a11900000000000280404e6104 | 14 => 0x4006198410d00000000000080115ea10f000000000000807245a1190000000000008010c1e10900000000000080725621190000000000009f92142117000000000000befc560116000000000000be9c5601210000000000008041af410e00000000000080418cc10d00000000000080723d611800000000000080110c210c000000000003807198410d0000000000009fb21c611700000000000380618cc10d000000000000befc560117 | _ => 0x48050ebc108000000000000804187e1110000000000008010ca210900000000000380515ec10b00000000000080624de1190000000000008041d1c10f0000000000020040882107000000000002804056a105000000000004006175c10c000000000000804175c10c0000000000008061e2a1150000000000038071a3c10d0000000000009fb20be11600000000000080725e611a0000000000028040ca210900000000000400618cc10d
  | 1 => match Nat.mod q 16 with | 0 => 0x28040d2610a0000000000009fb287a11b0000000000009fb27f611b000000000000befc5601150000000000008010eb210b000000000004005102c1090000000000040061a3c10d00000000000080724de11900000000000080416a410c00000000000380718cc10d000000000000801035a1030000000000009fb224a117000000000000807266a11a0000000000020040906107000000000000801166e1100000000000008061eae115 | 1 => 0x8050daa10a000000000000807235211800000000000080415ec10b0000000000038071af410e0000000000009f921c6117000000000000801272c113000000000004005175c10c0000000000009fb22ce11800000000000080525bc1130000000000009fa266a11a000000000003004090610700000000000080520be116000000000000801114610c000000000000be9c56011900000000000200400c61020000000000008010f3610b | 2 => 0x4007198410d000000000002804046210400000000000280403de1040000000000009fb277211b000000000003005147c10b00000000000300513c410a0000000000009fb2a0611c0000000000008010e2e10a000000000000801267411300000000000080419861120000000000008010d2610a0000000000040071af410e0000000000009fb298211c000000000000befc56011800000000000400616a410c0000000000008051af410e | 3 => 0x400718cc10d0000000000040050f74108000000000000801250411200000000000380613c410a0000000000040061af410e0000000000009fb203a1160000000000008061da61140000000000040071a3c10d000000000003806198410d00000000000480515ec10b00000000000200401cc1020000000000009fb2b9211d0000000000009fb2b0e11d0000000000009fb28fe11c0000000000030040a0e1080000000000008010daa10a | 4 => 0x28040daa10a0000000000009fb2a8a11d0000000000030040a9210800000000000400615ec10b0000000000040081c6410e00000000000080125bc1130000000000040061bac10e0000000000009fb235211800000000000080401cc10200000000000480513c410a0000000000008041dd410f0000000000009f9224a1170000000000009fa26ee11a0000000000030040b16108000000000003004098a107000000000000be9c560122 | 5 => 0x2004014a1020000000000008061d221140000000000008051a3c10d00000000000080102d61030000000000040071bac10e000000000002004098a1070000000000030040b9a10900000000000300515ec10b000000000003004088210700000000000080526741130000000000009fa277211b000000000000806256211900000000000080521421170000000000009fb23d611800000000000080722ce1180000000000009fb26ee11a | 6 => 0x300516a410c00000000000080626741130000000000009fb25621190000000000009fb266a11a00000000000300407fe1060000000000040081bac10e00000000000480518cc10d00000000000080123941120000000000009fb245a1190000000000040071c6410e000000000002001035a1030000000000040071d1c10f00000000000300518cc10d000000000003005181410c000000000003005153410b000000000000801244c112 | 7 => 0x8041a0a112000000000004005181410c00000000000200104621040000000000030040c1e1090000000000040071dd410f0000000000038061a3c10d000000000004805153410b000000000003005175c10c0000000000009fa287a11b0000000000009fa27f611b0000000000028040e2e10a000000000000bf0c560114000000000000be9c560118000000000000806272c1130000000000009fb24de119000000000004805147c10b | 8 => 0x4004077a1060000000000038071bac10e00000000000080401141020000000000009f922ce11800000000000380516a410c000000000000807224a11700000000000200103de104000000000003005198410d0000000000038071c6410e0000000000009fb2c1611e000000000000bf0c56011500000000000080625e611a0000000000040050ebc1080000000000009fb1fb6116000000000003004077a106000000000003807181410c | 9 => 0x9fb25e611a000000000005005119c1090000000000028050e2e10a000000000004805181410c000000000004007181410c00000000000080122dc1110000000000008061c9e114000000000000804153410b0000000000040081af410e0000000000028050eb210b0000000000030051dd410f000000000003805130c10a000000000004805175c10c00000000000480516a410c000000000000805272c1130000000000009fc2c9a11e | 10 => 0x30040ca21090000000000009fb2c9a11e0000000000038051ffc1100000000000038051f44110000000000000be9c56011400000000000080521c611700000000000080827f611b0000000000008050d2610a000000000005005102c1090000000000030051a3c10d0000000000040071e8c10f0000000000008041e8c10f0000000000009fa28fe11c0000000000038051dd410f000000000000bf0c56011600000000000080625bc113 | 11 => 0x38051e8c10f0000000000040081a3c10d00000000000200104e61040000000000040081d1c10f0000000000009f92352118000000000004805198410d000000000003805175c10c0000000000008050ca21090000000000009fa298211c0000000000038051d1c10f0000000000048050e0410800000000000400518cc10d0000000000020040a0e10800000000000080727f611b00000000000080726ee11a0000000000030051e8c10f | 12 => 0x80721c6117000000000002004033c1030000000000038071dd410f0000000000048051a3c10d0000000000040061c6410e00000000000080116f2110000000000000808277211b00000000000080826ee11a000000000004006130c10a0000000000040081dd410f0000000000033f0c5601140000000000009fc2b9211d0000000000030040d2610a0000000000030051af410e0000000000040081f441100000000000048061af410e | 13 => 0x805198410d0000000000030051d1c10f0000000000048040d4c1070000000000008041a8e112000000000005005125410a00000000000500510e41090000000000050050f74108000000000000807277211b0000000000009fc2c1611e000000000003805125410a0000000000048061a3c10d000000000004806198410d0000000000038051bac10e00000000000300520b41100000000000008062504112000000000003004119c109 | 14 => 0x2001056a105000000000000bf0c56011c000000000000bf0c56011b0000000000009fb2d1e11e0000000000009fc25e611a0000000000009fc2b0e11d0000000000009fc2a8a11d0000000000030051f441100000000000038061af410e0000000000028040eb210b0000000000009fc2e2611f000000000003004175c10c0000000000040091d1c10f000000000004006153410b0000000000008012224111000000000000806244c112 | _ => 0x9fc23d61180000000000028050f3610b0000000000038051a3c10d0000000000030040daa10a0000000000009fc2eaa11f0000000000009fc2d1e11e0000000000030040eb210b00000000000300416a410c000000000000befc560119000000000004805098a1070000000000038071d1c10f0000000000008061c1a113000000000000bedc5601140000000000038051c6410e0000000000048061bac10e000000000003004181410c
  | 2 => match Nat.mod q 16 with | 0 => 0x4007175c10c000000000000805224a1170000000000040091dd410f000000000004806130c10a000000000000806266a11a0000000000048051af410e00000000000480618cc10d000000000000801177611000000000000080825e611a000000000000bf0c5601190000000000028050d2610a0000000000009fb2da211f000000000004005216c11100000000000400520b41100000000000040051ffc1100000000000040051f44110 | 1 => 0x9fc235211800000000000300622dc111000000000003006216c1110000000000028050ca21090000000000038081bac10e0000000000009fc24de1190000000000028050daa10a000000000000807287a11b00000000000300410e41090000000000038051af410e000000000003805198410d0000000000030050a921080000000000030051ffc1100000000000009fc2da211f000000000000bf0c560117000000000000808287a11b | 2 => 0x28051af410e0000000000030061c6410e000000000002805181410c00000000000280516a410c0000000000030040f7410800000000000400407fe106000000000004008198410d00000000000480509061070000000000008041f44110000000000003805181410c0000000000048061dd410f0000000000009fc26ee11a0000000000030051bac10e0000000000009fa2a0611c000000000000bf0c560118000000000003bf1c560114 | 3 => 0x380522dc1110000000000048040c9410700000000000300415ec10b00000000000480407fe106000000000000801216c1110000000000008041ffc110000000000006005119c10900000000000080117fa111000000000000bf0c56011a00000000000300622241110000000000030051c6410e000000000005005175c10c0000000000050050906107000000000005005088210700000000000080102521030000000000040081e8c10f | 4 => 0x43f3c560114000000000000808266a11a000000000002805198410d000000000002805103e10c0000000000040091f441100000000000040051a3c10d000000000004005198410d0000000000009fc245a1190000000000028051c6410e0000000000028051bac10e0000000000028051a3c10d00000000000280518cc10d0000000000038061bac10e000000000003004102c1090000000000030050b161080000000000028040f3610b | 5 => 0x380520b41100000000000009f923d6118000000000000804147c10b0000000000040091bac10e00000000000080522ce1180000000000040051e8c10f0000000000050050ebc1080000000000038081d1c10f000000000000beec5601160000000000040091e8c10f000000000003804077a106000000000000807214211700000000000380407fe106000000000006005125410a0000000000048061d1c10f0000000000048061c6410e | 6 => 0x38050f3610b00000000000300623941120000000000038081c6410e000000000003805119c1090000000000040091c6410e0000000000029fc1da61140000000000009fc25621190000000000028050fba10b00000000000080728fe11c0000000000009fd2eaa11f0000000000030061e8c10f0000000000030061dd410f0000000000030061d1c10f000000000002805175c10c0000000000030050a0e1080000000000009fc2f2e120 | 7 => 0x43f2c56011b00000000000080413c410a0000000000040051dd410f000000000003005130c10a000000000003005125410a0000000000048050a0e10800000000000200102d61030000000000030061a3c10d0000000000008061b961130000000000043f2c5601140000000000030050d2610a00000000000300406f6106000000000005805130c10a000000000005805125410a0000000000009fc266a11a0000000000009fc22ce118 | 8 => 0x48071ffc1100000000000009fc27f611b000000000000806239411200000000000200105ee1050000000000009fb2e2611f00000000000300620b4110000000000005005181410c000000000003005098a1070000000000008041b121130000000000009fd2e2611f00000000000280515ec10b0000000000009fd2f2e1200000000000030040f3610b0000000000030040e2e10a000000000000804033c103000000000002004061c104 | 9 => 0x4008216c1110000000000048071e8c10f00000000000080825621190000000000040071f4411000000000000380518cc10d00000000000200403f41030000000000040081ffc11000000000000380820b41100000000000038081ffc110000000000005005130c10a0000000000048040e041080000000000031fc1f32115000000000004bf2c5601140000000000030050daa10a000000000004806181410c00000000000480720b4110 | 10 => 0x9fb1f321150000000000040051c6410e0000000000038050eb210b0000000000009fa2a8a11d000000000003006244c1120000000000030061ffc1100000000000030061f4411000000000000500516a410c000000000004005222411100000000000380510e41090000000000009fd2da211f0000000000030061bac10e000000000003005119c1090000000000009fc2fb2120000000000002805114610c000000000003bf2c56011c | 11 => 0x40051d1c10f0000000000031fb1eae115000000000004806175c10c000000000006005130c10a0000000000038071f441100000000000038071e8c10f0000000000030061af410e0000000000020040284102000000000003805102c1090000000000008061b121130000000000009fc287a11b0000000000031fc1fb6116000000000003004198410d0000000000009fc277211b0000000000030062504112000000000002804153410b | 12 => 0x280511ca10d0000000000028040fba10b0000000000038052224111000000000003805216c11100000000000300510c210c0000000000040050906107000000000002004078c10500000000000080828fe11c000000000000804130c10a0000000000009f81da611400000000000200405641040000000000031fb1e2a1150000000000040050e041080000000000031fc2142117000000000004005088210700000000000400820b4110 | 13 => 0x300625bc113000000000003004125410a0000000000038050e2e10a000000000000809287a11b0000000000008050c1e109000000000005005198410d0000000000009fc30361200000000000009fd2d1e11e00000000000380418cc10d0000000000008041b961130000000000040091ffc1100000000000029fc1e2a115000000000002804147c10b00000000000380410e41090000000000030052224111000000000003005216c111 | 14 => 0x2804102c10900000000000380413c410a00000000000480616a410c00000000000680510e410900000000000080626ee11a0000000000038081dd410f0000000000048040882107000000000000beec56011700000000000380922dc111000000000005005098a107000000000003006198410d0000000000038040f741080000000000048051bac10e0000000000009fc2a0611c0000000000031fc203a1160000000000040061d1c10f | _ => 0xbf0c56011d00000000000500518cc10d0000000000030050fba10b000000000003808239411200000000000380822dc111000000000002805153410b000000000002804130c10a0000000000028050c1e1090000000000048081ffc1100000000000038040ca21090000000000008011b12113000000000003bf2c56011d000000000003bf2c56011b0000000000031fc20be1160000000000008052352118000000000003807175c10c
  | 3 => match Nat.mod q 16 with | 0 => 0x9fa2b0e11d0000000000040071ffc110000000000000beec56011500000000000080720be116000000000000804014a10200000000000400408821070000000000009fc28fe11c00000000000480822dc11100000000000600510e41090000000000048061e8c10f000000000003006267411300000000000080622dc1110000000000009fc224a1170000000000008092a0611c00000000000080928fe11c000000000000bf0c56011e | 1 => 0x2804103e10c000000000003805250411200000000000380523941120000000000038041bac10e000000000003005114610c0000000000038040c1e1090000000000038040b9a10900000000000080622241110000000000009f9245a1190000000000038081af410e000000000000808298211c0000000000030050ca2109000000000003004153410b0000000000050040c94107000000000007005130c10a000000000003808216c111 | 2 => 0x8092a8a11d0000000000029fc1eae1150000000000038050a0e1080000000000038050f7410800000000000280400c61020000000000008082a0611c000000000000807298211c00000000000300522dc11100000000000300511ca10d000000000003808244c1120000000000038071ffc11000000000000280413c410a0000000000038061c6410e00000000000300413c410a000000000003804102c10900000000000280512d210d | 3 => 0x80824de11900000000000080120b41100000000000030050b9a109000000000000be9c56011700000000000080420b41100000000000040092394112000000000003805090610700000000000080403f41030000000000048071c6410e0000000000048051c6410e0000000000030050f3610b00000000000280510c210c0000000000048071f44110000000000004807216c11100000000000300418cc10d0000000000040040e04108 | 4 => 0x400a1e8c10f0000000000028040f7410800000000000380626741130000000000030050e2e10a00000000000280410e410900000000000400822dc11100000000000280513c410a000000000004805216c1110000000000030040ebc1080000000000050040d4c1070000000000048071bac10e000000000000806277211b0000000000043f3c56011b0000000000038081e8c10f000000000004009244c1120000000000048071d1c10f | 5 => 0x50071e8c10f0000000000050061d1c10f000000000003805244c1120000000000038040d2610a00000000000480508821070000000000031fb1da61140000000000008011a8e1120000000000008011a0a112000000000000801198611200000000000080119021110000000000009f924de1190000000000009f81e2a1150000000000048071a3c10d0000000000008040284102000000000003806244c1120000000000038062224111 | 6 => 0x500515ec10b0000000000038040b161080000000000038050ebc1080000000000048040a6c1060000000000008041c9e1140000000000008041c1a1130000000000058040d4c1070000000000028051e8c10f0000000000028051d1c10f000000000002804175c10c0000000000020040a921080000000000008082a8a11d0000000000030052394112000000000003005103e10c00000000000380720b4110000000000002804119c109 | 7 => 0x43f4c56011a0000000000031fd21421170000000000031fd20be11600000000000480822241110000000000030041a3c10d0000000000009fd287a11b000000000003006272c11300000000000280415ec10b000000000005bf2c5601140000000000040051af410e00000000000400416a410c0000000000040040ebc108000000000000809298211c000000000000bf0c56011f0000000000043f1c5601140000000000050051a3c10d | 8 => 0x3006181410c00000000000480a1e8c10f000000000005805119c109000000000002805135610e000000000000807203a1160000000000033efc5601140000000000050051bac10e000000000004009222411100000000000300618cc10d00000000000400922dc11100000000000480820b41100000000000038040ebc108000000000003bf2c56011a0000000000048081d1c10f000000000003804181410c0000000000030050eb210b | 9 => 0x4806125410a0000000000048040bdc107000000000006805125410a0000000000031fc21c611700000000000400522dc111000000000003806250411200000000000380623941120000000000043f5c5601190000000000040040d4c107000000000004005098a10700000000000480520b41100000000000031fb1f321150000000000048071af410e000000000007805125410a000000000004006147c10b0000000000030050c1e109 | 10 => 0x28051dd410f0000000000008082b0e11d000000000003005244c1120000000000030041af410e00000000000280401ce1020000000000050071f441100000000000050061c6410e000000000002805124e10d0000000000009fd2fb212000000000000380525bc1130000000000040091af410e0000000000058050a0e1080000000000043f3c56011a0000000000008011b96113000000000000801187e1110000000000009f92562119 | 11 => 0x400622dc1110000000000048051d1c10f0000000000038040d4c1070000000000009fd277211b0000000000009fd25e611a00000000000080518cc10d00000000000280402d6103000000000003807272c1130000000000031fd203a1160000000000050051af410e000000000005005153410b000000000003805103e10c000000000003006175c10c00000000000400a1dd410f0000000000038081a3c10d000000000004809272c113 | 12 => 0x4809267411300000000000480925bc11300000000000400823941120000000000043f5c56011b00000000000380508821070000000000020010252103000000000004809239411200000000000200106f61060000000000009fc298211c0000000000029fb1e2a1150000000000030040672105000000000004808244c1120000000000048061f441100000000000031fc1eae1150000000000043f4c560114000000000003004130c10a | 13 => 0x200404ac1030000000000038050fba10b00000000000400a1f441100000000000031fc224a11700000000000400818cc10d0000000000038092224111000000000002805147c10b0000000000028050a92108000000000004008222411100000000000400625041120000000000038081f44110000000000004807198410d00000000000380923941120000000000008061a8e11200000000000300510e41090000000000048071dd410f | 14 => 0x38041a3c10d000000000003804198410d00000000000400a20b41100000000000030071f441100000000000028050b9a10900000000000480920b41100000000000050061bac10e0000000000038061d1c10f000000000003004147c10b000000000003804130c10a00000000000280410c210c0000000000009fd30361200000000000038041c6410e0000000000030040fba10b00000000000380925041120000000000008092b0e11d | _ => 0x31fd21c61170000000000029fb1da6114000000000003bf1c56011b000000000006805130c10a0000000000009fd2a0611c0000000000031fc245a119000000000004bf1c5601140000000000009fb1eae1150000000000048051f4411000000000000380415ec10b000000000003807267411300000000000300514e210f00000000000280513da10e0000000000009fc30ba121000000000003005145e10e0000000000038041af410e
  | 4 => match Nat.mod q 16 with | 0 => 0x48081bac10e0000000000008061a0a112000000000004004147c10b0000000000043f3c56011c0000000000048091dd410f000000000006805119c109000000000004808216c111000000000004008244c11200000000000400722dc1110000000000053f3c5601140000000000008071fb6116000000000004009216c11100000000000400a1ffc11000000000000200106721050000000000008071c9e114000000000003804175c10c | 1 => 0x9f81eae11500000000000200406d410400000000000400716a410c0000000000031fd23d611800000000000400523941120000000000048051ffc11000000000000400415ec10b0000000000040050a0e1080000000000040091a3c10d000000000003806272c113000000000000befc56011a000000000004006244c1120000000000040062394112000000000003804147c10b0000000000031fb1fb61160000000000050040bdc107 | 2 => 0x28051f441100000000000009fe30361200000000000009fe2fb2120000000000003005272c1130000000000038082224111000000000004809216c1110000000000050071dd410f000000000003806216c11100000000000380620b41100000000000038061ffc110000000000003804125410a0000000000030041bac10e0000000000009fd30ba1210000000000043f2c56011c0000000000028040ebc108000000000004004153410b | 3 => 0x31fd25e611a0000000000031fc23521180000000000048061ffc1100000000000048051dd410f0000000000040051bac10e000000000005805198410d00000000000580518cc10d000000000000befc56011f0000000000030072394112000000000000806198611200000000000300515ea10f000000000003005156610f000000000005005147c10b0000000000038050d4c10700000000000480825bc1130000000000048082504112 | 4 => 0x4006125410a0000000000050050a0e10800000000000300721c61170000000000008071e2a1150000000000008071da61140000000000008071d221140000000000031fe23521180000000000029fc1fb611600000000000480622241110000000000048092504112000000000004808239411200000000000380408821070000000000031fd1fb61160000000000031fc1e2a1150000000000009fd298211c0000000000009fd28fe11c | 5 => 0x31fb203a11600000000000380716a410c0000000000048040b241060000000000048081af410e0000000000008072a0611c0000000000008071f321150000000000048050a921080000000000048081f44110000000000005008222411100000000000500513c410a0000000000009fa2b9211d000000000000808245a11900000000000400720b411000000000000080823d61180000000000050051c6410e00000000000380715ec10b | 6 => 0x380625bc1130000000000031fd22ce1180000000000031fd224a117000000000004005244c1120000000000043f5c5601160000000000048081c6410e00000000000400a250411200000000000380622dc111000000000005805098a1070000000000040040c9410700000000000400507fe10600000000000280401141020000000000031fd2562119008010f0060080400a02030000000000030071dd410f000000000003804098a107 | 7 => 0x4804077a1060000000000038091e8c10f0000000000008041d22114000000000000804125410a0000000000031fd24de1190000000000031fd245a1190000000000009fd25621190000000000009f9266a11a0000000000009f925e611a0000000000028040e041080000000000028040d4c1070000000000048050d4c10700000000000400613c410a0000000000043f5c56011a000000000000806216c1110000000000043f2c56011a | 8 => 0x480826741130000000000040050f3610b0000000000028051ffc110000000000002804181410c00000000000280416a410c00000000000300525bc113000000000003005124e10d000000000002804125410a0000000000028050b161080000000000038061f441100000000000038061e8c10f000000000003804119c1090000000000030041c6410e0000000000038052674113000000000003004103e10c0000000000038040daa10a | 9 => 0x4806239411200000000000480620b41100000000000048051e8c10f000000000005805181410c000000000000befc56011e000000000000befc56011d000000000003bf0c560114000000000000805181410c0000000000029fd1f321150000000000009fe30ba121000000000004005267411300000000000380510c210c00000000000300615ec10b0000000000038050e0410800000000000400a1d1c10f008011f90ca28010284202 | 10 => 0x300825e611a00000000000580515ec10b000000000003bf1c56011d0000000000029fc20be1160000000000029fc203a1160000000000029fc1f321150000000000029fb1eae1150000000000009fd2c9a11e0000000000009fd2b0e11d0000000000043f4c56011c0000000000043f4c56011b000000000000bf1c56011e000000000000bf1c56011d000000000003bf2c56011800000000000300720b41100000000000009fd24de119 | 11 => 0x58050a921080000000000050040e04108000000000005008216c1110000000000030061da61140000000000030061d221140000000000030061c9e11400000000000480a25bc11300000000000500625bc113000000000004bf5c56011a00000000000380507fe10600000000000080614e210f00000000000400a22dc11100000000000400920b4110000000000003805098a1070000000000030071ffc1100000000000038040e04108 | 12 => 0x48091e8c10f0000000000038050daa10a0000000000030071e8c10f000000000003804153410b0000000000038040a0e1080080111d072080400a0203008012170d6280101cc202008010d2054080400a02030000000000048091c6410e00000000000480718cc10d000000000006805102c109008010cd052080400a020300000000000400413c410a0000000000043f3c56011d000000000003005102c10900000000000480b1f44110 | 13 => 0x580510e4109000000000005805102c109000000000007805130c10a0000000000050051e8c10f000000000004004175c10c00000000000480a1f4411000000000000480a27e41140000000000043f5c56011800000000000380725bc1130000000000050040b241060000000000058040c9410700000000000400b25bc11300000000000380a244c1120000000000031fc22ce118008010dc058080400a020300000000000480a1ffc110 | 14 => 0x60050f74108000000000003809216c111000000000006005102c10900000000000280406d41040000000000029fb203a1160000000000048050daa10a00000000000480416a410c0000000000048050eb210b000000000002805098a1070000000000008011ffc110000000000004005077a1060000000000038091c6410e00000000000480615ec10b00000000000480522241110000000000031fd235211800000000000480a1c6410e | _ => 0x38050a9210800000000000500507fe1060080111306e080400a020300000000000480714e210f00000000000280520b411000000000000280418cc10d00000000000300526741130000000000030052504112000000000003807216c1110000000000043f6c56011a0000000000030041d1c10f000000000003805272c113000000000003805135610e00000000000380512d210d00000000000480b20b41100000000000029fb1f32115
  | 5 => match Nat.mod q 16 with | 0 => 0x31fc1da61140000000000009fe2b9211d0000000000031fc23d61180000000000053f1c5601140000000000009fb1da6114000000000004807272c113000000000002804114610c0000000000060051a3c10d000000000005805175c10c0000000000008061902111000000000003005166e1100000000000029fd1fb61160000000000050082504112000000000004005272c11300000000000400525bc11300000000000300616a410c | 1 => 0x3008266a11a000000000003007235211800000000000300722ce118000000000003007224a1170000000000058051af410e000000000005805153410b000000000003bf2c56011900000000000380722241110000000000031fe22ce118000000000004808272c11300000000000400723941120000000000009fd2c1611e0000000000043f4c5601190000000000040061dd410f0000000000048050b9a10900000000000480722dc111 | 2 => 0x3007214211700000000000300720be11600000000000080927f611b000000000003007244c11200000000000480722241110000000000050061dd410f0000000000020040b16108000000000003bf2c560114000000000005006272c1130000000000058051d1c10f0000000000043f5c56011c008010fa064080400a020300000000000280103de104000000000004004102c1090000000000040040f741080000000000050050a92108 | 3 => 0x500720b4110000000000000befc56011b00000000000400625bc1130000000000038040a92108000000000003806119c10900000000000480c1ffc1100000000000050050e041080000000000048081e8c10f0000000000048081a3c10d000000000004807181410c0000000000008072a8a11d0000000000008071eae1150000000000030040c941070000000000048091d1c10f000000000004809244c112000000000003008245a119 | 4 => 0x58051c6410e0000000000009f926ee11a00000000000080404ac1030000000000038091d1c10f000000000007005125410a0000000000058050f74108000000000004bf6c560116000000000007005119c1090000000000050051f441100000000000050051dd410f000000000004004181410c00000000000480a289c114000000000004bf5c560115000000000000806145e10e008011e50c2280102522030000000000028010114102 | 5 => 0x2804084410500000000000600622dc1110000000000028050a0e108000000000000804119c1090000000000009f81f3211500000000000400622241110000000000029fb2142117000000000005006250411200000000000480415ec10b000000000004bf3c5601140000000000008011e2a1150000000000008011da61140000000000008011d221140000000000008011c9e1140000000000008011c1a1130000000000009fd27f611b | 6 => 0x3807250411200000000000380722dc11100000000000400822ce118000000000003805124e10d00000000000380511ca10d0000000000048050b161080000000000058050ebc108008011fe0cc280102842020080110906a080400a020300000000000400c2674113000000000004008250411200000000000480507fe1060000000000030071c6410e00000000000380406f61060000000000048050d2610a0000000000029fb1fb6116 | 7 => 0x30061b121130000000000008071c1a1130000000000031fe214211700000000000500825bc11300000000000300513da10e000000000003805114610c000000000004006119c1090000000000038050c94107008010eb05e080400a02030000000000040050eb210b0000000000040050e2e10a00000000000280522dc1110000000000030071da6114000000000000806135610e0000000000050071ffc110000000000004008272c113 | 8 => 0x50071d1c10f0000000000050071c6410e000000000002804035a103000000000004807239411200000000000500722241110000000000031fd1f32115000000000003007216c111000000000003bf4c5601180000000000009fb1e2a115000000000004807267411300000000000480625bc113000000000004806216c11100000000000080a2b9211d000000000000befc560120000000000000befc56011c0000000000009fd26ee11a | 9 => 0x300824de11900000000000080613da10e0000000000031fe21c61170000000000058051a3c10d000000000003bf2c5601170000000000048081dd410f00000000000300405ee1050000000000038082504112000000000000808203a1160000000000031ff23d611800000000000380416a410c0000000000040040d2610a000000000000bf1c56011f000000000000bf1c56011c000000000003bf1c56011c0000000000040040a92108 | 10 => 0x30061c1a11300000000000300517fa11100000000000300516f2110000000000005006198410d000000000005006181410c0000000000009fa2c1611e0000000000058071ffc1100000000000050061af410e0000000000020040b9a10900000000000080822ce1180000000000050062674113000000000004bf5c56011900000000000080101ce102008011cc0b82801033c203008010f5062080400a02030000000000030082562119 | 11 => 0x58092674113000000000005007216c1110000000000040062674113000000000003806125410a0000000000008072c1611e0000000000008072b9211d0000000000008072b0e11d000000000003809244c112000000000003006153410b0000000000030050f741080000000000030040d4c10700000000000300508821070080112c078080400a020300000000000500820b41100000000000050081ffc1100000000000030061e2a115 | 12 => 0x9fd2a8a11d00000000000400525041120000000000043f5c560117000000000000805245a11900000000000080523d611800000000000400a25bc1130000000000040040a6c1060000000000038091dd410f020011c70b6280102d6203000000000007005102c1090080113107a080400a020300000000000400409061070000000000030050906107008011ef0c62801028420200000000000080627f611b0000000000038050d2610a | 13 => 0x29fc23d611800000000000480622dc111000000000000807272c1130000000000050051d1c10f0000000000030051776110008010be04c080400a020300000000000400b1f44110000000000005006130c10a0000000000060050ebc1080000000000043f6c560118000000000004bf6c5601170000000000053f6c560114000000000004806153410b0000000000038040e2e10a0000000000028040a6c1060000000000031fe23d6118 | 14 => 0x8011fe0cc2801033c203000000000003bf5c5601150000000000030071d1c10f000000000000bf1c56011700000000000200408fc10500000000000280408fc10500000000000280409b4106000000000000bf1c5601160000000000048050e2e10a0000000000028040c9410700000000000200408441050000000000029fb20be1160000000000008041da6114008013ed192280408442050000000000020040c1e1090000000000031fe266a11a | _ => 0x380723941120000000000038061dd410f0080133914a280103f4203000000000003005135610e0000000000009fd313e121000000000004007203a1160000000000040071fb61160000000000038041d1c10f00000000000400a2224111000000000003808198410d00000000000400a272c113008012260dc280101cc202000000000004804090610700000000000380811ca10d00000000000300613c410a008012030ce280101ce202
  | 6 => match Nat.mod q 16 with | 0 => 0x38050b16108000000000003807147c10b00000000000400610e41090000000000038040b24106028011bd0b22804035a203008011db0be2801025220300000000000400a216c1110000000000058040ebc1080080123a0e42801033c2030000000000009fd266a11a0000000000028052394112008011f40c8080400f0204000000000005008239411200000000000580720b41100000000000043f7c5601170000000000040082674113 | 1 => 0x38081f321150000000000030061b961130000000000030061a8e1120000000000030061a0a11200000000000380920be1160000000000053fac56011a0000000000053fac5601190000000000031fe20be11600000000000500722dc1110000000000058061e8c10f0000000000058061dd410f0000000000038041dd410f00000000000300410c210c0000000000040040daa10a000000000004bfac56011c000000000004bfac56011b | 2 => 0x3befc56011400000000000600623941120000000000031fc24de1190000000000009fc2142117000000000003007267411300000000000480625041120000000000009fb2f2e12000000000000080a2b0e11d0000000000009fc313e121000000000003bf0c560116000000000003bf0c56011500000000000300722dc111000000000000805175c10c00000000000300725bc11300000000000300725041120000000000038081fb6116 | 3 => 0x40072504112000000000004007244c1120080130c138280102842020000000000009fe2e2611f0000000000009fe2da211f0000000000009fd2b9211d0000000000043f4c56011d0000000000043f2c5601160000000000053f2c5601140000000000048050c1e1090000000000040040a0e1080000000000048040ebc108000000000006808244c1120000000000070061dd410f000000000006805175c10c0000000000009fe2a8a11d | 4 => 0x2806145e10e00000000000080925e611a0000000000008082352118000000000003807153410b000000000002806166e11000000000000400a244c112008012710fa28010284202020011b80b0280102d6203008011ea0c428010284202000000000004809222411100000000000300723d6118000000000002001077a10600000000000580516a410c0000000000008081fb61160000000000008081f321150000000000008081eae115 | 5 => 0x3007203a11600000000000480b267411300000000000500618cc10d0000000000009fa2c9a11e000000000000809277211b0000000000009fe2f2e1200000000000040092674113008012d01202801033c203000000000000bf1c56011b0000000000033f2c560119000000000003bf2c5601160000000000070061e8c10f000000000006005198410d000000000002807177611000000000000280615ea10f000000000002806156610f | 6 => 0x80124e0ec2801033c203008010c304e080400a02030000000000008082c9a11e000000000004bf3c5601190000000000030071af410e0000000000030040e0410800000000000300507fe106008012260dc280102842020080124e0ec280101cc20200000000000380710c210c0000000000038040c941070000000000058050b1610800000000000500c272c11300000000000500a25bc113008012e4128280101cc20200000000000300822ce118 | 7 => 0x8012cb11e280104ac2030200119f0a6280402d6203028011bd0b2280104ac203008012620f4280101cc2020000000000029fd203a11600000000000380a250411200000000000080a2a8a11d0000000000028061a3c10d00000000000480f20b411000000000000480d1ffc1100080121c0d8280101cc202000000000000806287a11b000000000002805125410a000000000005008244c112000000000002804078c105000000000004004119c109 | 8 => 0x40040c1e109000000000003bf2c56011e0000000000031fe203a1160000000000050081e8c10f000000000003bf5c560118000000000004807244c1120000000000040040ca210900000000000580722dc11100000000000080524de1190080128f106280103f420300000000000400925041120000000000009fc21c61170000000000043f6c5601170000000000043f6c5601160000000000043f6c560115000000000003bf3c56011d | 9 => 0x9f927f611b0000000000009f9277211b0000000000008011f44110000000000002805090610700000000000280613da10e008012580f0280101cc202000000000003bf4c5601190000000000029fd1eae1150000000000031fe245a1190080109603c080400a02030000000000040050d4c1070000000000008050b9a10900000000000480a1d1c10f0000000000040071b961130000000000040071b121130000000000043f5c56011d | 10 => 0x50072674113000000000005006244c112000000000003007272c11300000000000080120be116000000000000801203a1160000000000008011fb61160000000000008011f321150000000000008011eae1150000000000043f4c560115000000000005bf1c5601140000000000030061fb61160000000000030061f321150000000000030061eae115000000000003005187e111008013a717628040844205000000000003bf3c560115 | 11 => 0x480725041120000000000048040ca21090000000000031ff27f611b0000000000058061a3c10d0000000000040040b9a1090000000000029fb21c61170000000000008041e2a115008013c0180280406d4204008013d918a2804061c204000000000000806187e1110000000000031fe25621190000000000029fc23521180000000000029fc22ce1180000000000029fc224a1170000000000031fe26ee11a0000000000031fe25e611a | 12 => 0x28011b30ae2804035a20300801118070080400a020300000000000480b1d1c10f00000000000400a1c6410e008012300e0280101cc202008011db0be2801033c203008012210da280101cc20200000000000200101ce102008012580f008040114202000000000003bf4c560117000000000003bf5c56011400000000000380406721050000000000068061d1c10f000000000000bf2c56011e000000000000bf1c5601150000000000058051bac10e | 13 => 0x43f6c560119000000000004bf7c560116000000000003007124e10d00000000000480c20b41100000000000029fe1da611400000000000400b289c11400000000000380925bc113000000000004bfdc5601180080114a084080400a0203000000000003006147c10b00000000000400b1ffc110008011e00c02801033c2030000000000030071bac10e0000000000038091f441100000000000048091bac10e00000000000400d272c113 | 14 => 0x80131b13e280104ac2030080136615c2801033c20300000000000380720be11600000000000480924de119000000000004008224a1170000000000043f9c560119000000000004bfbc5601190000000000053fbc5601170000000000029fd1e2a11500000000000400925bc1130000000000029fc214211700000000000400b216c111000000000003bf3c56011a000000000003bf3c560119008012350e2280102842020000000000043f6c56011b | _ => 0x4807156610f000000000004807145e10e00000000000480713da10e0000000000028052224111000000000002805216c111000000000002804198410d0000000000030071f321150000000000030071eae1150000000000030071e2a1150000000000030071d2211400000000000300512d210d008011a90aa080400f020400000000000080612d210d0000000000043f7c56011800000000000400725bc113000000000003807244c112
  | 7 => match Nat.mod q 16 with | 0 => 0x3006187e11100000000000380921421170000000000030071c9e114000000000005007244c11200000000000500723941120000000000058061d1c10f00000000000380514e210f000000000004bf9c56011d0000000000038050b9a109008011f90ca280101cc2020000000000038040a6c10600000000000400b1e8c10f00000000000400b22dc11100000000000480927e4114000000000004808166e11000000000000480815ea10f | 1 => 0x33f0c56011e0000000000033f0c56011d0080131113a280104ac203000000000004806244c11200000000000500622241110000000000050050daa10a0000000000048040c1e1090000000000009fb2fb212000000000000080a2c1611e0000000000009fb2eaa11f000000000006006244c1120000000000070061ffc1100000000000060051af410e000000000002806135610e000000000002806124e10d0000000000030072224111 | 2 => 0x4006272c1130000000000053f5c5601140000000000043f2c5601180000000000043f2c5601170000000000040050b161080000000000038040906107008012670f62801033c203008012490ea280402d620300000000000800722241110000000000070061c6410e0000000000070061bac10e0000000000070051a3c10d000000000006805181410c00000000000600513c410a0000000000009fe2b0e11d0000000000070051d1c10f | 3 => 0x480a244c1120000000000040040b24106000000000003008239411200000000000300928fe11c000000000003009287a11b00000000000300927f611b000000000003009277211b00000000000300826ee11a0000000000028061bac10e000000000005808250411200000000000600720b41100000000000058061bac10e000000000005805147c10b000000000003bf1c56011e0000000000029fd21c61170000000000053f4c560114 | 4 => 0x700b2954114008013fc1982804078c205000000000006007244c11200000000000600518cc10d00000000000280614e210f00000000000580520b41100000000000058051ffc1100000000000058051dd410f0000000000031ff22ce1180000000000031fe224a117000000000003805077a10600000000000280717fa11100000000000480a2224111008012490ea2801033c20300000000000480c22241110000000000050050b16108 | 5 => 0x3006203a11600000000000580e289c11400000000000500b26741130000000000050061a3c10d008012a81102801028420200000000000300924de11900000000000300823d61180000000000030082352118000000000003008224a117000000000002805145e10e008011b30ae080400f020400000000000480a2504112008012490ea2804035a2030000000000009fe2eaa11f00000000000380825bc1130000000000040061e8c10f | 6 => 0x58040f741080000000000060050a9210800000000000080820be1160000000000031ff245a119000000000004bf4c5601140000000000038071e2a1150000000000038071da611400000000000380513da10e000000000003007198410d000000000003004056a105008012080d028010252203028011ae0ac2804035a20300000000000700510e4109008010c8050080400a02030080125d0f20804011420200000000000300926ee11a | 7 => 0x78061bac10e00000000000780515ec10b008012b2114280103f4203000000000004004125410a00000000000400410e41090000000000040050b9a1090000000000030040b241060080130c1382801033c203000000000003806130c10a00000000000400b23941120000000000050040882107008012120d4280102842020080123f0e6280101cc20200801104068080400a02030000000000068050f741080000000000038092674113 | 8 => 0x2806114610c00000000000280610c210c008012300e028010284202000000000004bf7c56011700000000000400510c210c000000000004005103e10c0000000000040050fba10b0000000000028061af410e0000000000030040bdc10700000000000480c1e8c10f0080110e06c080400a02030000000000048091f44110000000000002801056a105000000000000beec56011f0000000000031fd1e2a115000000000002805130c10a | 9 => 0x4805244c11200000000000480522dc111000000000002801078c1050000000000043f5c560115000000000006008272c113000000000003006103e10c008011c20b42801033c20300000000000500b1ffc110008012670f6280101cc2020000000000043f8c56011b008012e912a280402d6203000000000002807187e1110000000000009fd245a119000000000003bf5c56011900000000000700516a410c0080139316e280401cc202 | 10 => 0x380814e210f000000000003807135610e00000000000380712d210d000000000003806103e10c0000000000038060fba10b00000000000480c1dd410f0000000000040091fb61160000000000040081e2a1150000000000040071c1a1130000000000053f6c56011500000000000080620b411000000000000480526741130000000000048052504112000000000004004198410d0000000000038040eb210b00000000000580a27e4114 | 11 => 0x43f1c56011b008012f312e2804035a203000000000002805244c1120000000000028041a3c10d000000000003007175c10c000000000003006130c10a0000000000028050882107028011b80b03004056420400000000000400d1ffc11000000000000380a1dd410f008012170d62801028420200801307136280101cc202008010ff066080400a02030000000000031fe24de1190000000000038040bdc1070080122b0de280101cc202 | 12 => 0x8040f74108008013ac1782804056a205008013f219428040564204000000000004bf4c56011a0000000000053f4c56011900801352154280402842020000000000009f81fb6116008013b617c2804078c2050000000000039fe25621190000000000031fb20be116000000000005806216c111000000000004804153410b0000000000009fa2da211f0000000000009fa2d1e11e008012f8130280405ee20500000000000280411ca10d | 13 => 0x50091ffc1100080121c0d8280101ce202000000000003bf5c56011600000000000200409b4106000000000004bf1c560115000000000000bf2c56011f000000000003bf3c5601140000000000020040ca210900000000000080a2c9a11e00000000000580618cc10d0000000000043f3c5601190000000000053f0c560114000000000005bf0c560114008013ac1782804078c2050000000000031fe277211b000000000000804102c109 | 14 => 0x50091f4411000000000000380a239411200000000000380920b4110000000000003008103e10c008012030ce2801033c2030000000000048050ca2109008011e50c22801033c2030080123f0e608040114202008012fd132280102842020000000000029fe1e2a1150000000000029fd1da611400000000000480a272c113000000000003200235211800000000000480a1bac10e00801127076080400a0203008012851022801033c203 | _ => 0x20011ea0c4280103f4203008011ae0ac2801025220300000000000480922dc111000000000003807103e10c00000000000400a27e41140000000000040040b1610800000000000400c1f44110000000000004007124e10d0000000000040040bdc1070000000000050081dd410f0000000000008092b9211d028011d60bc2804035a203008011f90ca2801033c203008012440e8280101cc202028011c20b4280104ac203020011cc0b8280402d6203
  | 8 => match Nat.mod q 16 with | 0 => 0x8012760fc280101cc202000000000004bfbc560118008012490ea280101cc20200000000000480a2674113020011ef0c6280103f420300000000000500407fe1060000000000031fe1fb61160000000000031ff2352118000000000005bf4c56011400000000000400b244c112008012670f60804011420200000000000300813da10e000000000004bf7c56011500000000000480d216c11100000000000480b1ffc1100000000000058050906107 | 1 => 0x2806267411300000000000280625bc11300000000000280625041120000000000008082c1611e0000000000008082b9211d00000000000380a24de119000000000003008214211700000000000480a22dc111000000000005009244c11200000000000500822dc111008013a21742804028420200000000000400823521180080132a144280404ac2030000000000043f9c560118000000000004008181410c000000000003bf3c560116 | 2 => 0x400823d611800000000000400721c6117000000000004007214211700000000000400720be1160000000000038071fb61160000000000009ff313e1210000000000028010844105000000000004bfbc56011a020011900a02804035a203008011b30ae2801033c2030080109103a080400a020300000000000380713c410a000000000004007125410a0080125d0f22801028420200801294108280101cc2020080127b0fe08040114202 | 3 => 0x78062224111000000000007006216c1110000000000068051f4411000000000000480413c410a000000000003007166e11000000000000280714e210f00000000000380921c6117000000000003808203a1160000000000038081eae11500000000000300617fa11100000000000280402521030000000000053fbc5601180000000000058072224111000000000005807216c1110080136b15e280401cc2020000000000009fd31c2121 | 4 => 0x70061af410e00000000000680515ec10b000000000006805147c10b0080130c138280404e620400801280100280103f42030000000000009ff2c1611e0000000000068051bac10e0000000000068051a3c10d000000000006805198410d000000000002806216c1110000000000009fc20be1160080132f146280402d62030080135c1582801033c2030000000000050050d2610a0000000000048040b9a10900000000000580622dc111 | 5 => 0x9fe2d1e11e0000000000043f4c560118008012e4128280104ac203000000000003bf1c56011a00000000000300714e210f00000000000300611ca10d00000000000500a272c113008012490ea280103f42030080109603c08040280209000000000006004102c1090080126c0f82801033c20300801302134280103f420300000000000280401cc102000000000006808250411200000000000680723941120000000000078061f44110 | 6 => 0x3007245a119008013021342801033c20300000000000280622dc11100000000000580825bc11300000000000600722241110000000000058061c6410e00000000000500a1f441100080121c0d8280401ce20200000000000080920be1160000000000008071b961130000000000029fd224a1170000000000029fd2142117008012da1242801033c203008012530ee080401142020000000000009ff2f2e1200000000000009ff2eaa11f | 7 => 0x5805216c1110000000000058051f441100000000000058051e8c10f000000000004804175c10c0000000000048050f3610b000000000004bf5c5601180080132014028010284202000000000004008175c10c00000000000380816a410c00000000000280616f2110000000000000806156610f00000000000280106d410400000000000400b25041120000000000048040f7410800801294108280402d62030000000000030082504112 | 8 => 0x60092674113000000000005808244c1120000000000058071f44110000000000000bf1c56011a0000000000033f2c56011800000000000600725bc113000000000006007250411200000000000780620b4110000000000006005181410c00000000000280716f21100000000000030081b12113000000000003007198611200000000000300717fa1110080110e06c080405502120000000000008092562119000000000000808224a117 | 9 => 0x580d27e411400000000000500a25041120000000000050092224111008012801002801033c20300000000000300a277211b000000000003009266a11a00000000000300925e611a00000000000300925621190000000000030071fb611600000000000480b272c113000000000005006175c10c008012b21142801033c2030000000000008081e2a11500000000000080926ee11a000000000004009272c11300000000000680a27e4114 | 10 => 0x4401c560116000000000003809272c113000000000004bfec56011b000000000003009245a11900000000000300923d611800000000000320024de119008013751622801061c2040000000000040071f321150000000000040071eae115000000000003805145e10e0000000000043f3c56011e000000000004bf3c56011b000000000004bf3c56011a0000000000030071a3c10d0000000000030050ebc108008012120d4280101cc202 | 11 => 0x7805175c10c000000000003809277211b000000000004806272c1130000000000063f1c5601140080134314e28040284202000000000003808175c10c008011cc0b828010252203008011ea0c4280101ce20200000000000480c1f4411000000000000480b1e8c10f028011d10ba2804035a2030000000000048091ffc110000000000008005119c109008012710fa280101cc202000000000006006130c10a020012030ce280103f4203 | 12 => 0x8012a310e280104ac20300000000000380c2c1611e00000000000080a2a0611c000000000000bf0c5601200000000000031fb21421170000000000043f0c560114000000000002806198410d000000000002806175c10c00000000000480e1f4411000000000000400b1dd410f00000000000280102d61030000000000078061dd410f0000000000078061c6410e0000000000078061af410e000000000007805198410d00000000000780518cc10d | 13 => 0x500e20b4110020011bd0b2280402d6203008011d10ba28010252203008010e105a080400a0203020011ea0c42804035a203020011f90ca280402d62030080128f106280102842020000000000029fe21421170000000000029fe20be1160000000000040061f441100080131613c2801033c2030000000000050071bac10e0080120d0d22804025220300801325142280403de2040000000000048071a0a1120000000000048071986112 | 14 => 0x480b295411400801352154280101cc202000000000004bf8c56011a0000000000043f6c560114000000000004bf6c5601140080130213428010564204000000000003bf4c56011c00000000000880620b41100000000000080061d1c10f0000000000078051bac10e000000000002806103e10c0000000000028060fba10b00000000000480a1dd410f008011d60bc28010252203008011f40c8280102842020080113b07e080400a0203 | _ => 0x68071ffc1100000000000068061f441100000000000058061af410e000000000003bf4c56011a000000000007007216c11100801302134280402d6203000000000003007114610c0000000000030060f3610b0000000000030060eb210b00000000000480d20b4110028011a40a830040564204008010d7056080400a0203008012120d42801033c203000000000000805256211900000000000400a267411300801122074080400a0203
  | 9 => match Nat.mod q 16 with | 0 => 0x4bf6c5601180000000000028040564104000000000004805272c11300000000000480525bc1130000000000050052224111000000000005bf3c56011400000000000600a289c114000000000005809272c1130080139316e2801061c204000000000004bf4c56011b00000000000800725041120000000000050051ffc1100000000000009fe2c1611e0000000000050081f441100000000000050061ffc1100000000000060072394112 | 1 => 0x20011d10ba280103f420300000000000380a16f211000000000000380915ea10f00000000000380611ca10d00000000000380610c210c0000000000058050c1e109008011b80b02801025220300801154088080400a0203000000000002805166e11000000000000280515ea10f000000000002805156610f00000000000280514e210f0000000000060050e04108000000000004009203a1160000000000040081da6114008011ea0c4080400f0204 | 2 => 0x28050f7410800000000000280507fe106008012260dc2804014a20200000000000280612d210d00000000000380b1e8c10f00000000000500a2674113000000000006005153410b008012ad112280102842020080120d0d2280401ce20200000000000780d2ac411500000000000700c2a0c115000000000000beec56011e0000000000040050c1e1090000000000043efc560114008011bd0b2280101cc202028011c20b42804035a203 | 3 => 0x5006239411200000000000500622dc11100000000000400418cc10d00000000000380b2b0e11d00000000000380a298211c0000000000030051a8e1120000000000030051a0a11200000000000300519861120000000000030051902111000000000002804124e10d0000000000060051e8c10f0000000000060051dd410f008013b617c28040a6c206008012fd1322804056a205000000000002804061c1040000000000008011e8c10f | 4 => 0x80138e16c2804061c2040000000000028041af410e000000000004006216c1110000000000043f1c56011c0000000000031ff277211b0000000000058062224111008012a8110280404e6204000000000005bf3c56011b000000000006bf3c56011a008012c111a300406f6206008012ee12c2804046220400000000000600822dc111008013021342804056a2050080131113a280406d4204000000000003bf4c56011600000000000580625bc113 | 5 => 0x40081c9e114008014741c8280408fc2050080116d092080403c020d008013bb17e280406d42040000000000008041eae1150080130713628040564204000000000004bf0c560114000000000005806272c11300000000000680823941120080139316e280409b4206000000000003007289c11400000000000300727e4114008013fc1982804056a2050080139d172280405ee2050000000000053f4c560118008013de18c2804061c204 | 6 => 0x80410e4109000000000006006198410d000000000003006198611200000000000300619021110000000000039fd21c6117008012c611c2804035a203008012e912a280103f42030000000000050050f3610b0000000000043f2c56011d000000000004bf2c56011a0000000000039fd22ce118008014511ba280408442050000000000040091f321150000000000040081d22114008013c0180280404e6204000000000004bf5c560114 | 7 => 0x200120d0d2280103f42030080120d0d228010252203000000000007805119c1090080112c078080400f02040000000000088072394112000000000000bf1c560118000000000004bf1c5601160000000000053f2c56011d0000000000068061dd410f00801375162280406d42040000000000028040bdc1070000000000028040b24106008013ed19228010564204000000000008006216c11100000000000500725bc11300000000000400620b4110 | 8 => 0x60040e041080280119f0a62804035a203008011db0be28010284202020011e00c02804035a20300000000000400e27e4114000000000008005130c10a0000000000031ff224a11700000000000480b1c6410e008012170d62804014a202008012300e02804014a202028011c70b62804035a203020011d60bc280103f42030000000000050081af410e000000000004808198410d0000000000058050e041080080131b13e28010284202 | 9 => 0x80118b09e080400f0204020011e50c2280103f4203008012620f4280103f4203000000000003009114610c0000000000030070f3610b000000000004806147c10b028011db0be2804035a203028011b80b0280403de204008012030ce2801028420200000000000480a2394112000000000008005125410a008010a5042080400a0203008011f40c8280101cc20200000000000280611ca10d00000000000400711ca10d0000000000058050b9a109 | 10 => 0x380409b4106020012260dc280403de204008012350e2280101cc2020000000000050091dd410f0000000000050091d1c10f0000000000029ff1e2a1150080127b0fe280103f42030000000000009fe2a0611c020011db0be280402d620300000000000400712d210d00000000000400611ca10d000000000003808124e10d000000000003807114610c00000000000500b22dc1110000000000050071af410e00000000000400a2394112 | 11 => 0x8011d60bc2801033c20300000000000480c216c111008010aa044080400a0203008011f90ca280101ce20200000000000400c20b411000000000000400c22dc11100000000000400c22241110080104601c080400a02030280119a0a4300403de2040000000000033f0c56011c0000000000043f6c56011c0000000000053f7c56011400000000000300712d210d00000000000480b1dd410f0000000000030070daa10a008011cc0b828010284202 | 12 => 0x30060fba10b00801177096080400f020400000000000400a1af410e028011e00c02804035a203008012210da28010284202000000000006809267411300000000000680925bc1130280118b09e300403de2040080123a0e4280101cc202020011cc0b8280103f4203008013ca184280104ac2030000000000031fe1eae1150000000000031ff20be1160080118109a080400f020400000000000300822dc11100000000000400a1bac10e | 13 => 0x4bfac56011d0000000000031fd1da61140000000000009fe298211c008012ad1122801033c203008012530ee280101cc2020080121c0d8280102842020000000000030060d2610a0000000000030060e2e10a0000000000038050ca2109008011fe0cc28010252203008012440e828010284202020011ae0ac280103f4203020011ef0c6280402d62030000000000038050c1e109008011f90ca080400f02040000000000033f2c56011e | 14 => 0x400827e4114000000000004007222411100000000000400925e611a000000000003808235211800000000000380822ce11800000000000380821c611700000000000380721421170000000000030041e8c10f0000000000030041dd410f000000000004809245a11900000000000480923d611800000000000400821c6117000000000004008214211700000000000400820be1160080143d1b22804033c203000000000004bfac56011e | _ => 0x8012530ee2801033c2030080105f026080400f0204000000000002806272c11300000000000380b25e611a000000000003809224a11700000000000300820be1160000000000030081fb611600000000000500a2224111008012210da280402d6203008012b21142801061c204008012c111a280403de204008012260dc280103f42030080123f0e6280402522030000000000043f7c5601190000000000043f7c560116000000000004bf8c560114
  | 10 => match Nat.mod q 16 with | 0 => 0x38041e8c10f008010f00600804041020e0000000000043f9c56011e008011cc0b8280101ce20200000000000380815ec10b000000000004007130c10a00000000000480d1f44110020011c70b6280402d62030000000000058040e04108000000000004809289c11400000000000400a190211100000000000480917fa111000000000004809177611000000000000480816f2110000000000004006135610e008012c611c2801061c204 | 1 => 0x30071c1a11300000000000300616f21100000000000030081f321150000000000030081eae1150000000000030081e2a115000000000005bfbc560117000000000005808272c11300000000000580826741130000000000058061ffc1100000000000058061f44110008012e912a2801033c20300000000000480925e611a0000000000048092562119000000000004008245a1190000000000038071f321150000000000038071eae115 | 2 => 0x80b2d1e11e000000000003807203a11600000000000300411ca10d000000000006807272c11300000000000600625bc113000000000006006250411200000000000700620b41100000000000068051e8c10f0000000000060051bac10e000000000004804147c10b00000000000880622dc111008010f006008040550212000000000002807156610f0000000000028061e8c10f0000000000028061dd410f00000000000380a22ce118 | 3 => 0x80134d152280104ac2030000000000031fc2562119008013b617c2804056a205008012fd1322804035a2030000000000028061c6410e0080109b03e080403c020d0000000000009fd224a1170000000000009fc203a1160000000000009fc1fb6116008012da124280404e6204008012e912a2801061c2040000000000050050ca21090000000000048040b161080000000000009fb30ba1210000000000009fb303612000000000000380c2e2611f | 4 => 0x7008267411300000000000700825bc11300000000000600722dc111000000000008007216c11100000000000780720b41100000000000078071ffc1100000000000078061e8c10f0000000000070061d1c10f00000000000680518cc10d000000000006805153410b0000000000009fe313e12100000000000600626741130000000000070051c6410e0000000000068051af410e008014151a230040bdc2070000000000028010564104 | 5 => 0x700722dc111000000000003bf1c560119000000000004bf2c56011500000000000300816f211000000000000300715ea10f000000000003007156610f00801037016080400f02040080108703608040280209000000000004004098a107000000000005009272c11300000000000500410e41090080139316e2804056a2050080132a1442801033c2030080136115a280402842020000000000031ff21c611700000000000780927e4114 | 6 => 0x80129910a280104ac2030080147e1cc280403f4203008012cb11e2801033c2030000000000043f2c56011500801307136280404622040000000000050091e8c10f00000000000500a216c1110080122b0de280402522030080107d0320804037020c0080112c078080401e020700000000000480725bc11300801352154280401cc2020000000000009ff2fb2120000000000004bf4c560117000000000008008272c11300000000000780725bc113 | 7 => 0x300a2a0611c000000000003009298211c00000000000800d2ac411500000000000780c2a0c115000000000007808239411200000000000780822dc111020012c111a2804035a203000000000002806222411100801104068080404b02100000000000008071b1211300801122074080405a02130000000000053f9c560118000000000006007216c1110000000000060061ffc1100000000000060061f441100000000000060061e8c10f | 8 => 0x480b216c11100000000000480b25bc113000000000004804102c109008012b71162801033c203008012e4128280102842020080132a144280401cc202008012c611c080401142020000000000033fac56011a0000000000033fac5601190000000000033fbc5601150000000000033fbc56011400000000000300825bc11300000000000300b2c1611e00000000000300b2b9211d00000000000300a2b0e11d00000000000300a2a8a11d | 9 => 0x2807190211100000000000080924de11900000000000500523941120000000000060052224111000000000004805103e10c0000000000048050fba10b031f937f1666004119c209008012c611c280402d6203008012ee12c2801033c20300000000000400a18cc10d000000000004009181410c00000000000280617761100080123f0e62801033c2030080129e10c280101cc2020080122b0de280402d62030080402d012080400a0203 | 10 => 0x28061d1c10f00000000000680a289c114000000000006009272c11300000000000280403f4103000000000000bf1c5601200000000000033f1c56011a000000000003bf2c560115000000000006807267411300000000000600516a410c0080144c1b828040284202008013d918a280406f6206008013c018028010844205008013f21942801061c2040000000000030081a0a112008010e605c080403c020d0000000000030081a8e112 | 11 => 0x80126c0f8280101cc202000000000005804102c10900000000000300620be11600000000000200107fe1060000000000060122a0c115000000000005810295411400000000000300a26ee11a00000000000480c27e4114000000000006005147c10b0080131b13e280101cc2020080137f16628040114202008012620f4280402d6203008013cf186280105642040080141a1a4280103f42030080123a0e4080401cc2020000000000063f9c560119 | 12 => 0x6004125410a008012b2114280104ac203008013251422801028420200801370160280401cc2020000000000038061d221140000000000038061c9e114008010d70560804037020c008010a5042080404b0210000000000003809266a11a0000000000053f3c56011700801307136280103f42030080132f1462804025220300000000000300718cc10d00000000000300404e6104008011e50c2280101ce202008012170d62801033c203 | 13 => 0x28011f40c8280104ac203000000000004401c560118000000000004400c560118000000000004401c560117000000000004400c560116008012bc118280102522030000000000008082f2e1200000000000008082eaa11f0000000000008082e2611f0000000000008082da211f0000000000008082d1e11e0000000000043fec56011c0080122b0de08040114202008010f5062080401cc20400000000000300923521180080109b03e080404b0210 | 14 => 0x39fd24de1190000000000039fc224a1170000000000031fa1da6114020012b211428010564204008012e4128280103f420300000000000400b1a3c10d00000000000400918cc10d000000000003808181410c00000000000400b22241110000000000038091ffc110008012350e2280103f4203000000000005010216c111028011a90aa30040564204020011bd0b2280103f4203008012170d6280102522030380629e10c400406f6206 | _ => 0x8012670f6280402d6203008012710fa280401ce2020080109b03e0804032020b00000000000600a27e411400000000000580925bc1130000000000031fd1eae11500000000000800720b41100000000000080071ffc110000000000007805181410c00000000000780516a410c000000000007805153410b00801285102280105642040080110906a08040284203000000000003bf1c56011f0000000000039fe26ee11a0000000000039fe266a11a
  | 11 => match Nat.mod q 16 with | 0 => 0x8012670f628010252203008012b2114280101cc20200000000000480c1c6410e00000000000480b1bac10e000000000003005077a106020011c20b42804035a203028011cc0b82804035a203008011ea0c4280102522030000000000070050f74108008011bd0b2080400f020400000000000300a266a11a00000000000080628fe11c00000000000280105ee105000000000000beec560120000000000002befc560114000000000005401c56011b | 1 => 0x2807135610e00000000000400d27e411400000000000400c272c11300000000000400b267411300000000000400825bc113000000000006004119c109008012d5122280402d62030080137a164280401cc202000000000003bf7c560117000000000003bf7c5601160000000000043f8c560114000000000003008272c113008012bc118280103f42030000000000043f0c56011500801320140280403de20400000000000280618cc10d | 2 => 0x8806216c1110000000000080061ffc1100000000000078051af410e0000000000078051a3c10d008013de18c280408fc205008013ca1842801078c205008013ed1922801061c204000000000004bf8c56011d000000000004bf8c56011c0000000000053f8c56011b0000000000053f9c56011a0000000000053f9c560119000000000005bf9c560118008013ac178280105642040080130c13828040252203000000000003008145e10e | 3 => 0x28011e00c028010564204020011ea0c4280104ac20300000000000400c289c11400000000000400b27e4114020012350e2280103f42030000000000043f7c56011c000000000004bf8c560119000000000004bf8c560118000000000004bf8c5601170000000000053f8c5601160000000000053f9c560115000000000005bf9c5601140080131113a2801033c2030000000000009fd23d61180000000000009ff30ba121000000000003bf4c56011d | 4 => 0x60061c6410e000000000003bf4c56011b000000000005807239411200000000000700722241110000000000070051af410e000000000007005198410d00000000000700518cc10d008013fc198280401cc202000000000004bf9c56011c00000000000300711ca10d00000000000300710c210c00000000000280101cc1020080108c038080400a0203028011a90aa2804035a203020011b80b0280103f4203008011c70b628010252203 | 5 => 0x7807239411200000000000a0061d1c10f0000000000048052394112000000000005005216c1110000000000009fe2c9a11e00000000000080516a410c0000000000058091ffc1100000000000043f7c56011400000000000500826741130000000000050061f441100080136115a2801078c2050000000000040071d221140000000000038040f3610b00000000000700720b41100000000000068061e8c10f0000000000060061dd410f | 6 => 0x801118070080406e0217000000000003004114610c008010e605c08040284203008010e105a080405002110000000000048040daa10a008010a5042080405a02130000000000043f2c560119000000000004bf2c5601170000000000053f3c560115008010d2054080404b02100000000000008081da61140080111d07208040500211008013521542804033c2030000000000031ff21421170000000000050061e8c10f00000000000800725bc113 | 7 => 0x380713da10e000000000003806114610c0000000000060050b16108008011fe0cc280101cc2020000000000028061b9611300000000000280516f211000000000000480f1f4411000000000000400a21c611700000000000400a21421170000000000040081eae1150000000000040071c9e114000000000003806198611200000000000400511ca10d0080109603c0804037020c000000000005806181410c00000000000500616a410c | 8 => 0x8012e912a280101cc202008010fa06408040730218000000000000beec56011d0000000000040050ca21090080131113a28040462204008012760fc280103f42030080129910a2801033c203000000000004006102c1090000000000040060f741080000000000040050c94107008011e00c02801025220300000000000480d239411200000000000480a20b4110000000000003809166e110000000000003808156610f000000000003808145e10e | 9 => 0x43f3c560115008012ee12c30040672205008012f312e280405ee205008012d0120300406f6206008010a0040080403c020d000000000002805119c10900000000000280510e4109000000000002805102c1090000000000028050ebc10800000000000400f20b41100080116308e080400a0203008012030ce280102522030080123a0e428010252203008012620f4280102842020080114a084080400f020400801280100280102d6203 | 10 => 0x43f5c5601140000000000028040284102008013bb17e30040bdc20700801bc5182280406f6206008013c01802804078c205008012fd132280404ac203008010dc0580804033c20700000000000380927f611b00000000000380825e611a000000000007bf3c560114000000000007807272c11300000000000680625041120000000000068061ffc110008013bb17e280409b4206008012c611c28040462204008012da124280403de204 | 11 => 0x580620b41100000000000063f3c56011b000000000008bf3c560118009f539316e880620b4210009f53a717668051a3c20d009f53ac178600518cc20d008012c111a30040672205008012d01202804056a205008012c611c30040672205008012cb11e280405ee205008012df126280404e620400801320140280404ac203008013c018028040672205000000000006808216c11100000000000600820b4110008012f312e30040672205 | 12 => 0x80114a084080405a0213000000000004bf4c56011c031f93d918ae00725042120080139d172280408fc205008013ca184280406d42040080136b15e2804078c2050080137a164280406d4204008013e318e280406722050000000000031ff266a11a000000000005006216c1110080131613c280103f42030000000000039fe25e611a008010aa044080404b0210008013841682801061c2040000000000009fe25e611a000000000005007272c113 | 13 => 0x8041fb61160000000000008041f321150000000000008040ebc10800000000000580626741130000000000038092b7c1150000000000008072674113008012da124280405ee205008012f312e280404e6204000000000004008289c1140000000000008050a92108009f538e16c80061ffc210009f53ac1786005181420c0000000000030082a0c115008012f312e300406f6206008013de18c280406722050080109103a0804041020e | 14 => 0x880622241110000000000088061ffc110008012da124300408fc2050080138416828040564204008013c51822804078c205008013d918a280406d4204008013bb17e280408fc205008013981702804084420500000000000080525e611a008012d5122300406f6206008012f8130280404e62040080130c1382804061c204008011d10ba080405f02140000000000009fe287a11b008013c018028040a6c206008013ac178280405ee205 | _ => 0x68071f441100000000000060071e8c10f0000000000048091e2a1150000000000048081d221140000000000009f9287a11b008014971d628040b24206008014ab1de280409b42060080138e16c28040564204008013ac178280404ac2030080144c1b828040844205008013201402804035a203008013d41882804061c2040000000000031fd26ee11a0000000000031fd266a11a0000000000031fb22ce1180000000000029fb224a117
  | 12 => match Nat.mod q 16 with | 0 => 0x80112c078080407d021a0000000000039fe24de1190000000000039fd2352118008014561bc28040bdc207008014791ca280408fc20500000000000680822dc1110000000000060071ffc1100000000000060061af410e008012a8110080403f420300000000000480626741130000000000038071a0a112008012cb11e280105642040000000000060071f44110008010dc0580804082021b008013a2174280408442050000000000070092394112 | 1 => 0x60051d1c10f0080116308e080406e0217009f530c13809fb21422170080131113a280404e62040080110e06c0804096021f0000000000053f6c5601180000000000068061a3c10d0000000000030040a6c106000000000003809203a116008013b117a2804078c20500000000000080617fa111008013e8190280405ee2050000000000078051c6410e000000000004bf3c56011c0000000000039fd224a117008010e105a080404b0210 | 2 => 0xbf2c56011d009f538416898072504212009f538916a9807244c212008012c611c300408fc20500000000000380c2c9a11e00000000000380b2b9211d00801398170280406f620600801384168280408442050080139316e2804078c2050080117c09808040730218000000000003008277211b00000000000300724de119008013cf18628040462204008012e912a2804078c2050080110e06c0804046020f0000000000068062394112 | 3 => 0x5bf1c5601190000000000053f1c5601150000000000053f2c56011c000000000005bf2c56011b008013c0180280409b4206008013ca184280408fc2050000000000020040b241060000000000020040a6c106000000000006007272c11300000000000500725041120000000000073f3c56011a0000000000053f3c56011d0000000000053f3c56011c009f538916a800620b4210008014601c028040a6c2060080146a1c4280409b4206 | 4 => 0x80120d0d208040114202028011fe0cc280104ac203008012210da2801025220300000000000400b20b411000000000000380a1f44110028011ef0c62804035a20300801145082080400a0203000000000005009216c11100000000000500920b41100080124e0ec2804014a2020080106902a080400a0203008012260dc08040114202008012a310e280102522030000000000053f1c560117000000000005bf1c560116000000000005bf2c56011c | 5 => 0x28011d60bc280403de2040080122b0de280102842020080125d0f2280101cc2020000000000029fe1eae11500000000000480b289c114028012300e02804046220400000000000320022ce118000000000005008272c113000000000005401c56011900000000000480e1e8c10f00000000000400c2394112008011f40c8280101ce2020000000000050091bac10e000000000004807175c10c0000000000048040d2610a000000000003bf3c56011c | 6 => 0x8013521542801028420200000000000380610e410900000000000300810c210c0000000000030070fba10b0000000000050091c6410e00000000000480b244c112008012620f40804011420200000000000300a25e611a00000000000300821c61170000000000028052504112008013021342801028420200000000000500a1d1c10f00000000000480a216c111000000000004007114610c000000000004006103e10c008011bd0b228010252203 | 7 => 0x80134314e280101cc20200000000000380918cc10d0280119a0a42804035a203008011d60bc280102842020000000000060040ebc1080080106e02c080400a020300000000000400f272c11300000000000400c25bc11300000000000380a222411100801140080080400a02030000000000009fe266a11a0080127b0fe280102522030080113107a080400f020400000000000280525bc1130000000000028041bac10e008012da124280104ac203 | 8 => 0x4bfcc56011a000000000004bfcc5601190000000000053fdc56011700000000000400915ea10f00000000000400814e210f000000000004008145e10e000000000004007135610e00000000000400610c210c008011ef0c62801033c2030080120d0d2280102842020000000000050081d1c10f0080123a0e4280103f42030080105a024080400a02030000000000008092c1611e000000000004811289c114008012d51222801033c203 | 9 => 0x8012170d6280101ce202028011b80b0300403de20400000000000500a20b41100080107d032080400a02030080132a144280102842020000000000028070eb210b0000000000028070e2e10a0280121c0d828040462204008012350e22804035a203020011f90ca280103f420300000000000580c1ffc11000000000000500a1e8c10f0000000000050081c6410e00801294108280102522030000000000032002d1e11e000000000004bfcc56011b | 10 => 0x320123d61180000000000029fe21c6117000000000004009190211100000000000400917fa111000000000004007156610f008012c111a280102842020080134314e280102842020380419a0a4400406722050200119f0a62804035a203008011db0be280101ce202008012080d0280101cc2020000000000048091af410e00801348150280103f4203008013751622801033c2030000000000043f6c56011d000000000003007135610e | 11 => 0x48082a811050040bdc207020011fe0cc280402d6203008012120d428010252203008012300e0280401ce2020000000000029fd22ce1180000000000048091a8e11200000000000320026ee11a0000000000031ff25e611a0000000000058091b961130000000000058081a0a1120000000000058081986112000000000009005181410c000000000002801035a103020011f40c8280402d620300000000000400d23941120080119a0a4080400f0204 | 12 => 0x4008135610e008012300e0280103f420300000000000400716f2110000000000004006145e10e00000000000400512d210d000000000004005124e10d008012490ea2801035a20300000000000400d2a0c11500000000000400c2954114028011b30ae300403de204028011b80b02804035a203020011c70b6280103f42030000000000048101ffc11000000000000400c1e8c10f03807a620f44804077a206028011f40c82804035a203 | 13 => 0x380a272c1130000000000050081776110008012df126280102842020000000000038071d221140080134d152280401cc2020000000000038060eb210b0000000000050081bac10e00000000000400c25041120000000000038061b12113008013a2174280104ac203000000000004bf5c56011b0000000000063f6c560114008011950a2280101ce2020000000000040050a921080000000000060050a0e108000000000002a001eae115 | 14 => 0x3004124e10d000000000002801077a106008014291aa2801033c20300000000000380819021110000000000040081776110000000000005806198410d00801325142280101cc2020080120d0d2280101cc2020080122b0de280401ce2020080121c0d82801033c203000000000004808156610f000000000004807135610e0080131113a28010284202008011e50c22801028420200000000000300719021110080128a10408040114202 | _ => 0x500511ca10d000000000005005114610c00000000000500510c210c000000000005005103e10c0000000000050050fba10b00000000000400b1bac10e00000000000380813da10e0000000000058091d1c10f0000000000050071a3c10d000000000005007198410d000000000004bfec56011a000000000004bfec5601190000000000053ffc560117030052e412838040a6c20600000000000380928fe11c000000000003809287a11b
  | 13 => match Nat.mod q 16 with | 0 => 0x8012a310e2801033c203008012d0120280102842020080129910a280102522030080119a0a4280101ce202008012030ce280101cc202008010e605c080400a02030000000000033efc56011500000000000600726741130000000000029fd2352118008012c611c280102842020080115908a080400f0204000000000003008135610e008011d10ba28010284202008012b71162801028420200000000000480b27e4114000000000005005124e10d | 1 => 0x80102c3411600000000000780e2b7c11500000000000700b289c11400000000000680925041120000000000030060b9a109008011d60bc280101ce20200000000000400406f610600000000000320023d61180000000000043fcc56011d0000000000043fdc56011b0000000000043fdc56011a0000000000043fec56011900000000000580823941120000000000070071f44110020011c20b4280103f4203008011ef0c628010252203 | 2 => 0x500c289c11400000000000500b27e4114030052fd13238040a6c20600000000000480c2ac411500000000000480c2a0c1150000000000033f2c56011f0000000000033f2c56011d0000000000033f2c56011c0000000000033f2c56011b0000000000033f2c56011a0000000000033f2c5601170080115908a080400a020300000000000500c239411200801078030080400a020300000000000480719021110000000000080122cec116 | 3 => 0x9ff2b0e11d008013ac1782801033c203008013ed19228010284202000000000003bf3c56011b0080131b13e2801033c2030080109603c080400f020400000000000300716a410c0000000000030070eb210b0000000000030060ca21090000000000038091bac10e0000000000048081da61140000000000048071b961130000000000048071b121130000000000048071a8e1120000000000068081902111008012530ee28010284202 | 4 => 0x43f9c56011a000000000004bf9c5601170000000000031ff203a116008013a71762801033c203000000000003bf5c5601170080128f1062801033c20300000000000480a1a3c10d020011bd0b2280102d6203008011e00c0280402522030080404b01e080401402050000000000031ff2c9a11e008014241a830040b24206008014241a830010a6c2060000000000033f0c56011b00000000000400715ec10b000000000004806119c109 | 5 => 0x33f3c56011d0000000000033f3c56011c0000000000033f3c56011b0000000000033f3c56011a000000000003bf3c560118000000000003bf3c560117000000000003bf4c560115000000000003bf4c5601140000000000060082504112008010be04c080400f02040000000000033f1c5601190000000000033f1c5601180000000000033f1c5601170000000000033f1c5601160000000000033f1c5601150000000000033f1c560114 | 6 => 0x8013e81902804078c2050000000000043fac56011d000000000004bfac56011a0000000000053fcc560116000000000004bfdc560119000000000004bfdc5601170000000000053f8c5601190000000000033f4c5601190000000000033f4c5601180000000000043f8c56011a0000000000043f9c5601170000000000043fac560116000000000004bfac560115000000000003bfbc56011c0000000000043fbc56011b0000000000043fbc56011a | 7 => 0x43f8c560115000000000004bf8c560115008011c20b40804046020f000000000003809256211900000000000380924de119000000000003809245a1190000000000030041f441100080109b03e0804023020800000000000480a25e611a00000000000480a2562119008011b80b00804037020c008012080d0080512d220d0080121c0d80805124e20d008012300e0080511ca20d0000000000053fbc56011c038013ed1923004077a206 | 8 => 0x8013ac1782801061c20400000000000880e2ac4115031fa3de18cd8061d1c20f031fa3d918ac0061c6420e031f93bb17e880515ec20b031f93b617c7805153420b031f93b617c8005147c20b008012c111a280103f42030080123a0e42804035a203008012530ee280402d620300000000000500a23941120080108c038080403c020d0000000000058082224111000000000005808216c1110280129e10c2804056a205008012a8110280106d4204 | 9 => 0x400a198611200000000000480a187e111008012210da2801035a203008012350e2280102d62030080127b0fe28010284202008012b7116280101cc202000000000002806244c1120080139d172280103f4203008013f7196080401cc20200000000000380b266a11a00000000000380b256211900000000000380a245a11900000000000380923d6118000000000003809235211800000000000380922ce118000000000003008203a116 | 10 => 0x8012c611c280103f420300000000000500b28fe11c00000000000500b287a11b00000000000500a277211b00000000000480a26ee11a000000000004809266a11a00801348150280402d6203008012440e8080401cc20200000000000400a175c10c000000000003808153410b000000000003806102c1090000000000038050bdc1070200117c09828040252203008012210da2804014a20200000000000480b2224111020012120d4280104ac203 | 11 => 0x500416a410c008014511ba38040e04208008014471b630040bdc207008014471b630040b24206008014381b028040844205008010b4048080401cc20500000000000280715ea10f008010cd052080403c020d0000000000028061ffc1100000000000028061f4411000000000000400b23d611800000000000380a224a1170080135c1582804033c2030080109b03e0804046020f00000000000580927e41140080136b15e28040462204 | 12 => 0x80144c1b8280104ac203008010aa0440804050021100000000000480b298211c00000000000480a27f611b00000000000480a277211b00000000000400926ee11a000000000004009266a11a000000000004009256211900000000000400824de119000000000003807224a11700000000000380721c6117008011f40c8080404b021000000000000680626741130000000000068051dd410f0000000000068051d1c10f0000000000060051c6410e | 13 => 0x80117709608040280209008010ff0660804046020f00801050020080401902060000000000009fd21c6117008012f8130280403de204008010ff0660804011420200801370160300406f62060080136615c2801078c205008012b7116280104ac203008012d5122280103f42030080132f146280402842020080105a024080402302080000000000009fb313e12100000000000080b2c9a11e008013f2194280106d4204008014241a8280403de204 | 14 => 0x80140619c28010844205008014151a22801078c205008014241a8280404e62040080143d1b22801061c204008013a21742804033c203008010b904a0804032020b008010be04c080404b02100000000000039fe27f611b0000000000039fd266a11a008013ac17828010844205008013ca184280106d4204008013de18c2801061c204008013f71962801056420400801320140280103f42030080108c0380804041020e0080127b0fe280402d6203 | _ => 0x400631b13e400409062070380531b13e380408822070300531613c30040a6c2060080131b13e280404622040080129e10c280402522030080131613c280401cc202000000000000a002da211f000000000000a002d1e11e0000000000009ff2c9a11e00000000000780520b41100000000000070051e8c10f0000000000070051dd410f000000000005804147c10b008014151a230040c942070080141f1a6280109b4206008014291aa280108fc205
  | 14 => match Nat.mod q 16 with | 0 => 0x58081ffc1100000000000058081f44110028052c611c300405ee205008012df126280404622040080129410828040284202008012d5122280401cc20200000000000500a289c1140000000000050092674113000000000005004102c1090000000000050040f74108008013a2174280106d4204031fa33914a31ff224a21700000000000800a289c11400000000000680516a410c029f932a1446004125420a0480632014040040d4c207 | 1 => 0x30013a21743004077a206008012cb11e280403de2040080136115a280401ce202008013b617c280401cc202009f54511ba90051dd420f009f54511ba88051d1c20f00801104068080405f02140000000000038081776110000000000003008166e11000000000000300613da10e000000000003006135610e00000000000300612d210d0080121c0d8280402d6203000000000004804119c109008012d0120280401cc202000000000006009216c111 | 2 => 0x8011f90ca080401cc2020000000000008092142117008011e50c2080403c020d00801087036080401402050080113107a0804028020900801127076080405f0214000000000000a0030361200000000000040050daa10a008013ed192280104ac203008014511ba2804033c2030080112c0780804037020c008010d705608040550212000000000004bf4c560118000000000005bf5c560114000000000007807244c112031f93b117a48040f74208 | 3 => 0x8010d2054080402842050080406402808040500211008010aa044080406902160080128a1042804035a203008012a8110280103f4203008012fd13228040284202008010c304e080402d020a0000000000033f1c56011e0380140119a30040bdc207008013341482804035a203008011e00c0280402d6203008011f90ca280402522030080108c0380804014020500000000000300815ea10f00000000000500b239411200000000000500b2224111 | 4 => 0x280620b41100000000000008061f441100000000000008071a8e11200801104068080401902060080405f026080404b02100080112207408040230208000000000006bfbc56011400000000000580513c410a0580736115a50040f742080300535215430040a6c20602801352154300409b420600801348150280106d4204008013571562801061c204008012d51222804025220300801307136280401ce20200801064028080401e0207 | 5 => 0x380d2da211f00000000000300c2c9a11e000000000002805187e111000000000002801033c10300801122074080400f02040000000000088122cec1160000000000088102c3411600000000000780b289c11400000000000780a27e411400000000000780a272c113000000000007809267411300000000000780925bc113008012df126280103f420300801384168280401cc202008010c304e080400f02040000000000028062394112 | 6 => 0x28011a40a8300403de204028011ae0ac280104ac20300000000000500f27e411400000000000480c267411300000000000480b25041120200126c0f8280403de204008011ef0c6080401402050000000000033fac5601180000000000033fac5601170000000000033fbc5601160000000000030092674113000000000003008244c112008013a217428010284202008011c20b4080400f020400000000000380f2eaa11f00000000000380e2e2611f | 7 => 0x8014511ba30040bdc20700801384168280104ac203008010c304e080404b02100000000000063f5c560114031f93b117a7805153420b031f93841686804130c20a031f937f1666004125420a041f937516248040e04208008011cc0b80804011420200000000000480d1a3c10d00000000000480c244c11200000000000480b2394112028011fe0cc30040462204008012670f62801028420200804037016080400a02030000000000058040906107 | 8 => 0x801127076080402302080000000000030091c1a1130000000000030071a0a112000000000003007187e111008012260dc08050284202008010e105a080401e0207008011900a0080403c020d000000000000809245a1190080114008008040640215008010e605c080404b02100080144c1b82804035a2030080134d1520805033c2030000000000050052504112000000000005005244c1120000000000050041a3c10d0000000000048040e2e10a | 9 => 0x70061f441100000000000068051c6410e000000000006005175c10c00000000000580413c410a008013a21742804035a2030000000000031ff2c1611e0000000000031fe2b9211d0000000000031fe2b0e11d0000000000031fe2a8a11d0000000000098081d221140000000000088062504112008013d41883004077a2060080140b19e280105642040000000000030081986112000000000003008187e111000000000002807166e110 | 10 => 0x6bf9c5601180000000000039fe224a1170080129e10c280103f42030080133e14c280401cc202008012a8110280402d620300801055022080400c62030080108c038080402d020a00000000000580c2954114008012b7116280402d620300801370160300408fc205008012cb11e280402d6203008010a5042080401402050080108c0380804037020c000000000000beec560118008012210da080406902160080123a0e40805166e210 | 11 => 0x29f93701608005130c20a029f936b15e7805125420a029f936615c7005119c209031f935c15860040f74208031f935715658040ebc208028012801002804035a203008012da124280401ce202008011900a0080400f02040080118609c0804032020b0080110e06c080404b0210000000000000809266a11a0080110e06c080402d020a00801104068080406e021700000000000e808244c1120080129910a280402d6203008010820340804037020c | 12 => 0x20012b2114280106d42040000000000028061eae115008012df1262801061c204008010af046080401902060880d3251427805130c20a029f93201407005125420a029f93201407005119c20903005302134300408fc205028012ee12c280106d42040080130713628010564204008010fa064080400f020400000000000380a27f611b00801384168280108fc2050080138916a280405ee2050080405a024080101e020700000000000480d289c114 | 13 => 0x63f4c5601150000000000073f4c560114008012e912a280104ac2030080136b15e2804028420200801122074080401cc20200000000000380b1ffc1100000000000030081d1c10f0000000000030081c6410e0000000000030081bac10e028011a90aa300403de20400000000000500f20b4110020011fe0cc280403de204028011e50c2280403de204020011ef0c62804035a2030080123a0e42801028420200000000000580410e4109 | 14 => 0x280137016030040a6c20600801370160300409b42060080135c1582801078c2050080136615c280106d42040080129e10c280403de204008012f312e2801033c2030000000000048082352118008013e318e2804033c203008014601c0280104ac20300801375162080403f42030080115e08c080403c020d0080109603c080505a02130000000000043f3c56011f000000000004bf3c5601180000000000053f3c560118000000000005bf3c560116 | _ => 0x8092fb21200000000000043fdc56011d0000000000043fec56011b00801320140280402d62030080134d1522801033c203008013de18c280401cc2020080110e06c080401cc2020080111306e080405002110080126c0f80804011420200000000000380a256211900000000000080821c61170000000000008082142117008010be04c0804037020c0000000000029fe22ce1180300637a16448040a0e2080300637a16440040d4c207
  | _ => match Nat.mod q 16 with | 0 => 0x480e1ffc110020011e00c0280402d6203008011f40c82801033c2030080123a0e4280101ce20200000000000500a1dd410f040072a310e48040b24206000000000004400c560117000000000004401c560115000000000004400c560115000000000004401c560114008012e912a280102842020080132a144280101cc20200000000000080a31c2121000000000000809313e12100000000000080930ba1210000000000008093036120 | 1 => 0x4804130c10a008013a71762804061c204008014101a0280403f42030000000000039fe277211b0000000000039fc23521180000000000039fc22ce118000000000006bf1c56011400801384168280106d42040080139316e2804046220400000000000400a198410d008012760fc2801028420200801050020080400a020303807a490ea4004077a206040041a90aa480506f6206038041a90aa4804067220500000000000481120b4110 | 2 => 0x600a272c113000000000007009272c11300000000000700926741130000000000078061d1c10f031f936115a5804102c209008010a50420804028020900000000000580b266a11a000000000005009245a11900000000000500923d611800000000000480821c6117000000000004808214211700000000000480820be1160000000000040071e2a11500000000000380a28fe11c00000000000380926ee11a008014291aa28010564204 | 3 => 0x8011d10ba2801033c203040041cc0b848050672205030011c70b6300403de204020011db0be280103f4203008012080d0280401ce202050082c611c50040c942070280120d0d22804035a2030000000000008072c9a11e000000000005402c56011a000000000005401c56011a000000000005c02c560119039fa36615c5402c5602180080129e10c280402d62030080128f106080401142020080128a1042801033c203008012170d6280104ac203 | 4 => 0x80a298211c000000000000804216c111008011a90aa0804041020e008010fa064080405a02130000000000039ff287a11b0000000000031fb21c6117008013ed192280405ee205008013fc1982801078c2050080130c1382801061c2040000000000028071f441100000000000028071e8c10f0000000000028071dd410f000000000002806181410c00000000000480a1af410e008011d10ba280402d6203008011ea0c42801033c203 | 5 => 0x8010780300804046020f008011e00c02804035a203008011f40c8280402d6203000000000003bf7c560118000000000003bf8c5601150080131613c2804061c2040080133e14c2804035a2030080136115a280103f420300000000000500a1e2a11500000000000500a1da61140000000000048081a8e112000000000005007187e111000000000005004119c1090080135715630040b242060080128a104280403de204008012df12628040252203 | 6 => 0x8012f8130280402522030080132f1462801028420200000000000300c2a8a11d00000000000300c2a0611c00000000000300b298211c00000000000300b28fe11c00000000000300a287a11b00000000000300a27f611b0080143d1b2280104ac20300801172094080400f020400000000000380c272c11300000000000380b267411300000000000380a25bc113008012f312e280402d62030080134314e280401ce202008011b80b0080400f0204 | 7 => 0x280712d210d000000000002807124e10d00000000000280711ca10d0000000000028060f3610b008011fe0cc280101ce202008012260dc2801014a202040041900a0500506f620603807a5d0f24804077a206000000000005011216c1110380724e0ec4004077a206028011b30ae280104ac203028011e00c0300403de2040000000000040132a0c115000000000004010295411400000000000400e289c114028012350e2280403de204 | 8 => 0x7005175c10c00000000000700515ec10b000000000007005153410b008013d918a280106d42040080140619c280105642040080139d1722804028420200801087036080403c020d000000000005bfac5601170000000000063fac560116031f93d918ab8061ffc210029f53d418898051af420e008012e4128280402d6203008010b904a080400f020400000000000300a15ea10f000000000003009156610f00000000000300914e210f | 9 => 0x9fe24de1190000000000009fd23521180080131b13e280403f4203008010e605c08040500211000000000003bf5c56011a008010dc058080403c020d008010cd05208040280209008011720940804046020f000000000004bf4c5601160000000000068072504112000000000006807244c11200000000000680722dc1110000000000080061f441100000000000080061e8c10f0000000000080061dd410f000000000007005181410c | 10 => 0x80110906a0804014020500000000000500f2954114008012ad1122804025220300801320140280101cc20200000000000400d2954114000000000008805130c10a028012260dc280104ac2030000000000050102cec11600000000000500d2b7c11500000000000500b2a0c1150080110e06c080400f02040000000000043f7c56011d039f93a7176580410e4209028013981702801061c204008010a0040080402302080080110906a08040500211 | 11 => 0x6008244c1120000000000060061d1c10f0000000000060061bac10e0080138916a2804056a20500000000000600826741130000000000053f9c56011b000000000005bfac560118008012e41282804035a2030080132f1462804033c2030080107302e080400a020303807aee12c48040bdc20700000000000500f216c111050082941085004098a2070480728f106480408822070400728f10640040b24206008012300e0280101ce202 | 12 => 0x801370160280103f42030080107d0320804041020e00000000000580a22dc11100000000000680a2224111008012851022804025220300801370160080401cc2020080106e02c080400f02040000000000009fc1eae1150000000000009fc1e2a115000000000005809289c1140080136b15e280106d4204008012f81302801033c203000000000004808203a1160000000000040061c9e114000000000003804103e10c0000000000038040fba10b | 13 => 0x600b29541140280138e16c300409b42060000000000053f5c56011900000000000780722dc111000000000005805222411100000000000500520b41100080113607c0804041020e008010eb05e080405a0213000000000000beec560121000000000003a012f2e120000000000003a002eaa11f000000000003a002e2611f0000000000039ff2da211f0000000000039ff2d1e11e00000000000880625bc1130000000000080062504112 | 14 => 0x8011e50c20804046020f000000000003bf2c56011f000000000004bf2c5601160000000000063f3c56011400000000000300817fa11100801325142280403f4203008012f813030040672205028012df12630040844205008012fd1322801061c2040080123a0e4280403de2040080128010028040252203008012ad112280401ce202008012f312e280401cc202008010dc058080400f020400000000000700f2c3411600000000000680c2ac4115 | _ => 0x40071a0a112000000000004005114610c000000000005807198410d00000000000500615ec10b030052760fc30040844205028052760fc3004056a205008011fe0cc280402d62030080123f0e6280401ce202008010e105a080401402050080121c0d808040284202000000000004808245a1190000000000040061e2a1150000000000040041bac10e0000000000040041af410e0000000000040041a3c10d
private def wPow88 (r : Nat) : Nat := match r with | 0 => 1 | 1 => 309485009821345068724781056 | 2 => 95780971304118053647396689196894323976171195136475136 | 3 => 29642774844752946028434172162224104410437116074403984394101141506025761187823616 | 4 => 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496 | 5 => 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776 | 6 => 878694100496718043517683302282418331810487718418343092402491322775749527474899974671687634004666183037093927858109549828751614463963730408009475621262727315456 | 7 => 271942652322184754529069161754863937192751676276240344678115398758606622648756348282451201159797394262471336696958208519857448620878186106577674229128492724195241610667721328144244801536 | 8 => 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415219631727501698851483408310916002940861810045036330430093599283578738055113571066620126149163476340692027772502016 | 9 => 26046931378436930758124421057504913270096712196546516251547882077203270460225125279380594534654508948214569963255598595491753131461403769845169359579417304867559209294976619368996399554343023534097519594280807038990979484521392426918608896 | 10 => 8061134813471454564702450331367746071149403778627342561766978592325956765086744071570087522699847227396765060321916636335485039665263146015175460486800225477728068298324662539195732386420081192825687147647265448061340763744378078290380812053940375922997109693874176 | 11 => 2494800386918399764570465891296048207584314075544321926878184053046514864836205082231197456865794626361678058555240619054965547485491992075923964747856039275400007091188857095646922151805453733978316695930679904991663513068901087986111069085560055196883901133594695052052948119037930012409856 | 12 => 772103322247736428651791941524190166662432288223808740069966728315087660095197093551484618001698015194652854401843307157096133183997320086925557708514169730840749451738610692460887556999562135090788908685580234789131193097780962748024381086918485856402626253175196722230275782071039209488625822100242638638716536487936 | 13 => 238954404268933865125126537965647370348186772435315621289825771761405069515984212194479937258429577313733767604974644713064293001386859963477865690977385256586189347544846179894960090613343571873484581297429015320656710070604819135113469266235546964237890007694823296373534385169983015617629084799101278271338071223315759934627648900036785340416 | 14 => 73952806152024657265011173929025897696584921783843248059889051762664337699059731065263459312094512546610911939767738998280205224832595440234256803120710236235340527666360943795873931702982300965295503804580973019338995848297802232216913163998400621975778427137350667156130275152948567585058191524829274512221873452255781849563465154693154758752470818235282386160027959296 | _ => 22887284938275379073209001944560169611929137396978668814608196807031392776549938648262339691500354539503646589633113173840851767105740132664250646048705771830098383652912755875857220772151415816628698134316768331523398899772776081053773352091912730257472439115608827157692806508708024861680712012162352175782227152815794998426659903118578601580222388253563534789792422132536641073139201456079896576
private def lnW {α : Type} (x : Nat) (f : Nat → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
private def wShapeAt (idx : Nat) : Nat :=
  Nat.mod (Nat.div (wShapeChunk (Nat.div idx 16)) (wPow88 (Nat.mod idx 16))) 309485009821345068724781056
private def decWFast (lo hi hdr eps : Nat) : Window :=
  lnW (Nat.mod hdr 16384) fun l =>
  lnW (if Nat.ble 16384 (Nat.mod hdr 32768) then l else Nat.mul (Nat.sub hi 1) 40) fun r =>
  lnW (Nat.mod (Nat.div hdr 32768) 2048) fun f =>
  lnW (Nat.mod (Nat.div hdr 67108864) 64) fun g =>
  ⟨lo, hi, l, r, eps, f, g⟩
private def decIvsFast {α : Type} (hi : Nat) : Nat → Nat → Nat → (List Window → Nat → α) → α
  | 0, _, x, k => k [] x
  | 1, lo, x, k =>
    lnW (Nat.mod x 4294967296) fun hdr =>
    lnW (Nat.div x 4294967296) fun x1 =>
    lnW (Nat.mod x1 1099511627776) fun eps =>
    lnW (Nat.div x1 1099511627776) fun x2 =>
    k [decWFast lo hi hdr eps] x2
  | n + 2, lo, x, k =>
    lnW (Nat.mod x 4294967296) fun hdr =>
    lnW (Nat.div x 4294967296) fun x1 =>
    lnW (Nat.mod x1 1099511627776) fun eps =>
    lnW (Nat.div x1 1099511627776) fun x2 =>
    lnW (Nat.mod x2 256) fun b =>
    lnW (Nat.add b 1) fun b1 =>
    lnW (Nat.div x2 256) fun x3 =>
    decIvsFast hi (n + 1) b1 x3 fun rest xf =>
      k (decWFast lo b hdr eps :: rest) xf
def foldW (hi : Nat) : Nat → Nat → List (List Window)
  | 0, _ => []
  | m + 1, x =>
    let tag := Nat.mod x 4
    if Nat.beq tag 0 then
      lnW (Nat.mod (Nat.div x 4) 16) fun lo =>
      lnW (Nat.div x 64) fun x' =>
      [⟨lo, hi, 0, 0, 1, 0, 0⟩] :: foldW hi m x'
    else if Nat.beq tag 1 then
      lnW (wShapeAt (Nat.mod (Nat.div x 4) 4096)) fun a =>
      lnW (Nat.mod a 256) fun lo =>
      lnW (Nat.mod (Nat.div a 8192) 4294967296) fun hdr1 =>
      lnW (Nat.div x 16384) fun x1 =>
      lnW (Nat.mod x1 1099511627776) fun eps1 =>
      lnW (Nat.div x1 1099511627776) fun x2 =>
      if Nat.beq (Nat.mod (Nat.div a 256) 32) 1 then
        [decWFast lo hi hdr1 eps1] :: foldW hi m x2
      else
        lnW (Nat.mod (Nat.div a 35184372088832) 256) fun b =>
        lnW (Nat.add b 1) fun b1 =>
        lnW (Nat.mod (Nat.div a 9007199254740992) 4294967296) fun hdr2 =>
        lnW (Nat.mod x2 1099511627776) fun eps2 =>
        lnW (Nat.div x2 1099511627776) fun x3 =>
        [decWFast lo b hdr1 eps1, decWFast b1 hi hdr2 eps2] :: foldW hi m x3
    else
      lnW (Nat.mod (Nat.div x 1024) 32) fun cnt =>
      if Nat.beq cnt 0 then
        lnW (Nat.mod (Nat.div x 4) 32) fun lo =>
        lnW (Nat.div x 128) fun x' =>
        [⟨lo, hi, 0, 0, 1, 0, 0⟩] :: foldW hi m x'
      else
        lnW (Nat.mod (Nat.div x 4) 256) fun lo =>
        lnW (Nat.div x 32768) fun x1 =>
        decIvsFast hi cnt lo x1 fun ws x' =>
          ws :: foldW hi m x'

end Pine71.Tests
end

section
-- ShortCost

set_option autoImplicit false

section ShortCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.ShortCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 7619 3284 3284
def headroom (n g : ℕ) := n ≤ 6915 ∨ g ≤ 3284-notch (7619-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 3284 3284 5684 x
def newFee (x : Shape) :=
  if x.degree ≤ 6915 then old x else
  max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 5684-(x 0+3*(3284-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 704).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (1642-j)

def point (i j d s : ℕ) : Shape :=
  vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 704 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (1642-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 704) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (point i j d s).degree = 7619-i ∧ ord (point i j d s)=3284-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=3284-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 4335-i+s+j+(3284-s-2*j+d)+(j-2*d)+d=7619-i ∧
    3284-s-2*j+d+2*(j-2*d)+3*d=3284-s ∧
    3284-s-2*j+d+(j-2*d)+d=3284-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨7619-(7619-i),j-2*d+2*d,d,3284-(3284-s)⟩ : Tag) = _
  rw [show 7619-(7619-i)=i by omega,show j-2*d+2*d=j by omega,
    show 3284-(3284-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 3284
  omega

theorem covered (hx : x ∈ allBox) (ht : 6915 < x.degree)
    (hj : x 2+2*x 3 < notch (7619-x.degree)) (hs : 3284-ord x < 1642-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (7619-x.degree)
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
  have hw := (entry.mp (show x ∈ entries 7619 3284 3284 by rwa [allBox] at hx)).2.1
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
    have hn := notch_hi (7619-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (7619-x.degree)
    · have hs : 1642-(x 2+2*x 3) ≤ 3284-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 704) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=4335-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 7619-(7619-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬7619-i ≤ 6915)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (8947782165515:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 704, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (1642-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    8947782165515 + ∑ x ∈ kept, newFee x ≤ cost 7619 3284 3284 5684 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 7619 3284 3284 5684 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Pine71.Contact.ShortCut
end
end ShortCost

section ShortBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.ShortCut
open Pine71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 6915 then 0 else n-(3284-notch (7619-n))
def tiles := kept

theorem tile : x ∈ tiles ↔ x.degree ≤ 7619 ∧ ord x ≤ 3284 ∧
    x 3 ≤ 3284 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 3284 3284 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 3284 → d ≤ 3284 →
      h < Tickets.fee 3284 3284 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 6915 ∨ i = q-(3284-notch (7619-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 7619 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 7619 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 3284 3284 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 7619) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 7619-(a+b+c+d) ≤ 7619-(i+b+c+d) by omega)) 3284)))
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

theorem collect_physical : collect k d n ≤ physical k 7619 3284 3284 d n := by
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
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 7619 3284 3284 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 7619 3284 3284 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)


/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 5684 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega

theorem saving : bill 5684 + 8947782165515 ≤ cost 7619 3284 3284 5684 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 7619 3284 3284 d n + 3*columns 7556 1199 1199 d n +
      3*columns 7483 1128 1128 d n +
      3*columns 7399 1047 1047 d n +
      3*columns 7302 952 952 d n +
      3*columns 7190 842 842 d n +
      3*columns 7062 713 713 d n +
      3*columns 6915 556 556 d n +
      Fintype.card ι * 8947782165515 ≤
    3*columns 7619 1199 1199 d n +
      3*columns 7556 1128 1128 d n +
      3*columns 7483 1047 1047 d n +
      3*columns 7399 952 952 d n +
      3*columns 7302 842 842 d n +
      3*columns 7190 713 713 d n +
      3*columns 7062 556 556 d n +
      Fintype.card ι * cost 7619 3284 3284 5684 +
      finrank k (vault pin msg 5684 7619 3284 3284 d n) := by
  have he := estimate pin msg 5684 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 3284 ≤ 7556) (by decide : 7556 ≤ 7619)
    (by decide : 2084+1199+1=3284) d n
  have hl1 := lost_bound (by decide : 3284 ≤ 7483) (by decide : 7483 ≤ 7556)
    (by decide : 2155+1128+1=3284) d n
  have hl2 := lost_bound (by decide : 3284 ≤ 7399) (by decide : 7399 ≤ 7483)
    (by decide : 2236+1047+1=3284) d n
  have hl3 := lost_bound (by decide : 3284 ≤ 7302) (by decide : 7302 ≤ 7399)
    (by decide : 2331+952+1=3284) d n
  have hl4 := lost_bound (by decide : 3284 ≤ 7190) (by decide : 7190 ≤ 7302)
    (by decide : 2441+842+1=3284) d n
  have hl5 := lost_bound (by decide : 3284 ≤ 7062) (by decide : 7062 ≤ 7190)
    (by decide : 2570+713+1=3284) d n
  have hl6 := lost_bound (by decide : 3284 ≤ 6915) (by decide : 6915 ≤ 7062)
    (by decide : 2727+556+1=3284) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 7619 3284 3284 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 7619 3284 7556 2084 ∪
      skipped 7556 3284 7483 2155 ∪
      skipped 7483 3284 7399 2236 ∪
      skipped 7399 3284 7302 2331 ∪
      skipped 7302 3284 7190 2441 ∪
      skipped 7190 3284 7062 2570 ∪
      skipped 7062 3284 6915 2727 := by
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
  have hm1 := sum_union_le (skipped 7619 3284 7556 2084)
    (skipped 7556 3284 7483 2155) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155)
    (skipped 7483 3284 7399 2236) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236)
    (skipped 7399 3284 7302 2331) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331)
    (skipped 7302 3284 7190 2441) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441)
    (skipped 7190 3284 7062 2570) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441 ∪ skipped 7190 3284 7062 2570)
    (skipped 7062 3284 6915 2727) (fun x => n-d*x.degree)
  omega

end Pine71.Contact.ShortCut
end
end ShortBridge
end
