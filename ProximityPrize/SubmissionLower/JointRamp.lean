import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.Arc030
set_option linter.all false
set_option Elab.async false

section AgMerge_JointBridge
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 288. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 288-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 190 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 190 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 229 98 27).filter
  (fun x => x 2 + x 3 ≤ 43 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 229 ∧ ord x ≤ 98 ∧
    x 3 ≤ 27 ∧ x 2 + x 3 ≤ 43 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 98 27 43 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 229) (hw : b+2*c+3*d ≤ 98)
    (hd : d ≤ 27) (hc : c+d ≤ 43) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 98 → d ≤ 27 → c+d ≤ 43 →
      h < Tickets.Joint.fee 98 27 43 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 190 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 229 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 229 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Joint.fee 98 27 43 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 229) (hw : b+2*c+3*d ≤ 98)
    (hd : d ≤ 27) (hc : c+d ≤ 43) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 229) (hw : b+2*c+3*d ≤ 98)
    (hd : d ≤ 27) (hc : c+d ≤ 43) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 229) hw hd hc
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

theorem collect_physical : collect k d n ≤ physical k 229 98 27 d n := by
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
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 229 98 27 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 229 98 27 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ vault pin msg m 229 98 27 d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m 229 98 27 d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Aster71.Contact.JointSeed
end
end AgMerge_JointBridge

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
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
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (191-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (191-(b+c+d)),Tickets.Joint.fee 98 27 43 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Aster71.Contact.JointSeed
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- Above degree 190 the edge n + b + c + d = 288 cuts each row once. -/
def tailLen (g : ℕ) := min (229-190) (98-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 43 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 98 →
      row b c d = ∑ i ∈ range (191-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 98 27 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 43
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 191-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 229+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 229+1-(b+c+d)) :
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
  ramp (q-(b+c+d)*p) p (191-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 98 27 (clipped (rowArea p q)) = heightSum p q := by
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
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 288 (98-g) r f u -
    reverseRamp (m+2*g) 288 (98-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 98) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (191-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 98-(b+2*c+3*d)
  let f := 43-(c+d)
  let r := min (27-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 288 (98-g) r f u - reverseRamp (m+2*g) 288 (98-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 98-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 98 := by unfold g;omega
  let i := 98-g-1-j
  let a := 191-g+j
  have he : a+b+c+d=191+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(191+j)-288 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(191+j)-288) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (27-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [charge,deg_eq]
  change m+2*g+i-(288+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 98 27 43 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(191+j)-288)+i=288 := by unfold i; omega
  generalize Tickets.pairedGain i b c s (27-d) f = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 98 27 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 98 27 43 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 27 then
    loop (fun c => loop (fun b => g b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1) else 0
def capacity := clipped (rowArea 132040 (170*178353))
def demand := clipped (rowBill 170)

end Aster71.Contact.JointSeed
end
end JointRows

section JointValuesFast
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Aster71.Contact.JointSeed

@[inline] private def jvMin (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

@[inline] private def jvMax (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => y | false => x

@[inline] private def jvRamp (m s n : ℕ) : ℕ :=
  let j := jvMin n (m / s + 1)
  (2 * j * m - j * (j - 1) * s) / 2

@[inline] private def jvClippedRamp (m n r f u : ℕ) : ℕ :=
  let l := jvMin n (jvMin r (u / 3) + 1)
  let h := jvMin n (jvMax l (jvMin f ((u - r) / 2) + 1))
  let j := jvMin n (jvMax h (u - (f + r) + 1))
  jvRamp m 4 l + jvRamp (m - r - 3 * l) 3 (h - l) +
    jvRamp (m - (f + r) - 2 * h) 2 (j - h) + jvRamp (m - u - j) 1 (n - j)

@[inline] private def jvReverseRamp (m z n r f u : ℕ) : ℕ :=
  let l := jvMin n (jvMin r (u / 3) + 1)
  let h := jvMin n (jvMax l (jvMin f ((u - r) / 2) + 1))
  let j := jvMin n (jvMax h (u - (f + r) + 1))
  jvRamp (m - z) 2 l + jvRamp (m - z - r - l) 1 (h - l) +
    (j - h) * (m - z - (f + r)) + jvRamp (m + n - 1 - z - u) 1 (n - j)

@[inline] private def jvCapRow (b c d : ℕ) : ℕ :=
  let g := b + c + d
  let tl := jvMin 39 (98 - g)
  jvRamp (30320010 - g * 132040) 132040 (191 - g + tl)

@[inline] private def jvDemRow (b c d : ℕ) : ℕ :=
  let g := b + c + d
  let s := 98 - (b + 2 * c + 3 * d)
  let f := 43 - (c + d)
  let r := jvMin (27 - d) f
  let u := jvMin
    (jvMin (jvMin (jvMin (3 * s) (2 * s + r)) (jvMin (s + b + c) (s + b + r)))
           (jvMin ((6 * s + 3 * b) / 4) ((4 * s + 2 * b + r) / 3)))
    (jvMin (s + f + r) ((2 * s + b + f + r) / 2))
  let ng := 98 - g
  let tl := jvMin 39 ng
  let base := jvClippedRamp 170 (191 - g) r f u
  let edge :=
    jvReverseRamp (170 + 2 * g) 288 ng r f u -
      jvReverseRamp (170 + 2 * g) 288 (ng - tl) r f u
  base + edge

private def jvLoopB (f : ℕ → ℕ → ℕ → ℕ) (c d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => jvLoopB f c d b (acc + f b c d)

private def jvLoopC (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    match Nat.ble (c + d) 43 with
    | true => jvLoopC f d c (acc + jvLoopB f c d (98 - 3 * d - 2 * c + 1) 0)
    | false => jvLoopC f d c acc

def fastSubtotalCap (d : ℕ) : ℕ :=
  match Nat.ble d 27 with
  | true => jvLoopC jvCapRow d ((98 - 3 * d) / 2 + 1) 0
  | false => 0

def fastSubtotalDem (d : ℕ) : ℕ :=
  match Nat.ble d 27 with
  | true => jvLoopC jvDemRow d ((98 - 3 * d) / 2 + 1) 0
  | false => 0

private theorem jvMin_eq (x y : ℕ) : jvMin x y = min x y := by
  dsimp only [jvMin]; cases h : Nat.ble x y
  · rw [min_eq_right]
    have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    omega
  · rw [min_eq_left (Nat.ble_eq.mp h)]

private theorem jvMax_eq (x y : ℕ) : jvMax x y = max x y := by
  dsimp only [jvMax]; cases h : Nat.ble x y
  · rw [max_eq_left]
    have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    omega
  · rw [max_eq_right (Nat.ble_eq.mp h)]

private theorem jvRamp_eq (m s n : ℕ) : jvRamp m s n = ramp m s n := by
  dsimp only [jvRamp, ramp]; rw [jvMin_eq]

private theorem jvClippedRamp_eq (m n r f u : ℕ) : jvClippedRamp m n r f u = clippedRamp m n r f u := by
  dsimp only [jvClippedRamp, clippedRamp]; simp only [jvMin_eq, jvMax_eq, jvRamp_eq]

private theorem jvReverseRamp_eq (m z n r f u : ℕ) : jvReverseRamp m z n r f u = reverseRamp m z n r f u := by
  dsimp only [jvReverseRamp, reverseRamp]; simp only [jvMin_eq, jvMax_eq, jvRamp_eq]

private theorem jvCapRow_eq (b c d : ℕ) : jvCapRow b c d = rowArea 132040 (170*178353) b c d := by
  dsimp only [jvCapRow, rowArea, tailLen]
  rw [show 170*178353 = 30320010 from by decide +kernel, jvRamp_eq, jvMin_eq]

private theorem jvDemRow_eq (b c d : ℕ) : jvDemRow b c d = rowBill 170 b c d := by
  dsimp only [jvDemRow, rowBill, baseFee, edgeFee, tailLen, Tickets.limit]
  rw [jvClippedRamp_eq, jvReverseRamp_eq, jvReverseRamp_eq]; simp only [jvMin_eq]

private theorem jv_loop_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    loop f n = loop g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [loop]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem jv_loop_zero (n : ℕ) : loop (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ k ih => simp [loop, ih]

private theorem jvLoopB_eq (f : ℕ → ℕ → ℕ → ℕ) (c d n acc : ℕ) :
    jvLoopB f c d n acc = acc + loop (fun b => f b c d) n := by
  induction n generalizing acc with
  | zero => simp [jvLoopB, loop]
  | succ k ih => rw [jvLoopB, ih, loop, Nat.add_assoc]; congr 1; exact Nat.add_comm _ _

private theorem jvLoopC_eq (f : ℕ → ℕ → ℕ → ℕ) (d n acc : ℕ) :
    jvLoopC f d n acc = acc + loop (fun c => loop (fun b => clipped f b c d) (98-3*d-2*c+1)) n := by
  induction n generalizing acc with
  | zero => simp [jvLoopC, loop]
  | succ c ih =>
    dsimp only [jvLoopC]; cases h : Nat.ble (c + d) 43 <;> dsimp only
    · have hgt : ¬ c + d ≤ 43 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
      rw [ih]; conv_rhs => rw [loop]
      have h0 : loop (fun b => clipped f b c d) (98-3*d-2*c+1) = 0 :=
        (jv_loop_congr fun b _ => by simp [clipped, hgt]).trans (jv_loop_zero _)
      rw [h0, Nat.add_zero]
    · have hle : c + d ≤ 43 := Nat.ble_eq.mp h
      rw [ih, jvLoopB_eq, Nat.zero_add]; conv_rhs => rw [loop]
      rw [Nat.add_assoc]
      congr 1; rw [Nat.add_comm _ (loop (fun b => clipped f b c d) _)]
      congr 1; exact jv_loop_congr fun b _ => by simp [clipped, hle]

private theorem subtotal_eq_jvLoopC (row : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hrow : ∀ b c d, f b c d = row b c d) (d : ℕ) :
    subtotal (clipped row) d = match Nat.ble d 27 with
      | true => jvLoopC f d ((98 - 3 * d) / 2 + 1) 0
      | false => 0 := by
  unfold subtotal
  cases h : Nat.ble d 27 <;> dsimp only
  · have hgt : ¬ d ≤ 27 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    simp [hgt]
  · have hle : d ≤ 27 := Nat.ble_eq.mp h
    rw [if_pos hle, jvLoopC_eq, Nat.zero_add]
    refine jv_loop_congr fun c _ => jv_loop_congr fun b _ => ?_
    dsimp only [clipped]; split <;> [exact (hrow b c d).symm; rfl]

theorem subtotal_cap_fast (d : ℕ) : subtotal capacity d = fastSubtotalCap d := by
  unfold capacity fastSubtotalCap
  exact subtotal_eq_jvLoopC _ jvCapRow jvCapRow_eq d

theorem subtotal_dem_fast (d : ℕ) : subtotal demand d = fastSubtotalDem d := by
  unfold demand fastSubtotalDem
  exact subtotal_eq_jvLoopC _ jvDemRow jvDemRow_eq d

end Aster71.Contact.JointSeed
end JointValuesFast
