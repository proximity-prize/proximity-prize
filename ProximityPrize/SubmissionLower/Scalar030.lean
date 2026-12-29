import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.Scalar029
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
open Aster71

section
noncomputable section
open Aster71
namespace Scalar7109.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Above the base degrees retain a nonincreasing cap on the last three exponents.
At a fixed degree this is equivalent to reserving a minimum first exponent.
This condition is preserved under translations in the first variable. -/
def topCap (n : ℕ) :=
  if n ≤ 83 then 36 else if n ≤ 85 then 34 else if n ≤ 87 then 32 else if n ≤ 89 then 30 else if n ≤ 91 then 28 else if n ≤ 93 then 26 else 24

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  split_ifs <;> omega
def offset (n : ℕ) := if n ≤ 81 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 81 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 95 39 10).filter
  (fun x => x 2 + x 3 ≤ 16 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 95 ∧ ord x ≤ 39 ∧
    x 3 ≤ 10 ∧ x 2 + x 3 ≤ 16 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Aster71.Tickets.Joint.fee 39 10 16 (m-i) (x 0-i) (x 1) (x 2) (x 3)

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

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 95) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 10) (hc : c+d ≤ 16) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 39 → d ≤ 10 → c+d ≤ 16 →
      h < Aster71.Tickets.Joint.fee 39 10 16 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 81 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 95 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 95 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < Aster71.Tickets.Joint.fee 39 10 16 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Aster71.Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 95) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 10) (hc : c+d ≤ 16) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 95) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 10) (hc : c+d ≤ 16) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 95) hw hd hc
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
def availability (d n : ℕ) (x : Shape) :=
  if x.degree = 95 ∧ x 2+x 3 < 3 then 0 else n-d*x.degree

def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (availability d n)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,availability d n x
instance collect_finite : Module.Finite k (collect k d n) := Aster71.Contact.space_finite

theorem collect_physical : collect k d n ≤ physical k 95 39 10 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  refine ⟨(mem_filter.mp ha).1,?_⟩
  unfold availability at hb
  split at hb <;> omega

theorem collect_band {F : Form k} (h : F ∈ collect k d n) : bandMax F ≤ 282 := by
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨ht,hc⟩ := series_mem.mp h x hx
  have hd := (tile.mp ht).1
  have hw := band_eq x
  unfold availability at hc
  split at hc <;> omega

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 95 39 10 d n ⊓ collect k d n : Submodule k (Form k)) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=(vault pin msg m 95 39 10 d n ⊓ collect k d n)) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => ⟨mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩,hG⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ (vault pin msg m 95 39 10 d n ⊓ collect k d n),F ≠ 0 := by
  by_contra! he
  have hz : (vault pin msg m 95 39 10 d n ⊓ collect k d n) = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Scalar7109.Contact.JointSeed
end

end

section
noncomputable section
open Aster71
namespace Scalar7109.Contact.JointSeed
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

def baseFee (m b c d : ℕ) :=
  let s := 39-(b+2*c+3*d)
  let f := 16-(c+d)
  let r := min (10-d) f
  let u := min (Aster71.Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (82-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (82-(b+c+d)),Aster71.Tickets.Joint.fee 39 10 16 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Aster71.Tickets.Joint.fee,Aster71.Tickets.Joint.saved,Aster71.Tickets.pairedGain,Aster71.Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end Scalar7109.Contact.JointSeed
end
end

section
noncomputable section
open Aster71
namespace Scalar7109.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

abbrev ExtraFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def chunk (extra : ExtraFn) (b c d n v l : ℕ) :=
  if b+c+d ≤ v then extra b c d n v l else 0

def clipped (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn) (b c d : ℕ) :=
  if c+d ≤ 16 then
    base b c d +
      chunk extra b c d 82 36 2 +
      chunk extra b c d 84 34 2 +
      chunk extra b c d 86 32 2 +
      chunk extra b c d 88 30 2 +
      chunk extra b c d 90 28 2 +
      chunk extra b c d 92 26 2 +
      chunk extra b c d 94 24 2
  else 0

def validSegment (n v l : ℕ) : Prop := v ≤ n ∧ 81 < n ∧ ∀ j<l, topCap (n+j) = v
def extendsRows (F : Shape → ℕ) (extra : ExtraFn) : Prop :=
  ∀ b c d n v l, validSegment n v l → b+c+d ≤ v →
    extra b c d n v l = ∑ j ∈ range l, F (vec (n-(b+c+d)+j) b c d)

theorem count_rows (F : Shape → ℕ) (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn)
    (hs : ∀ b c d, base b c d = ∑ i ∈ range (82-(b+c+d)),F (vec i b c d))
    (he : extendsRows F extra) :
    rows 39 10 (clipped base extra) = ∑ x ∈ tiles,F x := by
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
    rw [show 95+1-(b+c+d)=94-(b+c+d)+2 by omega,sum_range_add,
        show 94-(b+c+d)=92-(b+c+d)+2 by omega,sum_range_add,
        show 92-(b+c+d)=90-(b+c+d)+2 by omega,sum_range_add,
        show 90-(b+c+d)=88-(b+c+d)+2 by omega,sum_range_add,
        show 88-(b+c+d)=86-(b+c+d)+2 by omega,sum_range_add,
        show 86-(b+c+d)=84-(b+c+d)+2 by omega,sum_range_add,
        show 84-(b+c+d)=82-(b+c+d)+2 by omega,sum_range_add]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [hs]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
    · exact each 82 36 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2=84-(b+c+d) by omega]
      exact each 84 34 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2+2=86-(b+c+d) by omega]
      exact each 86 32 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2+2+2=88-(b+c+d) by omega]
      exact each 88 30 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2+2+2+2=90-(b+c+d) by omega]
      exact each 90 28 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2+2+2+2+2=92-(b+c+d) by omega]
      exact each 92 26 2 (by unfold validSegment;decide)
    · rw [show 82-(b+c+d)+2+2+2+2+2+2=94-(b+c+d) by omega]
      exact each 94 24 2 (by unfold validSegment;decide)
  simp only [hc,false_and,ite_false,sum_const_zero]

def extraFee (m b c d n v l : ℕ) :=
  ramp (m-(n-v)-Tickets.Joint.saved 39 10 16 (v-(b+c+d)) b c d) 1 l
def extraCol (p q _ c d n _ l : ℕ) :=
  loop (fun i => if n+i = 95 ∧ c+d < 3 then 0 else q-p*(n+i)) l

theorem fee_rows (m : ℕ) : rows 39 10 (clipped (baseFee m) (extraFee m)) = bill m := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [base_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [charge,deg_eq]
    change _ = Tickets.Joint.fee 39 10 16 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
    rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
  intro b c d n v l ok h
  obtain ⟨hv,hn,hh⟩ := ok
  rw [extraFee,ramp_eq (by decide)]
  refine sum_congr rfl fun j hj => ?_
  rw [charge,deg_eq]
  let i := n-(b+c+d)+j
  change _ = Tickets.Joint.fee 39 10 16 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  have he : offset (i+b+c+d) = n-v+j := by
    rw [offset,show i+b+c+d=n+j by unfold i;omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
    omega
  rw [he,show i-(n-v+j)=v-(b+c+d) by unfold i;omega,Tickets.Joint.fee]
  omega

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 39 10 (clipped (rowCols 81 p q) (extraCol p q)) = heightSum p q := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [rowCols,ramp_eq hp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [availability,deg_eq,←Nat.sub_add_eq]
    change q-((b+c+d)*p+i*p)=if i+b+c+d=95 ∧ c+d<3 then 0 else q-p*(i+b+c+d)
    rw [if_neg (by omega),show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]
  intro b c d n v l ok h
  have hv := ok.1
  rw [extraCol,loop_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [availability,deg_eq]
  change _ = if n-(b+c+d)+j+b+c+d=95 ∧ c+d<3 then 0 else q-p*(n-(b+c+d)+j+b+c+d)
  rw [show n-(b+c+d)+j+b+c+d=n+j by omega]

end Scalar7109.Contact.JointSeed
end
end
