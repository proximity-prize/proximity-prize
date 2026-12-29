import ProximityPrize.SubmissionLower.Arc035
import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.FourthRightSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair (α : k) := Image α 149 × Image α 148

def rhs (α : k) : Form k →ₗ[k] Pair α :=
  ((project α 149).comp (LinearMap.mulLeft k (xx 3))).prod (project α 148)

theorem rhs_val (α : k) (G : Form k) :
    rhs α G = (project α 149 (xx 3 * G), project α 148 G) := rfl

def descend (α : k) : Image α 149 →ₗ[k] Pair α :=
  ((closed α 149).restrictScalars k).liftQ (rhs α) (by
    intro G hG
    have h : lineX α^149 ∣ G := Ideal.mem_span_singleton.mp hG
    rw [LinearMap.mem_ker, rhs_val, Prod.mk_eq_zero, project_zero, project_zero]
    exact ⟨dvd_mul_of_dvd_right h _, (pow_dvd_pow _ (by decide : 148 ≤ 149)).trans h⟩)

theorem descend_val (α : k) (G : Form k) : descend α (project α 149 G) = rhs α G := rfl

def up (α : k) : Image α 144 →ₗ[k] Image α 148 :=
  ((closed α 144).restrictScalars k).liftQ
    ((project α 148).comp (LinearMap.mulLeft k (lineX α ^ 4))) (by
      intro G hG
      have h : lineX α^144 ∣ G := Ideal.mem_span_singleton.mp hG
      rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
      rw [show 148=4+144 by decide,pow_add]
      exact mul_dvd_mul dvd_rfl h)

theorem up_val (α : k) (G : Form k) :
    up α (project α 144 G) = project α 148 (lineX α ^ 4 * G) := rfl

open Koala73.Geometry.Halyard71
def extra (n : ℕ) := if n ≤ 164 then 0 else n-(250-n)

def adjust (a b c d : ℕ) :=
  let q := a+b+c+d
  let i := extra q
  let j := FourthRight.offset q
  let r := Tickets.Joint.fee 84 23 37 (149-j) (a-j) b c d
  if 3 ≤ r ∧ r ≤ 4 ∧ i+2 ≤ a ∧
      Tickets.Joint.fee 84 23 37 (144-i) (a-i-2) b c d ≤ r-3 then 1 else 0

def refund (x : Shape) := adjust (x 0) (x 1) (x 2) (x 3)

def twoGain (b c d : ℕ) :=
  let g := b+c+d
  let a := 145-Tickets.pairedGain 200 b c (84-(b+2*c+3*d)) (23-d) (37-(c+d))
  if a+1 < 167-g + FourthRight.tailLen g ∧ adjust a b c d = 1 ∧
      adjust (a+1) b c d = 1 then 2 else 0

def gainRow := FourthRight.clipped twoGain

theorem refunds : rows 84 23 gainRow ≤ ∑ x ∈ FourthRight.tiles, refund x := by
  let actual (b c d : ℕ) := ∑ i ∈ range (167-(b+c+d)+FourthRight.tailLen (b+c+d)), refund (vec i b c d)
  rw [← FourthRight.count_rows refund actual (fun _ _ _ _ => rfl)]
  unfold rows
  simp only [loop_eq]
  apply sum_le_sum
  intro d hd
  split
  case isFalse => exact le_rfl
  apply sum_le_sum
  intro c hc
  apply sum_le_sum
  intro b hb
  unfold gainRow FourthRight.clipped
  split
  · unfold twoGain
    dsimp only
    split
    · rename_i hh
      let a := 145-Tickets.pairedGain 200 b c (84-(b+2*c+3*d)) (23-d) (37-(c+d))
      have hs : ({a,a+1} : Finset ℕ) ⊆ range (167-(b+c+d)+FourthRight.tailLen (b+c+d)) := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        apply mem_range.mpr
        unfold a at *
        omega
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => refund (vec i b c d)) hs (fun _ _ _ => Nat.zero_le _))
      rw [sum_pair (show a ≠ a+1 by omega),show refund (vec a b c d) = 1 from hh.2.1,
        show refund (vec (a+1) b c d) = 1 from hh.2.2]
    exact Nat.zero_le _
  exact Nat.zero_le _


set_option maxHeartbeats 6000000
theorem credit0 : FourthRight.subtotal gainRow 0 = 3070 := by decide +kernel
theorem credit1 : FourthRight.subtotal gainRow 1 = 2892 := by decide +kernel
theorem credit2 : FourthRight.subtotal gainRow 2 = 2718 := by decide +kernel
theorem credit3 : FourthRight.subtotal gainRow 3 = 2548 := by decide +kernel
theorem credit4 : FourthRight.subtotal gainRow 4 = 2382 := by decide +kernel
theorem credit5 : FourthRight.subtotal gainRow 5 = 2220 := by decide +kernel
theorem credit6 : FourthRight.subtotal gainRow 6 = 2062 := by decide +kernel
theorem credit7 : FourthRight.subtotal gainRow 7 = 1908 := by decide +kernel
theorem credit8 : FourthRight.subtotal gainRow 8 = 1758 := by decide +kernel
theorem credit9 : FourthRight.subtotal gainRow 9 = 1612 := by decide +kernel
theorem credit10 : FourthRight.subtotal gainRow 10 = 1470 := by decide +kernel
theorem credit11 : FourthRight.subtotal gainRow 11 = 1332 := by decide +kernel
theorem credit12 : FourthRight.subtotal gainRow 12 = 1200 := by decide +kernel
theorem credit13 : FourthRight.subtotal gainRow 13 = 1072 := by decide +kernel
theorem credit14 : FourthRight.subtotal gainRow 14 = 950 := by decide +kernel
theorem credit15 : FourthRight.subtotal gainRow 15 = 832 := by decide +kernel
theorem credit16 : FourthRight.subtotal gainRow 16 = 720 := by decide +kernel
theorem credit17 : FourthRight.subtotal gainRow 17 = 612 := by decide +kernel
theorem credit18 : FourthRight.subtotal gainRow 18 = 512 := by decide +kernel
theorem credit19 : FourthRight.subtotal gainRow 19 = 420 := by decide +kernel
theorem credit20 : FourthRight.subtotal gainRow 20 = 338 := by decide +kernel
theorem credit21 : FourthRight.subtotal gainRow 21 = 264 := by decide +kernel
theorem credit22 : FourthRight.subtotal gainRow 22 = 200 := by decide +kernel
theorem credit23 : FourthRight.subtotal gainRow 23 = 144 := by decide +kernel
theorem credit24 : FourthRight.subtotal gainRow 24 = 0 := by decide +kernel
theorem credit25 : FourthRight.subtotal gainRow 25 = 0 := by decide +kernel
theorem credit26 : FourthRight.subtotal gainRow 26 = 0 := by decide +kernel
theorem credit27 : FourthRight.subtotal gainRow 27 = 0 := by decide +kernel
theorem credit28 : FourthRight.subtotal gainRow 28 = 0 := by decide +kernel
def credited (i : ℕ) := ([3070, 2892, 2718, 2548, 2382, 2220, 2062, 1908, 1758, 1612, 1470, 1332, 1200, 1072, 950, 832, 720, 612, 512, 420, 338, 264, 200, 144, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem check_credits (i : ℕ) (hi : i<29) : FourthRight.subtotal gainRow i = credited i := by
  interval_cases i
  · exact credit0
  · exact credit1
  · exact credit2
  · exact credit3
  · exact credit4
  · exact credit5
  · exact credit6
  · exact credit7
  · exact credit8
  · exact credit9
  · exact credit10
  · exact credit11
  · exact credit12
  · exact credit13
  · exact credit14
  · exact credit15
  · exact credit16
  · exact credit17
  · exact credit18
  · exact credit19
  · exact credit20
  · exact credit21
  · exact credit22
  · exact credit23
  · exact credit24
  · exact credit25
  · exact credit26
  · exact credit27
  · exact credit28
theorem paid : 33236 ≤ ∑ x ∈ FourthRight.tiles, refund x := by
  apply le_trans _ refunds
  rw [FourthRight.table gainRow credited check_credits]
  decide +kernel

def earlyKeys := FourthRight.tiles.sigma fun x => range (min 4 (FourthRight.charge 149 x)-refund x)

theorem early_count : earlyKeys.card + (∑ x ∈ FourthRight.tiles,refund x) + FourthRight.bill 145 = FourthRight.bill 149 := by
  simp only [earlyKeys,card_sigma,card_range,FourthRight.bill,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hb : refund x ≤ min 4 (FourthRight.charge 149 x) := by
    rw [FourthRight.charge,deg_eq]
    unfold refund adjust
    dsimp only
    split <;> omega
  rw [Nat.sub_add_cancel hb]
  unfold FourthRight.charge Tickets.Joint.fee
  dsimp only
  omega

def early (α : k) : Submodule k (Pair α) :=
  Submodule.span k (Set.range fun j : ↥earlyKeys => descend α (col α 149 j.val.1 j.val.2))

instance finite_early : Module.Finite k (early α) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem early_bound (α : k) : finrank k (early α) ≤ earlyKeys.card := by
  rw [early,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

def together (α : k) : Submodule k (Pair α) :=
  ((FourthLeft.targets α 149).map (LinearMap.inl k _ _) ⊔
    (FourthRight.targets α 144).map ((LinearMap.inr k _ _).comp (up α))) ⊔ early α

instance finite_together : Module.Finite k (together α) := by
  unfold together
  infer_instance

private theorem sup_le_add {M : Type} [AddCommGroup M] [Module k M] (S T : Submodule k M)
    [Module.Finite k S] [Module.Finite k T] :
    finrank k (S ⊔ T : Submodule k M) ≤ finrank k S + finrank k T :=
  (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le

theorem together_bound (α : k) :
    finrank k (together α) ≤ FourthLeft.bill 149 + FourthRight.bill 144 + earlyKeys.card := by
  unfold together
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Submodule.finrank_map_le _ _).trans (FourthLeft.targets_bound ..)
  · exact (Submodule.finrank_map_le _ _).trans (FourthRight.targets_bound ..)

theorem from_left {v : Image α 149} (h : v ∈ FourthLeft.targets α 149) :
    (v, (0 : Image α 148)) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)

theorem from_right {v : Image α 144} (h : v ∈ FourthRight.targets α 144) :
    ((0 : Image α 149),up α v) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)

theorem spill (α : k) (h : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    project α 149 (xx 3 * (unitJet α).raw (h+4) a b c d) ∈ FourthLeft.targets α 149 := by
  have hh : a+b+c+d + (b+c+d) ≤ 250 := by
    unfold FourthRight.headroom FourthRight.topCap at htop
    omega
  have M := FourthLeft.raw_tile α h 149 (a:=a+1) (b:=b) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have N := FourthLeft.raw_tile α (h+1) 149 (a:=a) (b:=b+1) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have P := FourthLeft.raw_tile α (h+2) 149 (a:=a) (b:=b) (c:=c+1) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have S := FourthLeft.raw_tile α (h+3) 149 (a:=a) (b:=b) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have L := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
  rw [← map_sub,← map_add,← map_sub] at L
  convert L using 2
  simp only [Jet.raw,unitJet,pow_add,pow_one]
  unfold lead
  ring

theorem late (α : k) (h : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    rhs α ((unitJet α).raw (h+4) a b c d) ∈ together α := by
  have H := from_left (spill α h ha hw hd hc htop)
  have G := from_right (FourthRight.raw_tile α h 144 ha hw hd hc htop)
  rw [up_val] at G
  have HH := Submodule.add_mem _ H G
  rw [Prod.mk_add_mk,add_zero,zero_add] at HH
  rw [rhs_val]
  convert HH using 3
  simp only [unitJet,Jet.raw,pow_add]
  ring

/-- A cubic replacement for the fourth derivative coordinate on a contact
ticket retaining two factors of the first jet. -/
def bridge (α : k) : Form k :=
  let J := unitJet α
  J.t*J.u^2*J.z - J.t*J.v^3 + J.u*J.v^2 -
    (J.t^2*J.u*J.v*J.z + J.t^2*J.u*J.v*J.z) + J.t^2*J.v^2*J.w

theorem bridge_order (α : k) :
    (unitJet α).t^5 ∣ xx 3*((unitJet α).t^2 * (unitJet α).u^2) - bridge α := by
  let J := unitJet α
  have h₀ : J.t^4 * xx 3 = J.u-J.t*J.v+J.t^2*J.w-J.t^3*J.z := by
    simp only [J,unitJet,lead]
    ring
  have hx : J.t^5 ∣ J.t^2 * xx 3 * (J.L * (J.u+J.t*J.v)) := by
    rw [show 5=2+(2+1) by rfl,pow_add]
    refine mul_dvd_mul (dvd_mul_right ..) ?_
    rw [pow_add,pow_one]
    exact mul_dvd_mul (contact α).next (dvd_add (contact α).first (dvd_mul_right ..))
  have hy : J.t^5 ∣ J.t * J.L^2 * J.z := by
    rw [show 5=1+2*2 by rfl,pow_add,pow_one,pow_mul]
    exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd (contact α).next 2)) _
  have he : bridge α = J.t^4 * xx 3 * J.v^2 + J.t * J.L^2 * J.z := by
    rw [h₀]
    unfold bridge Jet.L
    dsimp only [J]
    ring
  rw [he]
  convert dvd_sub hx hy using 1
  unfold Jet.L
  dsimp only [J]
  ring

theorem bridge_mem (α : k) (h : ℕ) (ha : a+2+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : a+2+b+c+d+(b+c+d)+2 ≤ 250) :
    project α 149 (bridge α * (unitJet α).raw h a b c d) ∈ FourthLeft.targets α 149 := by
  have A := FourthLeft.raw_tile α (h+1) 149 (a:=a+2) (b:=b) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap;omega)
  have B := FourthLeft.raw_tile α (h+1) 149 (a:=a) (b:=b+3) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap;omega)
  have C := FourthLeft.raw_tile α h 149 (a:=a+1) (b:=b+2) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap;omega)
  have D := FourthLeft.raw_tile α (h+2) 149 (a:=a+1) (b:=b+1) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap;omega)
  have E := FourthLeft.raw_tile α (h+2) 149 (a:=a) (b:=b+2) (c:=c+1) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap;omega)
  have H := Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ A B) C) (Submodule.add_mem _ D D)) E
  rw [←map_add,←map_sub,←map_add,←map_sub,←map_add] at H
  convert H using 2
  simp only [bridge,Jet.raw,pow_add,pow_one]
  ring


def bridgeMap (α : k) : Form k →ₗ[k] Pair α :=
  let J := unitJet α
  ((rhs α).comp (LinearMap.mulLeft k (J.t^2 * J.u^2))) -
    ((LinearMap.inl k _ _).comp ((project α 149).comp (LinearMap.mulLeft k (bridge α))))

theorem bridge_zero (α : k) (v : Form k) (hv : (unitJet α).t^144 ∣ v) :
    bridgeMap α v = 0 := by
  let J := unitJet α
  change rhs α (J.t^2*J.u^2*v) - (project α 149 (bridge α*v),0) = 0
  rw [sub_eq_zero,rhs_val,Prod.mk.injEq,←sub_eq_zero,←map_sub,project_zero,project_zero]
  constructor
  · rw [←mul_assoc,←sub_mul]
    exact (show lineX α^149 ∣ _ from by
      rw [show 149 = 5+144 by rfl,pow_add];exact mul_dvd_mul (bridge_order α) hv)
  rw [show 148 = 4+144 by rfl,pow_add]
  refine mul_dvd_mul ?_ hv
  rw [show lineX α ^ 4 = lineX α ^ 2 * lineX α ^ 2 by ring]
  exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd (contact α).first 2)

theorem bridge_raw (α : k) (h a b c d : ℕ) :
    bridgeMap α ((unitJet α).raw h a b c d) =
      rhs α ((unitJet α).raw (h+2) (a+2) b c d) -
        (project α 149 (bridge α * (unitJet α).raw h a b c d),0) := by
  let J := unitJet α
  have hmul : J.t^2*J.u^2*J.raw h a b c d = J.raw (h+2) (a+2) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  exact congrArg (fun v => rhs α v - (project α 149 (bridge α * J.raw h a b c d),0)) hmul

theorem promote (α : k) (h a b c d : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37)
    (hx : adjust a b c d = 1) (hr : FourthRight.charge 149 (vec a b c d) = h+1)
    (hlater : ∀ h' a' b' c' d', a'+b'+c'+d' ≤ 200 →
      b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ 84 →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') →
      d' ≤ 23 → c'+d' ≤ 37 → FourthRight.headroom (a'+b'+c'+d') (b'+c'+d') →
      rhs α ((unitJet α).raw h' a' b' c' d') ∈ together α) :
    rhs α ((unitJet α).raw h a b c d) ∈ together α := by
  let i := extra (a+b+c+d)
  have he : 2 ≤ h ∧ i+2 ≤ a ∧ Tickets.Joint.fee 84 23 37 (144-i) (a-i-2) b c d ≤ h-2 := by
    rw [FourthRight.charge,deg_eq] at hr
    change Tickets.Joint.fee 84 23 37 (149-FourthRight.offset (a+b+c+d))
      (a-FourthRight.offset (a+b+c+d)) b c d = h+1 at hr
    unfold adjust at hx
    dsimp only at hx
    rw [hr] at hx
    unfold i
    split at hx <;> omega
  have top (p q r s : ℕ) (hdeg : i+p+2+q+r+s=a+b+c+d) (hwt : q+2*r+3*s ≤ 84) :
      i+p+2+q+r+s+(q+r+s)+2 ≤ 250 := by
    by_cases hcq : a+b+c+d ≤ 164
    · omega
    have hi : a+b+c+d ≤ 250-(a+b+c+d)+i := by
      unfold i extra
      rw [if_neg hcq]
      rw [Nat.add_sub_of_le (by omega : 250-(a+b+c+d) ≤ a+b+c+d)]
    omega
  let J := unitJet α
  let n := a-i-2+b+c+d
  let U := (together α).comap (bridgeMap α)
  let V := U.comap (LinearMap.mulLeft k (J.u^i))
  let S := V.comap ((homogeneousComponent n).restrictScalars k)
  have raw (l x y z w : ℕ) : J.u^i * J.raw l x y z w = J.raw l (i+x) y z w := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(144-i) ∣ v → v ∈ S := by
    intro v hv
    change bridgeMap α (J.u^i * homogeneousComponent n v) ∈ together α
    suffices J.t^144 ∣ J.u^i * homogeneousComponent n v by
      rw [bridge_zero α _ this]; exact Submodule.zero_mem _
    refine (pow_dvd_pow _ (show 144 ≤ i+(144-i) by omega)).trans ?_
    rw [pow_add]
    refine mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first i) ?_
    change lineX α^(144-i) ∣ _ at hv ⊢
    rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
    intro x
    rw [coeff_homogeneousComponent]
    split
    · exact hv x
    exact dvd_zero _
  have hs : J.raw (h-2) (a-i-2) b c d ∈ S := by
    apply Tickets.Joint.exchange (contact α) hw hd hc he.2.2 hz
    intro h' x y z w hh₁ hh₂ hh₃ hh₄ hh₅
    change bridgeMap α (J.u^i * homogeneousComponent n (J.raw h' x y z w)) ∈ together α
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i hn
      have hdeg : i+x+2+y+z+w = a+b+c+d := by unfold n at hn;omega
      have ht := top _ _ _ _ hdeg hh₂
      rw [raw,bridge_raw]
      exact Submodule.sub_mem _ (hlater _ _ _ _ _ (by omega) hh₁ hh₂ hh₃ hh₄ hh₅
        (by unfold FourthRight.headroom FourthRight.topCap;omega))
        (from_left (bridge_mem α _ (by omega) hh₂ hh₄ hh₅ ht))
    rw [mul_zero,map_zero]; exact Submodule.zero_mem _
  change bridgeMap α (J.u^i * homogeneousComponent n (J.raw (h-2) (a-i-2) b c d)) ∈ together α at hs
  rw [homogeneousComponent_of_mem (raw_hom ..),if_pos rfl,raw,bridge_raw] at hs
  have hdeg : i+(a-i-2)+2+b+c+d = a+b+c+d := by omega
  have ht := top _ _ _ _ hdeg hw
  have hp := from_left (bridge_mem α (h-2) (a:=i+(a-i-2)) (by omega) hw hd hc ht)
  have H := Submodule.add_mem _ hs hp
  rw [sub_add_cancel,show h-2+2=h by omega,show i+(a-i-2)+2=a by omega] at H
  exact H


theorem full_column (α : k) (h a b c d : ℕ) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (htop : FourthRight.headroom (a+b+c+d) (b+c+d))
    (hh : FourthRight.charge 149 (vec a b c d) ≤ h)
    (hlater : ∀ h' a' b' c' d', a'+b'+c'+d' ≤ 200 →
      b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ 84 →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') →
      d' ≤ 23 → c'+d' ≤ 37 → FourthRight.headroom (a'+b'+c'+d') (b'+c'+d') →
      rhs α ((unitJet α).raw h' a' b' c' d') ∈ together α) :
    rhs α ((unitJet α).raw h a b c d) ∈ together α := by
  let i := FourthRight.offset (a+b+c+d)
  rw [FourthRight.charge,deg_eq] at hh
  change Tickets.Joint.fee 84 23 37 (149-i) (a-i) b c d ≤ h at hh
  have hi : i ≤ a := by
    unfold i FourthRight.offset FourthRight.topCap
    unfold FourthRight.headroom FourthRight.topCap at htop
    split <;> omega
  let J := unitJet α
  let n := a-i+b+c+d
  let U := (together α).comap (rhs α)
  let V := U.comap (LinearMap.mulLeft k (J.u^i))
  let S := V.comap ((homogeneousComponent n).restrictScalars k)
  have raw (l x y z w : ℕ) : J.u^i * J.raw l x y z w = J.raw l (i+x) y z w := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(149-i) ∣ v → v ∈ S := by
    intro v hv
    change rhs α (J.u^i * homogeneousComponent n v) ∈ together α
    have he : lineX α^149 ∣ J.u^i * homogeneousComponent n v := by
      refine (pow_dvd_pow _ (show 149 ≤ i+(149-i) by omega)).trans ?_
      rw [pow_add]
      refine mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first i) ?_
      change lineX α^(149-i) ∣ _ at hv ⊢
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hv x
      exact dvd_zero _
    rw [←descend_val,project_zero.mpr he,map_zero]
    exact Submodule.zero_mem _
  have hs : J.raw h (a-i) b c d ∈ S := by
    apply Tickets.Joint.exchange (contact α) hw hd hc hh hz
    intro h' x y z w hh₁ hh₂ hh₃ hh₄ hh₅
    change rhs α (J.u^i * homogeneousComponent n (J.raw h' x y z w)) ∈ together α
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i hn
      have hdeg : i+x+y+z+w = a+b+c+d := by unfold n at hn;omega
      rw [raw]
      refine hlater _ _ _ _ _ (by omega) hh₁ hh₂ hh₃ hh₄ hh₅ ?_
      rw [hdeg]
      unfold FourthRight.headroom
      have : a+b+c+d ≤ 166 ∨ i = a+b+c+d-FourthRight.topCap (a+b+c+d) := by
        unfold i FourthRight.offset
        split <;> omega
      omega
    rw [mul_zero,map_zero];exact Submodule.zero_mem _
  change rhs α (J.u^i * homogeneousComponent n (J.raw h (a-i) b c d)) ∈ together α at hs
  rw [homogeneousComponent_of_mem (raw_hom ..),if_pos rfl,raw,Nat.add_sub_of_le hi] at hs
  exact hs


theorem all_right (α : k) (ha : a+b+c+d ≤ 200) (hw : b+2*c+3*d ≤ 84)
    (hd : d ≤ 23) (hc : c+d ≤ 37) (ht : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    rhs α ((unitJet α).raw h a b c d) ∈ together α := by
  suffices ∀ i j h a b c d, a+b+c+d ≤ 200 → b+2*c+3*d ≤ 84 → d ≤ 23 → c+d ≤ 37 →
      FourthRight.headroom (a+b+c+d) (b+c+d) → 84-(b+2*c+3*d) < i → (84 - c) < j →
      rhs α ((unitJet α).raw h a b c d) ∈ together α from
    this 85 85 _ _ _ _ _ ha hw hd hc ht (by omega) (by omega)
  intro i
  induction i with
  | zero => intros; omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d ha hw hd hc ht hi hj
      have later : ∀ h' a' b' c' d', a'+b'+c'+d' ≤ 200 →
          b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ 84 →
          (b+2*c+3*d = b'+2*c'+3*d' → c < c') →
          d' ≤ 23 → c'+d' ≤ 37 → FourthRight.headroom (a'+b'+c'+d') (b'+c'+d') →
          rhs α ((unitJet α).raw h' a' b' c' d') ∈ together α := by
        intro h' a' b' c' d' h₀ h₁ h₂ h₃ h₄ h₅ h₆
        by_cases he : b+2*c+3*d = b'+2*c'+3*d'
        · exact jh _ _ _ _ _ h₀ h₂ h₄ h₅ h₆ (by omega) (by omega)
        exact ih 85 _ _ _ _ _ h₀ h₂ h₄ h₅ h₆ (by omega) (by omega)
      by_cases hh : 4 ≤ h
      · obtain ⟨p,rfl⟩ : ∃ p, h=p+4 := ⟨h-4,by omega⟩
        exact late α _ ha hw hd hc ht
      let x := vec a b c d
      by_cases ho : FourthRight.charge 149 x ≤ h
      · exact full_column α _ _ _ _ _ ha hw hd hc ht ho later
      by_cases hm : h < min 4 (FourthRight.charge 149 x)-refund x
      · have hx : x ∈ FourthRight.tiles := by
          apply FourthRight.tile.mpr
          rw [deg_eq,ord_eq]
          exact ⟨ha,hw,hd,hc,ht⟩
        have H : (⟨x,h⟩ : Σ _ : Shape, ℕ) ∈ earlyKeys :=
          mem_sigma.mpr ⟨hx,mem_range.mpr hm⟩
        change descend α (col α 149 x h) ∈ together α
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
      have hb : refund x = 1 ∧ FourthRight.charge 149 x = h+1 := by
        have hs : refund x ≤ 1 := by unfold refund adjust;dsimp only;split <;> decide
        have he : refund x = 1 → FourthRight.charge 149 x ≤ 4 := by
          rw [FourthRight.charge,deg_eq]
          unfold refund adjust
          dsimp only
          split <;> omega
        omega
      exact promote α _ _ _ _ _ ha hw hd hc hb.1 hb.2 later

theorem descend_targets (α : k) :
    FourthRight.targets α 149 ≤ (together α).comap (descend α) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
  rw [FourthRight.keys, mem_sigma,mem_range] at hx
  obtain ⟨hl,hw,hd,hc,ht⟩ := FourthRight.tile.mp hx.1
  rw [deg_eq] at hl ht
  rw [ord_eq] at hw
  change descend α (col α 149 x h) ∈ together α
  rw [col,descend_val]
  exact all_right α hl hw hd hc ht


def signal (α β : k) : Form k × Form k →ₗ[k] Pair α :=
  ((LinearMap.inl k _ _).comp (channel α β 149)).coprod
    ((descend α).comp (channel α β 149))

theorem signal_val (α β : k) (F G : Form k) :
    signal α β (F,G) =
      (project α 149 (tube α β F + xx 3 * tube α β G), project α 148 (tube α β G)) := by
  rw [map_add]
  change (((project α 149 (tube α β F),0) : Pair α) + rhs α (tube α β G)) = _
  rw [rhs_val,Prod.mk_add_mk,zero_add]

abbrev Left (k : Type) [Field k] := FourthLeft.collect k 132078 (149*178324-0)
abbrev Right (k : Type) [Field k] := FourthRight.collect k 132078 (149*178324-132078)
abbrev Both (k : Type) [Field k] := ↥(Left k) × ↥(Right k)

def send (α β : k) : Both k →ₗ[k] Pair α :=
  (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent (α β : k) :
    (⊤ : Submodule k (Both k)).map (send α β) ≤ together α := by
  rintro _ ⟨⟨F,G⟩,_,rfl⟩
  have L := FourthLeft.collected α β 149 132078 (149*178324-0) ⟨F.1,F.2,rfl⟩
  have H := FourthRight.collected α β 149 132078 (149*178324-132078) ⟨G.1,G.2,rfl⟩
  exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
      FourthLeft.bill 149 + FourthRight.bill 144 + earlyKeys.card :=
  (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus :
    FourthLeft.heightSum 132078 (149*178324-0) +
      FourthRight.heightSum 132078 (149*178324-132078) ≥
      262144*(FourthLeft.bill 149 + FourthRight.bill 144 + earlyKeys.card) + 1498511376 := by
  have hp := paid
  have he := early_count
  rw [FourthRight.calc2, FourthRight.calc1] at he
  rw [FourthLeft.calc0, FourthRight.calc0, FourthLeft.calc1, FourthRight.calc3]
  omega

private theorem pair_dimension {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Module.Finite k U] [Module.Finite k V] :
    finrank k (U × V) = finrank k U + finrank k V := Module.finrank_prod

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ Left k, ∃ G ∈ Right k, (F ≠ 0 ∨ G ≠ 0) ∧
      ∀ i, lineX (pin i)^149 ∣ tube (pin i) (msg i) F + xx 3 * tube (pin i) (msg i) G ∧
        lineX (pin i)^148 ∣ tube (pin i) (msg i) G := by
  by_contra he
  have hk (x : Both k) (_ : x ∈ (⊤ : Submodule k (Both k)))
      (hx : ∀ i, send (pin i) (msg i) x = 0) : x ∈ (⊥ : Submodule k (Both k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
    · by_contra! h
      exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    intro i
    have H := hx i
    change signal (pin i) (msg i) (x.1.val,x.2.val) = 0 at H
    rwa [signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
  let : ∀ i : ι, Module k (Pair (pin i)) := fun i => inferInstanceAs (Module k (Pair (pin i)))
  have H := simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i => Pair (pin i)) (fun i => send (pin i) (msg i)) hk
  have h₀ : finrank k (Both k) =
      FourthLeft.heightSum 132078 (149*178324-0) +
      FourthRight.heightSum 132078 (149*178324-132078) := by
    exact (pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
      (congrArg₂ Nat.add (series_dim k FourthLeft.tiles (fun x => 149*178324-0-132078*x.degree))
        (series_dim k FourthRight.tiles (fun x => 149*178324-132078-132078*x.degree)))
  rw [finrank_bot,Nat.add_zero,finrank_top,h₀] at H
  have ht := combined_surplus.trans (H.trans (sum_le_sum (fun i _ => sent_bound (pin i) (msg i))))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k}

def last (P : Polynomial k) := Polynomial.derivative (state P 3)

theorem higher (α : k) (P : Polynomial k) :
    localX α^5 ∣ 4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4*last P := by
  induction P using Polynomial.induction_on with
  | C x => simp [last,defect,state]
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [last, Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
    ring
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
    have h : 4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
        localX α^4*last (P*Polynomial.X) = Polynomial.C α *
        (4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4 * last P) +
        localX α^5 * last P := by
      rw [last,last,state_mul]
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
        Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
        Polynomial.derivative_ofNat]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable [CharP k 2130706433]

theorem read_four (hp : P.eval α = β)
    (hF : lineX α^149 ∣ tube α β F + xx 3 * tube α β G)
    (hG : lineX α^148 ∣ tube α β G) :
    localX α^149 ∣ 24 * eval (state P) F - last P * eval (state P) G := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  have hy := map_dvd (eval y) hF
  rw [map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
  have hh := mul_dvd_mul he (read_order (P:=P) rfl hG)
  rw [←pow_succ'] at hh
  convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078)
    (hF : altitude 132078 F < 149*178324)
    (hG : altitude 132078 G < 149*178324-132078)
    (h : ∀ i, lineX (grid ρ i)^149 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^148 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132078 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132078 :=
    (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 149) (grid_inj ρ) (sub_ne_zero.mpr ht)
    (fun i hi => read_four (hq i hi) (h i).1 (h i).2)
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha := Polynomial.natDegree_sub_le (24 * eval (state P) F) (last P * eval (state P) G)
  have h1 := Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
  have h2 := Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
  have h3 := read_degree hd F
  have h4 := read_degree hd G
  have h₀ : (24:Polynomial k).natDegree = 0 := by
    rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega

structure Result (ρ : K →+* k) (fam : Family) (F G : Form k) : Prop where
  live : F ≠ 0 ∨ G ≠ 0
  left : F.totalDegree ≤ 201 ∧ Raw.index F ≤ 88
  right : G.totalDegree ≤ 200 ∧ Raw.index G ≤ 84
  fh : altitude 132078 F < 149*178324
  gh : altitude 132078 G < 149*178324-132078
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < 149*178324-0)).mp (FourthLeft.collect_physical hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < 149*178324-132078)).mp (FourthRight.collect_physical hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 24 ≤ 88) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 23 ≤ 84) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Aster71.Contact.JointSeed.Fourth
end
