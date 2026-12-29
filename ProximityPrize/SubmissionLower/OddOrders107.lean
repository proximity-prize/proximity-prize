import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.HaltTwelveCore
import ProximityPrize.SubmissionLower.WideRows
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem cut_affine (hu : ord x=6) (hm : ∀ y∈H.support, ord y=6 → y.degree≤x.degree+1)
    (hi : Raw.index H=6) : topSlope (cut x H)≤1 := by
  apply Finset.sup_le
  intro y hy
  unfold cut at hy
  have h := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
      + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at h
  have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=ord) h).trans hi.le
  have he : ord (y+x)=6 := by
    rw [ord_eq] at hu hl ⊢
    simp only [Finsupp.add_apply] at hl ⊢
    omega
  have hd := hm _ h he
  rw [ord_eq] at he hu
  simp only [Finsupp.add_apply] at he
  rw [map_add Finsupp.degree,deg_eq] at hd
  rw [slope_eq,deg_eq]
  omega

theorem even10 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤12) (he : x.degree%2=0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0222 _ _ hu.le hz hh
    · omega
    · exact force10_000222 _ _ hu.le hz hh
    · omega
    · exact force10_00000222 _ _ hu.le hz hh
    · omega
    · exact force10_0000000222 _ _ hu.le hz hh
    · omega
    · exact force10_000000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0123 _ _ hu.le hz hh
    · omega
    · exact force10_000123 _ _ hu.le hz hh
    · omega
    · exact force10_00000123 _ _ hu.le hz hh
    · omega
    · exact force10_0000000123 _ _ hu.le hz hh
    · omega
    · exact force10_000000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1122 _ _ hu.le hz hh
    · omega
    · exact force10_001122 _ _ hu.le hz hh
    · omega
    · exact force10_00001122 _ _ hu.le hz hh
    · omega
    · exact force10_0000001122 _ _ hu.le hz hh
    · omega
    · exact force10_000000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1113 _ _ hu.le hz hh
    · omega
    · exact force10_001113 _ _ hu.le hz hh
    · omega
    · exact force10_00001113 _ _ hu.le hz hh
    · omega
    · exact force10_0000001113 _ _ hu.le hz hh
    · omega
    · exact force10_000000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · omega
    · exact force10_011112 _ _ hu.le hz hh
    · omega
    · exact force10_00011112 _ _ hu.le hz hh
    · omega
    · exact force10_0000011112 _ _ hu.le hz hh
    · omega
    · exact force10_000000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force10_111111 _ _ hu.le hz hh
    · omega
    · exact force10_00111111 _ _ hu.le hz hh
    · omega
    · exact force10_0000111111 _ _ hu.le hz hh
    · omega
    · exact force10_000000111111 _ _ hu.le hz hh

theorem low10 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤5) (he : x.degree%2=1) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases :
    (x 0=0 ∧ x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
    (x 0=0 ∧ x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
    (x 0=0 ∧ x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
    (x 0=1 ∧ x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
    (x 0=2 ∧ x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
    (x 0=1 ∧ x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
    (x 0=2 ∧ x 1=1 ∧ x 2=1 ∧ x 3=1) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩
  · rw [a,b,c,e]
    exact LowRows.low10_222 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_123 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_11112 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_01122 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_00222 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_01113 _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.low10_00123 _ _ hu.le hz hh

theorem smallOdd (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hd : 131071≤d)
    (v : Shape) (hq : ord v=6) (hv : v∈H.support) (hl : v.degree≤5) (hpv : v.degree%2=1)
    (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree) :
    1757224 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (15-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (low10 hp hu ht v hq ht' hl hpv i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem affineCost {x : Shape} (hn : cut x H≠0) (hs : topSlope (cut x H)≤1) :
    QBase H (cut x H) x.degree := by
  obtain ⟨hi,hb⟩ := linear_shape hs
  refine ⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
  intro P d hp _
  exact (Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)

theorem beyond {α β : k} (hs : topSlope F≤1)
    (hx : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-1) ∣ tube α β (iter 0 j F) := by
  obtain ⟨hr,hb⟩ := linear_shape hs
  by_cases hj : j≤1
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (step_mem 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 1 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

theorem Trace.oddTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) :
    1757224 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 6*(1007-D.natDegree) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  by_cases hsmall : v.degree≤5
  · exact (smallOdd (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
      v hq hv hsmall ho hm).trans (Nat.le_add_right ..)
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hn := cut_ne hv (by omega)
  have h₃ : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have h₀ : 0<v 0 := by
    rw [deg_eq] at ho hsmall
    rw [ord_eq] at hq
    omega
  let x := v-Finsupp.single (0:Fin 4) 1
  have hx : x 0+1=v 0 ∧ x 1=v 1 ∧ x 2=v 2 ∧ x 3=v 3 := by
    simp [x,Finsupp.single_apply];omega
  have hd' : x.degree+1=v.degree := by rw [deg_eq,deg_eq];omega
  have hi : ord x=6 := by rw [ord_eq] at hq ⊢;omega
  have hdiff : pd 0 (cut x H)=cut v H := by
    unfold cut
    rw [←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
  have hs := cut_affine hi (fun y hy he => (hm y hy he).trans hd'.ge) hu
  have drop := even10 hp hu ht x hi (by omega) (by omega) (by omega)
  have short := τ.short
  have pos := τ.positive
  have hr := τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(14-x.degree)/2) 1
    (by omega) drop (fun i j _ => beyond hs (drop i) j)
  have lo : 6≤x.degree := by omega
  have up : x.degree≤12 := by omega
  interval_cases x.degree <;> omega
end Aster71.Swell
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem short_crest (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 7) :
    (crest H).totalDegree ≤ 4 ∧ Raw.index (crest H) ≤ 0 := by
  have hd' (i j q : Coord) : (pd i (pd j (pd q H))).totalDegree ≤ 4 :=
    degree_step i (degree_step j (degree_step q hd))
  have hb (i j q : Coord) (hv : i.val+j.val+q.val=6) :
      pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q hu))
    exact full_box.mpr ⟨hd' _ _ _,by omega⟩
  apply full_box.mp
  unfold crest
  have step (i j q : Coord) (hv : i.val+j.val+q.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
    (by simpa only [Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
    (by simpa only [Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem beyondFour {α β : k} (hr : Raw.index F≤0) (hb : F.totalDegree≤4)
    (hx : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-4) ∣ tube α β (iter 0 j F) := by
  by_cases hj : j≤4
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (step_mem 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 4 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

theorem Trace.quadSevenReserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ 7) (hd₀ : 620 < D.natDegree) :
    (if M=7 then 1322587 else 1500892) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by

  by_cases hz : crest H = 0
  case neg =>
    obtain ⟨hd,hw⟩ := short_crest hu.le hb
    have qb : QBase H (crest H) 3 :=
      ⟨full_box.mpr ⟨hd.trans (by decide),hw⟩,fun _ _ hP hn => crest_height hP hn⟩
    have drop (i : I) : lineX (grid ρ i)^(min (μ i) M-2) ∣
        tube (grid ρ i) (word ρ fam i) (crest H) :=
      (pow_dvd_pow _ (show min (μ i) M-2 ≤ min (μ i) 8-2 by omega)).trans
        (crest_drop hu.le (hp i).divides)
    have hr := τ.collectWide (μ:=μ) g hh hu qb hz M 2 4 (by omega) drop
      (fun i j _ => beyondFour hw hd (drop i) j)
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hl : F.totalDegree ≤ M-2 := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤251),hw.trans (by decide : 0≤109)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178324 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178324 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  split <;> omega

end Aster71.Swell
end

