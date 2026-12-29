import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.Scalar030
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
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 11 then
    loop (fun c => loop (fun b => g b c d) (39-3*d-2*c+1)) ((39-3*d)/2+1) else 0
def capacity := clipped (rowCols 83 131071 (72*178324)) (extraCol 131071 (72*178324))
def demand := clipped (baseFee 72) (extraFee 72)

theorem sum0 : subtotal capacity 0 = 170710737439 ∧ subtotal demand 0 = 578399 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 148918415450 ∧ subtotal demand 1 = 521831 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 128275207147 ∧ subtotal demand 2 = 465599 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 108836083530 ∧ subtotal demand 3 = 409709 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 90656015599 ∧ subtotal demand 4 = 354287 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 73789974354 ∧ subtotal demand 5 = 299579 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 58292930795 ∧ subtotal demand 6 = 245951 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 44665428875 ∧ subtotal demand 7 = 196024 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 32527739904 ∧ subtotal demand 8 = 148512 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 22391554500 ∧ subtotal demand 9 = 106464 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 13867626460 ∧ subtotal demand 10 = 68707 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 7481830220 ∧ subtotal demand 11 = 38760 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 0 ∧ subtotal demand 12 = 0 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 0 ∧ subtotal demand 13 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (170710737439,578399),
  (148918415450,521831),
  (128275207147,465599),
  (108836083530,409709),
  (90656015599,354287),
  (73789974354,299579),
  (58292930795,245951),
  (44665428875,196024),
  (32527739904,148512),
  (22391554500,106464),
  (13867626460,68707),
  (7481830220,38760),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<14) :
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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<14 → subtotal g i = data i) :
    rows 39 11 g = loop data 14 := by
  unfold rows
  rw [show 39/3+1=14 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+257709905) :
    a = 262144*b+257709905 := by rw [ha,hb,he]

theorem surplus :
    heightSum 131071 (72*178324) = 262144 * bill 72 + 257709905 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 131071 by decide) (72*178324)).symm.trans hc
  have hb := (fee_rows 72).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ (vault pin msg 72 97 39 11 131071 (72*178324) ⊓ collect k 131071 (72*178324)),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Scalar7109.Contact.JointSeed
end
end
section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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
    (hp : (fam.g z).natDegree ≤ d) (hg : d+g = 178324)
    (hf : altitude d F + g*j < m*178324) (ha : accepts (grid ρ) (word ρ fam) m F) :
    toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
    (hc.trans hg.symm) ?_ (by rw [hc];exact hf) ha
  intro i hi
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem new_seed (ρ : K →+* k) (fam : Family) (hcount : 10000000000000000 = fam.labels.card) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ accepts (grid ρ) (word ρ fam) 72 F := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF.1
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 11 ≤ 39) hb)
  refine ⟨F,⟨hn,hd,hi,hh,(fun z hz => ?_),hcount⟩,ha⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=47253) hz (hdeg hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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

def heightAt (m j : ℕ) := m*178324-47253*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 131071 (heightAt m j)

theorem short_row (hf : F ∈ physical k 7619 3284 3284 131071 n)
    (hn : n ≤ 5645*178324) : ShortEq k (toE F) := by
  refine ⟨F,10903,5645*178324+1055*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw

variable [CharP k 2130706433]

theorem vault_order (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 131071 (heightAt m j))
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=47253) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order hdeg hF hz
  exact hs hR

theorem tier_short (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (j : ℕ) :
    tier E ρ fam 5645 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => vault_order hdeg hF hz⟩

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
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

theorem tier_bill (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (m a w : ℕ) :
    columns a w w 131071 (m*178324) ≤
      262144*cost a w w m + 47253*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  have h := vault_bound (grid ρ) (word ρ fam) m a w w 131071 (m*178324)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 131071 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178324) 47253 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

end Scalar7109.Contact
end
end
