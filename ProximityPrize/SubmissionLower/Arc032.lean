import ProximityPrize.SubmissionLower.JointValuesD
import ProximityPrize.SubmissionLower.SliceBridge
import ProximityPrize.SubmissionLower.BevelActual
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.ScalarGrid
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (7837549794216,26220733),
  (7465426384902,25287506),
  (7100006851062,24357465),
  (6741431669700,23430090),
  (6389841317820,22504981),
  (6045376272426,21581858),
  (5708177010522,20660561),
  (5378384009112,19741050),
  (5056137745200,18823405),
  (4741578695790,17907826),
  (4434847337886,16994633),
  (4136084148492,16084266),
  (3845429604612,15177285),
  (3563024183250,14274370),
  (3289008361410,13376321),
  (3023522616096,12484058),
  (2766707424312,11598621),
  (2521495182504,10734196),
  (2285261671314,9879616),
  (2060966642346,9049716),
  (1845958917318,8233210),
  (1643225735070,7445600),
  (1450088826318,6675463),
  (1269563049216,5938986),
  (1098942911400,5224591),
  (941271622758,4549173),
  (793818857232,3901001),
  (659659742550,3297722),
  (536040691914,2727446),
  (426069075096,2208591),
  (326967912480,1729090),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals.getD i (0,0)).1
def fees (i : ℕ) := (subtotals.getD i (0,0)).2

theorem read_sums (i : ℕ) (hi : i < 37) :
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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<37 → subtotal g i = data i) :
    rows 109 30 g = loop data 37 := by
  unfold rows
  rw [show 109/3+1=37 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 204 275 120 33 132113 (204*178315),F ≠ 0 :=
  Bevel.Tilt.Stair.Seed7116.picked pin msg hn

end Aster71.Contact.JointSeed
end
end

section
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
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Contact
end
end

/- AsterBoundaryRow71 -/
section
/-! The weighted leading coefficient identifies the successive layers of physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

end Aster71.Contact
end
end

/- AsterBoundaryLift71 -/
section
/-! A linear dependence over the fraction field would induce one among the boundary rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

end Aster71.Contact
end
end

/- AsterVaultLayers71 -/
section
/-! Passing from a physical height step to the rational function span of any larger height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

end Aster71.Contact
end
end

/- AsterSampleStage71 -/
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

def heightAt (m j : ℕ) := m*178315-46237*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132078 (heightAt m j)

theorem short_row (hf : F ∈ physical k 7619 3284 3284 132078 n)
    (hn : n ≤ 5656*178315) : ShortEq k (toE F) := by
  refine ⟨F,10903,5656*178315+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw

variable [CharP k 2130706433]

theorem vault_order (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132078 (heightAt m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46237) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order hF hdeg hz
  exact hs hR

theorem tier_short (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (j : ℕ) :
    tier E ρ fam 5656 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => vault_order hF hdeg hz⟩

end Aster71.Contact
end
end

/- AsterLayerTally71 -/
section
/-! Telescope the physical height filtration and charge each block of heights to its rational span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 (m*178315)) ≤
      46237*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178315) 46237 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

end Aster71.Contact
end
end

/- AsterSampleFlow71 -/
section
/-! The ordinary derivatives in the contact argument give the full jet data for the geometric estimates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

end Aster71.Contact
end
end

end
end

section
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
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
      14850110451521139454 ≤ finrank K₀ (vault pin msg 5656 7619 3284 3284 132078 (5656*178315))
  two : ∀ {K₀ I : Type} [Field K₀] [Fintype I] (pin msg : I → K₀),
    Fintype.card I = 262144 →
      39309206005659250002803894 ≤ finrank K₀ (vault pin msg 107381 144500 63000 63000 132078 (107381*178315))

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

def long_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) longSum where
  spaces := tier E ρ fam 107381 144500 63000
  proper := fun j _ => tier_stage ρ fam hdeg 107381 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := by
    have hr := (h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (tier_bill (E:=E) ρ fam hdeg 107381 144500 63000)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46237)
    unfold longSum
    rw [mul_div_cancel₀ _ (by decide : (46237:ℚ) ≠ 0)]
    exact_mod_cast hr

def short_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
  spaces := tier E ρ fam 5656 7619 3284
  proper := fun j _ => tier_stage ρ fam hdeg 5656 7619 3284 j
  rows := fun j _ => tier_short ρ fam hdeg j
  lower := by
    have hr := (h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (tier_bill (E:=E) ρ fam hdeg 5656 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46237)
    unfold shortSum
    rw [mul_div_cancel₀ _ (by decide : (46237:ℚ) ≠ 0)]
    exact_mod_cast hr

theorem realized (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Nonempty (Concrete k fam (fieldJet E ρ fam)) := by
  obtain ⟨δ,hd⟩ := natural_exists k E
  obtain ⟨B⟩ := fam.basis
  obtain ⟨rate,hr⟩ := Rate.valid B.range
  exact ⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
    long_supply h ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩

end Aster71.Contact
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
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterSliceCut71 -/
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterCutBase71 -/
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterCutCount71 -/
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

end
end

section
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
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterSeries71 -/
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterLane71 -/
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterCutPair71 -/
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterRubric71 -/
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterFourth71 -/
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterWindowBounds71 -/
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterClipSeries71 -/
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterProgression71 -/
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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

end Aster71.Census
end
end

/- AsterTailCount71 -/
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

end
end

section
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
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

def budget := 850167744569484395674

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

end Aster71.Tests
end
end

/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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

end Aster71.Tests
end
end

/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

theorem density_eq (n f : ℕ) : density f n = (↑(720*n:ℕ):ℚ)/f := by
  rw [density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]

theorem marginI (hf : 0 < f) (hq : 0 < q)
    (hh : 117576*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    117576*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have he : 117576*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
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

end Aster71.Tests
end
end

/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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
    117576*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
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

end Aster71.Tests
end
end

/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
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
  D.hi ≤ 251 ∧ 0 < D.eps ∧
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

private theorem cheapArc032 (l : ℕ) (hi : l*46237 < 14850110451521139454) : l*46237 < 14850110451521139454 := hi

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46237 < 14850110451521139454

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

end Aster71.Tests
end
end

/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {D : Window} {foreign : Bool} {L : List Window}

def prize (W : Trial) (foreign : Bool) (u : ℕ) := W.price (if foreign then 2*u else u)

def allowed (W : Trial) (foreign : Bool) (u b : ℕ) :=
  let n := prize W foreign u
  if foreign then discard b u < n ∨ Plain b u W.r W.t W.z n
  else Afford b u W.r W.t W.z n

private theorem fAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fSub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem fMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem fBle_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬(Nat.ble a b = true) := by rw [h]; decide
  rw [Nat.ble_eq] at hne; omega

private def fMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a
private def fMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin
  cases h : Nat.ble a b
  · have := fBle_false h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [Nat.ble_eq] at h; simp only [↓reduceIte]; omega

private def plusNFast (x y : PairN) : PairN := (Nat.add x.1 y.1, Nat.add x.2 y.2)
private def flipNFast (x : PairN) : PairN := (x.2, x.1)

private theorem amt_plusNFast (x y : PairN) : amt (plusNFast x y) = amt x + amt y := by
  unfold amt plusNFast; dsimp only; simp only [fAdd_eq]; push_cast; ring

private theorem amt_flipNFast (x : PairN) : amt (flipNFast x) = -amt x := by
  unfold amt flipNFast; dsimp only; ring

private def seriesFast (n : ℕ) (f : ℕ → PairN) : PairN :=
  match n with
  | 0 => (0, 0)
  | 1 => f 0
  | 2 => plusNFast (f 0) (f 1)
  | 3 => plusNFast (plusNFast (f 0) (f 1)) (f 2)
  | 4 => plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))
  | 5 => plusNFast (plusNFast (plusNFast (f 0) (f 1)) (plusNFast (f 2) (f 3))) (f 4)
  | _ =>
    let n1 := Nat.sub n 1
    let n2 := Nat.sub n 2
    let n3 := Nat.sub n 3
    let n4 := Nat.sub n 4
    let p2 := Nat.mul n n1
    let b := Nat.div p2 2
    let p3 := Nat.mul p2 n2
    let c := Nat.div p3 6
    let p4 := Nat.mul p3 n3
    let d := Nat.div p4 24
    let e := Nat.div (Nat.mul p4 n4) 120
    let q0 := f 0
    let q1 := f 1
    let q2 := f 2
    let q3 := f 3
    let q4 := f 4
    let c0p := Nat.add (Nat.add n c) e
    let c0n := Nat.add b d
    let c1p := Nat.add b (Nat.mul 3 d)
    let c1n := Nat.add (Nat.mul 2 c) (Nat.mul 4 e)
    let c2p := Nat.add c (Nat.mul 6 e)
    let c2n := Nat.mul 3 d
    let c3n := Nat.mul 4 e
    let pos := Nat.add (Nat.add (Nat.add (Nat.mul c0p q0.1) (Nat.mul c0n q0.2))
                                (Nat.add (Nat.mul c1p q1.1) (Nat.mul c1n q1.2)))
               (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2.1) (Nat.mul c2n q2.2))
                                 (Nat.add (Nat.mul d q3.1) (Nat.mul c3n q3.2)))
                        (Nat.mul e q4.1))
    let neg := Nat.add (Nat.add (Nat.add (Nat.mul c0p q0.2) (Nat.mul c0n q0.1))
                                (Nat.add (Nat.mul c1p q1.2) (Nat.mul c1n q1.1)))
               (Nat.add (Nat.add (Nat.add (Nat.mul c2p q2.2) (Nat.mul c2n q2.1))
                                 (Nat.add (Nat.mul d q3.2) (Nat.mul c3n q3.1)))
                        (Nat.mul e q4.2))
    (pos, neg)

private theorem bin2_eq (n : ℕ) : n * (n - 1) / 2 = bin n 2 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin3_eq (n : ℕ) : n * (n - 1) * (n - 2) / 6 = bin n 3 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin4_eq (n : ℕ) : n * (n - 1) * (n - 2) * (n - 3) / 24 = bin n 4 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring
private theorem bin5_eq (n : ℕ) : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 = bin n 5 := by
  unfold bin; congr 1; simp [Nat.descFactorial]; ring

private theorem amt_seriesFast (n : ℕ) (f : ℕ → PairN) :
    amt (seriesFast n f) = amt (series n f) := by
  match n with
  | 0 => simp [seriesFast, series]
  | 1 =>
    simp only [seriesFast, series, show (1 : ℕ) ≠ 0 by decide, ite_false,
      show bin 1 2 = 0 by decide, show bin 1 3 = 0 by decide,
      show bin 1 4 = 0 by decide, show bin 1 5 = 0 by decide,
      amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 2 =>
    simp only [seriesFast, series, show (2 : ℕ) ≠ 0 by decide, ite_false,
      show bin 2 2 = 1 by decide, show bin 2 3 = 0 by decide,
      show bin 2 4 = 0 by decide, show bin 2 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 3 =>
    simp only [seriesFast, series, show (3 : ℕ) ≠ 0 by decide, ite_false,
      show bin 3 2 = 3 by decide, show bin 3 3 = 1 by decide,
      show bin 3 4 = 0 by decide, show bin 3 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 4 =>
    simp only [seriesFast, series, show (4 : ℕ) ≠ 0 by decide, ite_false,
      show bin 4 2 = 6 by decide, show bin 4 3 = 4 by decide,
      show bin 4 4 = 1 by decide, show bin 4 5 = 0 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | 5 =>
    simp only [seriesFast, series, show (5 : ℕ) ≠ 0 by decide, ite_false,
      show bin 5 2 = 10 by decide, show bin 5 3 = 10 by decide,
      show bin 5 4 = 5 by decide, show bin 5 5 = 1 by decide,
      amt_plusNFast, amt_plus, amt_times]
    unfold amt; push_cast; ring
  | m + 6 =>
    unfold seriesFast series
    rw [if_neg (Nat.succ_ne_zero _)]
    dsimp only
    simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq, bin2_eq, bin3_eq, bin4_eq, bin5_eq]
    simp only [amt_plus, amt_times]
    unfold amt
    dsimp only
    push_cast
    ring

private theorem sum_affine_nat (k : ℕ) (x : ℕ → ℕ) (z d : ℤ)
    (hx : ∀ j, j < k → (x j : ℤ) = z + (j : ℤ) * d) :
    2 * ∑ j ∈ range k, x j = k * (x 0 + x (k - 1)) := by
  cases k with
  | zero => simp
  | succ k' =>
    have heven : (k' + 1) * k' / 2 * 2 = (k' + 1) * k' :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (by rw [mul_comm]; exact Nat.even_mul_succ_self k'))
    have hdiv : (((k' + 1) * k' / 2 : ℕ) : ℤ) * 2 = ((k' + 1 : ℕ) : ℤ) * (k' : ℤ) := by
      exact_mod_cast heven
    have hsum : ∑ j ∈ range (k' + 1), (j : ℤ) = (((k' + 1) * k' / 2 : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, Finset.sum_range_id]
      simp [Nat.add_sub_cancel]
    have h1 : (∑ j ∈ range (k' + 1), (x j : ℤ)) = ∑ j ∈ range (k' + 1), (z + (j : ℤ) * d) :=
      sum_congr rfl fun j hj => hx j (mem_range.mp hj)
    have hZ : ((2 * ∑ j ∈ range (k' + 1), x j : ℕ) : ℤ) = (((k' + 1) * (x 0 + x k') : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
      rw [h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← sum_mul, hsum, hx 0 (by omega), hx k' (by omega)]
      rw [Nat.cast_add, Nat.cast_one] at hdiv
      simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      linear_combination d * hdiv
    exact_mod_cast hZ

private def gradeAHalf : ℕ → ℕ
  | 0 => 432 | 1 => 330 | 2 => 336 | 3 => 378 | 4 => 384 | _ => 282

private def gradeBHalf : ℕ → ℕ
  | 0 => 180 | 1 => 223 | 2 => 212 | 3 => 207 | 4 => 196 | _ => 239

private theorem gradeAHalf_eq (r : ℕ) : 2 * gradeAHalf r = gradeA r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 => rfl

private theorem gradeBHalf_eq (r : ℕ) : 2 * gradeBHalf r = gradeB r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | m + 5 => rfl

private def highSourceFast (a b : ℕ) : PairN :=
  let b2 := Nat.mul b b
  let b3 := Nat.mul b2 b
  let b4 := Nat.mul b2 b2
  (Nat.mul a (Nat.add (Nat.add (Nat.mul 24 b3) (Nat.mul 252 b2)) (Nat.mul 792 b)),
   Nat.add (Nat.add (Nat.mul 11 b4) (Nat.mul 94 b3)) (Nat.mul 132 b2))

private def lowSourceLane (a w b u n r : ℕ) : ℕ :=
  let k := Nat.div (Nat.add n (Nat.sub 5 r)) 6
  if Nat.beq k 0 then 0
  else
    let a0 := Nat.sub a (Nat.mul r b)
    let w0 := Nat.sub w (Nat.mul r u)
    let km1 := Nat.sub k 1
    let aL := Nat.sub a0 (Nat.mul (Nat.mul 6 km1) b)
    let wL := Nat.sub w0 (Nat.mul (Nat.mul 6 km1) u)
    let rem := Nat.mod w0 6
    Nat.mul k (Nat.add (Nat.add (Nat.mul (Nat.add a0 aL) (gradeAHalf rem))
                                (Nat.mul (Nat.add w0 wL) (gradeBHalf rem)))
                       (gradeC rem))

private def sourceSumFast (a w b u n : ℕ) : PairN :=
  let hi := seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))
  let lo := Nat.add (Nat.add (Nat.add (lowSourceLane a w b u n 0) (lowSourceLane a w b u n 1))
                             (Nat.add (lowSourceLane a w b u n 2) (lowSourceLane a w b u n 3)))
                    (Nat.add (lowSourceLane a w b u n 4) (lowSourceLane a w b u n 5))
  (Nat.add hi.1 lo, hi.2)

private theorem lowSourceLane_eq {a w b u n : ℕ} (r : ℕ) (hr : r < 6)
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    (lowSourceLane a w b u n r : ℤ) =
      ∑ j ∈ range (lane n 6 r),
        let ai := a - (r + 6 * j) * b
        let wi := w - (r + 6 * j) * u
        ((ai * gradeA (wi % 6) + wi * gradeB (wi % 6) + gradeC (wi % 6) : ℕ) : ℤ) := by
  unfold lowSourceLane
  dsimp only
  have hk_eq : Nat.div (Nat.add n (Nat.sub 5 r)) 6 = lane n 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane n 6 r with
  | zero => simp
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < n := fun j hj =>
      (lane_lt (by decide : 0 < 6)).mp (by omega)
    let ax : ℕ → ℕ := fun j => a - (r + 6 * j) * b
    let wx : ℕ → ℕ := fun j => w - (r + 6 * j) * u
    have hax : ∀ j, j < k' + 1 → (ax j : ℤ) = ((a : ℤ) - r * b) + (j : ℤ) * (-(6 * (b : ℤ))) := by
      intro j hj
      dsimp only [ax]
      rw [Nat.cast_sub (ha _ (hlt j hj))]; push_cast; ring
    have hwx : ∀ j, j < k' + 1 → (wx j : ℤ) = ((w : ℤ) - r * u) + (j : ℤ) * (-(6 * (u : ℤ))) := by
      intro j hj
      dsimp only [wx]
      rw [Nat.cast_sub (hw _ (hlt j hj))]; push_cast; ring
    have hrem : ∀ j, j < k' + 1 → wx j % 6 = (w - r * u) % 6 := by
      intro j hj
      have h1 : (wx j : ℤ) = ((w - r * u : ℕ) : ℤ) + (6 : ℕ) * (-(j : ℤ) * u) := by
        rw [hwx j hj, Nat.cast_sub (hw r (by have := hlt 0 (by omega); omega))]; push_cast; ring
      rw [lane_mod (m := 6) h1, ← Int.natCast_emod, Int.toNat_natCast]
    have hsa := sum_affine_nat (k' + 1) ax ((a : ℤ) - r * b) (-(6 * (b : ℤ))) hax
    have hsw := sum_affine_nat (k' + 1) wx ((w : ℤ) - r * u) (-(6 * (u : ℤ))) hwx
    have ha0 : ax 0 = a - r * b := by simp [ax]
    have hw0 : wx 0 = w - r * u := by simp [wx]
    have haL : ax k' = a - r * b - 6 * k' * b := by
      dsimp only [ax]; rw [Nat.add_mul, Nat.sub_add_eq]
    have hwL : wx k' = w - r * u - 6 * k' * u := by
      dsimp only [wx]; rw [Nat.add_mul, Nat.sub_add_eq]
    rw [ha0, Nat.add_sub_cancel, haL] at hsa
    rw [hw0, Nat.add_sub_cancel, hwL] at hsw
    have hsum_nat :
        ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
        (k' + 1) * ((a - r * b + (a - r * b - 6 * k' * b)) * gradeAHalf ((w - r * u) % 6) +
                    (w - r * u + (w - r * u - 6 * k' * u)) * gradeBHalf ((w - r * u) % 6) +
                    gradeC ((w - r * u) % 6)) := by
      have hcongr : ∑ j ∈ range (k' + 1), (ax j * gradeA (wx j % 6) + wx j * gradeB (wx j % 6) + gradeC (wx j % 6)) =
          ∑ j ∈ range (k' + 1), (ax j * (2 * gradeAHalf ((w - r * u) % 6)) +
                                 wx j * (2 * gradeBHalf ((w - r * u) % 6)) + gradeC ((w - r * u) % 6)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hrem j (mem_range.mp hj), gradeAHalf_eq, gradeBHalf_eq]
      rw [hcongr, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_range, smul_eq_mul]
      have t1 : (∑ j ∈ range (k' + 1), ax j) * (2 * gradeAHalf ((w - r * u) % 6)) =
          (k' + 1) * ((a - r * b + (a - r * b - 6 * k' * b)) * gradeAHalf ((w - r * u) % 6)) := by
        rw [show (∑ j ∈ range (k' + 1), ax j) * (2 * gradeAHalf ((w - r * u) % 6)) =
              (2 * ∑ j ∈ range (k' + 1), ax j) * gradeAHalf ((w - r * u) % 6) by ring, hsa]; ring
      have t2 : (∑ j ∈ range (k' + 1), wx j) * (2 * gradeBHalf ((w - r * u) % 6)) =
          (k' + 1) * ((w - r * u + (w - r * u - 6 * k' * u)) * gradeBHalf ((w - r * u) % 6)) := by
        rw [show (∑ j ∈ range (k' + 1), wx j) * (2 * gradeBHalf ((w - r * u) % 6)) =
              (2 * ∑ j ∈ range (k' + 1), wx j) * gradeBHalf ((w - r * u) % 6) by ring, hsw]; ring
      rw [t1, t2]; ring
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_nat.symm

private theorem amt_sourceSumFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (sourceSumFast a w b u n) = ∑ i ∈ range n, amt (sourceN (a - i * b) (w - i * u)) := by
  unfold sourceSumFast
  dsimp only
  have hFourth : Fourth n (fun i => amt (highSourceFast (a - i * b) (w - i * u))) := by
    apply Fourth.transfer (g := fun i =>
      let A : ℤ := (a : ℤ) - i * b
      let W : ℤ := (w : ℤ) - i * u
      A * (24 * W ^ 3 + 252 * W ^ 2 + 792 * W) - (11 * W ^ 4 + 94 * W ^ 3 + 132 * W ^ 2))
    · intro i _; dsimp only; push_cast; ring
    · intro i hi
      dsimp only [highSourceFast, amt]
      simp only [fAdd_eq, fMul_eq]
      push_cast
      rw [Nat.cast_sub (ha i hi), Nat.cast_sub (hw i hi)]; push_cast; ring
  have hHi : amt (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) =
      ∑ i ∈ range n, amt (highSourceFast (a - i * b) (w - i * u)) := by
    simp only [fSub_eq, fMul_eq]
    rw [amt_seriesFast, amt_series hFourth]
  have hLo : ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
      (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
      (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) =
      ∑ i ∈ range n,
        let ai := a - i * b
        let wi := w - i * u
        ((ai * gradeA (wi % 6) + wi * gradeB (wi % 6) + gradeC (wi % 6) : ℕ) : ℤ) := by
    have hL6 : ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
        (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
        (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) =
        ∑ r ∈ range 6, (lowSourceLane a w b u n r : ℤ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring
    rw [hL6, ← by_lane (by decide : 0 < 6) _ n]
    exact sum_congr rfl fun r hr => lowSourceLane_eq r (mem_range.mp hr) ha hw
  have hsplit : ∀ i, amt (sourceN (a - i * b) (w - i * u)) =
      amt (highSourceFast (a - i * b) (w - i * u)) +
      (((a - i * b) * gradeA ((w - i * u) % 6) + (w - i * u) * gradeB ((w - i * u) % 6) +
        gradeC ((w - i * u) % 6) : ℕ) : ℤ) := by
    intro i; unfold sourceN highSourceFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  have hA : amt (Nat.add (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))).1
      (Nat.add (Nat.add (Nat.add (lowSourceLane a w b u n 0) (lowSourceLane a w b u n 1))
                        (Nat.add (lowSourceLane a w b u n 2) (lowSourceLane a w b u n 3)))
               (Nat.add (lowSourceLane a w b u n 4) (lowSourceLane a w b u n 5))),
      (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))).2) =
      amt (seriesFast n (fun i => highSourceFast (Nat.sub a (Nat.mul i b)) (Nat.sub w (Nat.mul i u)))) +
      ((lowSourceLane a w b u n 0 + lowSourceLane a w b u n 1 +
        (lowSourceLane a w b u n 2 + lowSourceLane a w b u n 3) +
        (lowSourceLane a w b u n 4 + lowSourceLane a w b u n 5) : ℕ) : ℤ) := by
    unfold amt; dsimp only; simp only [fAdd_eq]; push_cast; ring
  rw [hA, hHi, hLo, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (hsplit i).symm

private def highOneFast (x : ℕ) : PairN :=
  let x2 := Nat.add x 2
  (Nat.mul (Nat.mul (Nat.mul 18 x) (Nat.mul x2 x2)) (Nat.add x 4), 0)

private def highTwoFast (x : ℕ) : PairN :=
  let x2 := Nat.add x 2
  let x2sq := Nat.mul x2 x2
  (Nat.mul (Nat.mul (Nat.mul 9 x) x) x2sq, Nat.mul (Nat.mul 18 x) x2sq)

private def highThreeFast (x : ℕ) : PairN :=
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  (Nat.add (Nat.mul 2 x4) (Nat.mul 72 x),
   Nat.add (Nat.add (Nat.mul 8 x3) (Nat.mul 12 x2)) 54)

private def enterFast (a b p q : ℕ) : ℕ :=
  if Nat.ble (Nat.add q 1) p then
    let d := Nat.sub p q
    Nat.div (Nat.sub (Nat.add (Nat.sub b a) d) 1) d
  else 0

private theorem enterFast_eq (a b p q : ℕ) : enterFast a b p q = enter a b p q := by
  unfold enterFast enter
  cases h : Nat.ble (Nat.add q 1) p
  · have := fBle_false h; simp only [fAdd_eq] at this
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬q < p by omega)]
  · rw [Nat.ble_eq, fAdd_eq] at h
    simp only [↓reduceIte, if_pos (show q < p by omega)]
    rfl

private def leaveFast (a b p q n : ℕ) : ℕ :=
  if Nat.ble (Nat.add p 1) q then
    let d := Nat.sub q p
    fMin n (Nat.div (Nat.sub (Nat.add a d) b) d)
  else if Nat.beq p q && Nat.ble (Nat.add a 1) b then 0 else n

private theorem leaveFast_eq (a b p q n : ℕ) : leaveFast a b p q n = leave a b p q n := by
  unfold leaveFast leave
  cases h1 : Nat.ble (Nat.add p 1) q
  · have hlt := fBle_false h1; simp only [fAdd_eq] at hlt
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg (show ¬p < q by omega)]
    by_cases h2 : p = q ∧ a < b
    · have hb : (Nat.beq p q && Nat.ble (Nat.add a 1) b) = true := by
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, fAdd_eq]; omega
      rw [if_pos hb, if_pos h2]
    · have hb : ¬((Nat.beq p q && Nat.ble (Nat.add a 1) b) = true) := by
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, fAdd_eq]; omega
      rw [if_neg hb, if_neg h2]
  · rw [Nat.ble_eq, fAdd_eq] at h1
    simp only [↓reduceIte, if_pos (show p < q by omega), fMin_eq]
    rfl

private def clipAt (a b p q lo i : ℕ) : ℕ :=
  let idx := Nat.add lo i
  Nat.sub (Nat.add a (Nat.mul idx p)) (Nat.add b (Nat.mul idx q))

private def clipOneFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highOneFast (clipAt a b p q lo i))
    let k0 := Nat.div (Nat.add len 1) 2
    let k1 := Nat.div len 2
    let m0 := if Nat.beq k0 0 then 0 else Nat.mul k0 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 0) 2))
    let m1 := if Nat.beq k1 0 then 0 else Nat.mul k1 (Nat.mul 54 (Nat.mod (clipAt a b p q lo 1) 2))
    (Nat.add hiP.1 (Nat.add m0 m1), hiP.2)

private def clipTwoFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))
    let k0 := Nat.div (Nat.add len 1) 2
    let k1 := Nat.div len 2
    let m0 :=
      if Nat.beq k0 0 then 0
      else
        let x0 := clipAt a b p q lo 0
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else
          let xL := clipAt a b p q lo (Nat.mul 2 (Nat.sub k0 1))
          Nat.mul (Nat.mul 27 k0) (Nat.add 1 (Nat.add x0 xL))
    let m1 :=
      if Nat.beq k1 0 then 0
      else
        let x0 := clipAt a b p q lo 1
        if Nat.beq (Nat.mod x0 2) 0 then 0
        else
          let xL := clipAt a b p q lo (Nat.add 1 (Nat.mul 2 (Nat.sub k1 1)))
          Nat.mul (Nat.mul 27 k1) (Nat.add 1 (Nat.add x0 xL))
    (Nat.add hiP.1 (Nat.add m0 m1), hiP.2)

private def lowThreeLane (a b p q lo len r : ℕ) : PairN :=
  let k := Nat.div (Nat.add len (Nat.sub 5 r)) 6
  if Nat.beq k 0 then (0, 0)
  else
    let x0 := clipAt a b p q lo r
    let xL := clipAt a b p q lo (Nat.add r (Nat.mul 6 (Nat.sub k 1)))
    let pos := Nat.mul k (coefPlus (Nat.mod x0 6))
    let r3 := Nat.mod x0 3
    let neg := if Nat.beq r3 0 then 0 else Nat.mul (Nat.mul (Nat.mul 16 r3) k) (Nat.add x0 xL)
    (pos, neg)

private def clipThreeFast (a b p q n : ℕ) : PairN :=
  let lo := enterFast a b p q
  let hi := leaveFast a b p q n
  if Nat.ble hi lo then (0, 0)
  else
    let len := Nat.sub hi lo
    let hiP := seriesFast len (fun i => highThreeFast (clipAt a b p q lo i))
    let l01 := plusNFast (lowThreeLane a b p q lo len 0) (lowThreeLane a b p q lo len 1)
    let l23 := plusNFast (lowThreeLane a b p q lo len 2) (lowThreeLane a b p q lo len 3)
    let l45 := plusNFast (lowThreeLane a b p q lo len 4) (lowThreeLane a b p q lo len 5)
    plusNFast hiP (plusNFast (plusNFast l01 l23) l45)

private theorem clipAt_affine {a b p q n : ℕ} (i : ℕ)
    (hi : i < leave a b p q n - enter a b p q) :
    (clipAt a b p q (enter a b p q) i : ℤ) =
      ((a : ℤ) + (enter a b p q : ℤ) * p - (b + (enter a b p q : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q) := by
  have hc := (clip a b p q (enter a b p q + i) n).mp ⟨by omega, by omega⟩
  unfold clipAt; dsimp only; simp only [fAdd_eq, fSub_eq, fMul_eq]
  rw [Nat.cast_sub hc.2]; push_cast; ring

private theorem amt_clipOneFast (a b p q n : ℕ) :
    amt (clipOneFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjOne (clipAt a b p q (enter a b p q) i)) := by
  unfold clipOneFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highOneFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        18 * y * (y + 2) ^ 2 * (y + 4))
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highOneFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highOneFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLane : ∀ r, r < 2 →
        ((if Nat.beq (lane len 2 r) 0 then 0 else lane len 2 r * (54 * (clipAt a b p q lo r % 2)) : ℕ) : ℤ) =
        ∑ j ∈ range (lane len 2 r), ((54 * (clipAt a b p q lo (r + 2 * j) % 2) : ℕ) : ℤ) := by
      intro r hr
      cases hk : lane len 2 r with
      | zero => simp
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        rw [hbeq, if_neg (by decide)]
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj =>
          (lane_lt (by decide : 0 < 2)).mp (by omega)
        have hmod : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 2 * j) % 2 = clipAt a b p q lo r % 2 := by
          intro j hj
          have h1 : (clipAt a b p q lo (r + 2 * j) : ℤ) =
              (clipAt a b p q lo r : ℤ) + (2 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          rw [lane_mod (m := 2) h1, ← Int.natCast_emod, Int.toNat_natCast]
        have hcongr : ∑ j ∈ range (k' + 1), ((54 * (clipAt a b p q lo (r + 2 * j) % 2) : ℕ) : ℤ) =
            ∑ _j ∈ range (k' + 1), ((54 * (clipAt a b p q lo r % 2) : ℕ) : ℤ) :=
          sum_congr rfl fun j hj => by rw [hmod j (mem_range.mp hj)]
        rw [hcongr, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hl0 : (len + 1) / 2 = lane len 2 0 := by unfold lane; omega
    have hl1 : len / 2 = lane len 2 1 := by unfold lane; omega
    have hModSum : (((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
        (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2))) : ℕ) : ℤ) =
        ∑ i ∈ range len, ((54 * (clipAt a b p q lo i % 2) : ℕ) : ℤ) := by
      rw [← by_lane (by decide : 0 < 2) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1, hLane 0 (by decide), hLane 1 (by decide)]
      simp only [zero_add]
    have hA : amt ((seriesFast len (fun i => highOneFast (clipAt a b p q lo i))).1 +
        ((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
         (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2)))),
        (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))).2) =
        amt (seriesFast len (fun i => highOneFast (clipAt a b p q lo i))) +
        (((if Nat.beq ((len + 1) / 2) 0 then 0 else (len + 1) / 2 * (54 * (clipAt a b p q lo 0 % 2))) +
          (if Nat.beq (len / 2) 0 then 0 else len / 2 * (54 * (clipAt a b p q lo 1 % 2))) : ℕ) : ℤ) := by
      unfold amt; dsimp only; push_cast; ring
    rw [hA, hHi, hModSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjOne highOneFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_clipTwoFast (a b p q n : ℕ) :
    amt (clipTwoFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjTwo (clipAt a b p q (enter a b p q) i)) := by
  unfold clipTwoFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, fAdd_eq, fDiv_eq, fMul_eq, fMod_eq]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highTwoFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        9 * y ^ 2 * (y + 2) ^ 2 - 18 * y * (y + 2) ^ 2)
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highTwoFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highTwoFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLane : ∀ r, r < 2 →
        ((if Nat.beq (lane len 2 r) 0 then 0
          else if Nat.beq (clipAt a b p q lo r % 2) 0 then 0
          else 27 * lane len 2 r * (1 + (clipAt a b p q lo r + clipAt a b p q lo (r + 2 * (lane len 2 r - 1)))) : ℕ) : ℤ) =
        ∑ j ∈ range (lane len 2 r), ((27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j)) : ℕ) : ℤ) := by
      intro r hr
      cases hk : lane len 2 r with
      | zero => simp
      | succ k' =>
        have hbeq : Nat.beq (k' + 1) 0 = false := rfl
        rw [hbeq, if_neg (by decide), Nat.add_sub_cancel]
        have hlt : ∀ j, j < k' + 1 → r + 2 * j < len := fun j hj =>
          (lane_lt (by decide : 0 < 2)).mp (by omega)
        have hmod : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 2 * j) % 2 = clipAt a b p q lo r % 2 := by
          intro j hj
          have h1 : (clipAt a b p q lo (r + 2 * j) : ℤ) =
              (clipAt a b p q lo r : ℤ) + (2 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          rw [lane_mod (m := 2) h1, ← Int.natCast_emod, Int.toNat_natCast]
        have hrem2 : clipAt a b p q lo r % 2 = 0 ∨ clipAt a b p q lo r % 2 = 1 := by omega
        rcases hrem2 with hm0 | hm1
        · rw [hm0, show Nat.beq 0 0 = true from rfl, if_pos rfl]
          have hcongr : ∑ j ∈ range (k' + 1), ((27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j)) : ℕ) : ℤ) = 0 := by
            refine sum_eq_zero fun j hj => ?_; rw [hmod j (mem_range.mp hj), hm0]; simp
          rw [hcongr]; rfl
        · rw [hm1, show Nat.beq 1 0 = false from rfl, if_neg (by decide)]
          let vx : ℕ → ℕ := fun j => clipAt a b p q lo (r + 2 * j)
          have hvx : ∀ j, j < k' + 1 → (vx j : ℤ) = (clipAt a b p q lo r : ℤ) + (j : ℤ) * (2 * ((p : ℤ) - q)) := by
            intro j hj; dsimp only [vx]
            rw [clipAt_affine (r + 2 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
            push_cast; ring
          have hsa := sum_affine_nat (k' + 1) vx (clipAt a b p q lo r : ℤ) (2 * ((p : ℤ) - q)) hvx
          have hv0 : vx 0 = clipAt a b p q lo r := by simp [vx]
          have hvL : vx k' = clipAt a b p q lo (r + 2 * k') := rfl
          rw [hv0, Nat.add_sub_cancel, hvL] at hsa
          have hsum_nat :
              ∑ j ∈ range (k' + 1), (27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j))) =
              27 * (k' + 1) * (1 + (clipAt a b p q lo r + clipAt a b p q lo (r + 2 * k'))) := by
            have hcongr : ∑ j ∈ range (k' + 1), (27 * (clipAt a b p q lo (r + 2 * j) % 2) * (1 + 2 * clipAt a b p q lo (r + 2 * j))) =
                ∑ j ∈ range (k' + 1), (27 + 27 * (2 * vx j)) := by
              refine sum_congr rfl fun j hj => ?_
              rw [hmod j (mem_range.mp hj), hm1]; dsimp only [vx]; ring
            rw [hcongr, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, ← mul_sum, hsa]; ring
          rw [← Nat.cast_sum]; exact_mod_cast hsum_nat.symm
    have hl0 : (len + 1) / 2 = lane len 2 0 := by unfold lane; omega
    have hl1 : len / 2 = lane len 2 1 := by unfold lane; omega
    have hModSum : (((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
          else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
        (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
          else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1))))) : ℕ) : ℤ) =
        ∑ i ∈ range len, ((27 * (clipAt a b p q lo i % 2) * (1 + 2 * clipAt a b p q lo i) : ℕ) : ℤ) := by
      rw [← by_lane (by decide : 0 < 2) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Nat.cast_add, hl0, hl1]
      have h0z : 0 + 2 * (lane len 2 0 - 1) = 2 * (lane len 2 0 - 1) := zero_add _
      have hL0 := hLane 0 (by decide)
      rw [h0z] at hL0
      rw [hL0, hLane 1 (by decide)]
      simp only [zero_add]
    have hA : amt ((seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))).1 +
        ((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
            else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
         (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
            else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1)))))),
        (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))).2) =
        amt (seriesFast len (fun i => highTwoFast (clipAt a b p q lo i))) +
        (((if Nat.beq ((len + 1) / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 0 % 2) 0 then 0
            else 27 * ((len + 1) / 2) * (1 + (clipAt a b p q lo 0 + clipAt a b p q lo (2 * ((len + 1) / 2 - 1))))) +
          (if Nat.beq (len / 2) 0 then 0 else if Nat.beq (clipAt a b p q lo 1 % 2) 0 then 0
            else 27 * (len / 2) * (1 + (clipAt a b p q lo 1 + clipAt a b p q lo (1 + 2 * (len / 2 - 1))))) : ℕ) : ℤ) := by
      unfold amt; dsimp only; push_cast; ring
    rw [hA, hHi, hModSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjTwo highTwoFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private theorem amt_lowThreeLane (a b p q n r : ℕ) (hr : r < 6) :
    amt (lowThreeLane a b p q (enter a b p q) (leave a b p q n - enter a b p q) r) =
      ∑ j ∈ range (lane (leave a b p q n - enter a b p q) 6 r),
        ((coefPlus (clipAt a b p q (enter a b p q) (r + 6 * j) % 6) : ℤ) -
         ((32 * (clipAt a b p q (enter a b p q) (r + 6 * j) % 3) * clipAt a b p q (enter a b p q) (r + 6 * j) : ℕ) : ℤ)) := by
  set lo := enter a b p q
  set len := leave a b p q n - enter a b p q
  unfold lowThreeLane
  dsimp only
  have hk_eq : Nat.div (Nat.add len (Nat.sub 5 r)) 6 = lane len 6 r := by
    unfold lane; simp only [fDiv_eq, fAdd_eq, fSub_eq]; congr 1; omega
  rw [hk_eq]
  cases hk : lane len 6 r with
  | zero => simp [amt]
  | succ k' =>
    have hbeq : Nat.beq (k' + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    simp only [fAdd_eq, fSub_eq, fMul_eq, fMod_eq, Nat.add_sub_cancel]
    have hlt : ∀ j, j < k' + 1 → r + 6 * j < len := fun j hj =>
      (lane_lt (by decide : 0 < 6)).mp (by omega)
    have hmod6 : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 6 * j) % 6 = clipAt a b p q lo r % 6 := by
      intro j hj
      have h1 : (clipAt a b p q lo (r + 6 * j) : ℤ) =
          (clipAt a b p q lo r : ℤ) + (6 : ℕ) * ((j : ℤ) * ((p : ℤ) - q)) := by
        rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
        push_cast; ring
      rw [lane_mod (m := 6) h1, ← Int.natCast_emod, Int.toNat_natCast]
    have hmod3 : ∀ j, j < k' + 1 → clipAt a b p q lo (r + 6 * j) % 3 = clipAt a b p q lo r % 3 := by
      intro j hj
      have h1 : (clipAt a b p q lo (r + 6 * j) : ℤ) =
          (clipAt a b p q lo r : ℤ) + (3 : ℕ) * (2 * ((j : ℤ) * ((p : ℤ) - q))) := by
        rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
        push_cast; ring
      rw [lane_mod (m := 3) h1, ← Int.natCast_emod, Int.toNat_natCast]
    let vx : ℕ → ℕ := fun j => clipAt a b p q lo (r + 6 * j)
    have hvx : ∀ j, j < k' + 1 → (vx j : ℤ) = (clipAt a b p q lo r : ℤ) + (j : ℤ) * (6 * ((p : ℤ) - q)) := by
      intro j hj; dsimp only [vx]
      rw [clipAt_affine (r + 6 * j) (hlt j hj), clipAt_affine r (by have := hlt 0 (by omega); omega)]
      push_cast; ring
    have hsa := sum_affine_nat (k' + 1) vx (clipAt a b p q lo r : ℤ) (6 * ((p : ℤ) - q)) hvx
    have hv0 : vx 0 = clipAt a b p q lo r := by simp [vx]
    have hvL : vx k' = clipAt a b p q lo (r + 6 * k') := rfl
    rw [hv0, Nat.add_sub_cancel, hvL] at hsa
    have hPos : (((k' + 1) * coefPlus (clipAt a b p q lo r % 6) : ℕ) : ℤ) =
        ∑ j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo (r + 6 * j) % 6) : ℤ) := by
      have hc : ∑ j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo (r + 6 * j) % 6) : ℤ) =
          ∑ _j ∈ range (k' + 1), (coefPlus (clipAt a b p q lo r % 6) : ℤ) :=
        sum_congr rfl fun j hj => by rw [hmod6 j (mem_range.mp hj)]
      rw [hc, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hNeg : ((if Nat.beq (clipAt a b p q lo r % 3) 0 then 0
          else 16 * (clipAt a b p q lo r % 3) * (k' + 1) * (clipAt a b p q lo r + clipAt a b p q lo (r + 6 * k')) : ℕ) : ℤ) =
        ∑ j ∈ range (k' + 1), ((32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j) : ℕ) : ℤ) := by
      have hcongr : ∑ j ∈ range (k' + 1), (32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j)) =
          16 * (clipAt a b p q lo r % 3) * (k' + 1) * (clipAt a b p q lo r + clipAt a b p q lo (r + 6 * k')) := by
        have h1 : ∑ j ∈ range (k' + 1), (32 * (clipAt a b p q lo (r + 6 * j) % 3) * clipAt a b p q lo (r + 6 * j)) =
            16 * (clipAt a b p q lo r % 3) * (2 * ∑ j ∈ range (k' + 1), vx j) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hmod3 j (mem_range.mp hj)]; dsimp only [vx]; ring
        rw [h1, hsa]; ring
      rw [← Nat.cast_sum, hcongr]
      cases h3 : clipAt a b p q lo r % 3 with
      | zero => simp
      | succ m3 =>
        have hne : Nat.beq (m3 + 1) 0 = false := rfl
        rw [hne, if_neg (by decide)]
    rw [sum_sub_distrib, ← hPos, ← hNeg]
    rfl

private theorem amt_clipThreeFast (a b p q n : ℕ) :
    amt (clipThreeFast a b p q n) = ∑ i ∈ range (leave a b p q n - enter a b p q), amt (adjThree (clipAt a b p q (enter a b p q) i)) := by
  unfold clipThreeFast
  dsimp only
  rw [enterFast_eq, leaveFast_eq]
  set lo := enter a b p q
  set hi := leave a b p q n
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte, fSub_eq, amt_plusNFast]
    set len := hi - lo
    have hF : Fourth len (fun i => amt (highThreeFast (clipAt a b p q lo i))) := by
      apply Fourth.transfer (g := fun i =>
        let y : ℤ := ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) + (i : ℤ) * ((p : ℤ) - q)
        2 * y ^ 4 + 72 * y - (8 * y ^ 3 + 12 * y ^ 2 + 54))
      · intro i _; dsimp only
        generalize ((a : ℤ) + (lo : ℤ) * p - (b + (lo : ℤ) * q)) = c0
        generalize ((p : ℤ) - q) = d0
        push_cast; ring
      · intro i hlt
        dsimp only [highThreeFast, amt]; simp only [fAdd_eq, fMul_eq]
        push_cast; rw [clipAt_affine i hlt]; ring
    have hHi : amt (seriesFast len (fun i => highThreeFast (clipAt a b p q lo i))) =
        ∑ i ∈ range len, amt (highThreeFast (clipAt a b p q lo i)) := by
      rw [amt_seriesFast, amt_series hF]
    have hLo : amt (lowThreeLane a b p q lo len 0) + amt (lowThreeLane a b p q lo len 1) +
        (amt (lowThreeLane a b p q lo len 2) + amt (lowThreeLane a b p q lo len 3)) +
        (amt (lowThreeLane a b p q lo len 4) + amt (lowThreeLane a b p q lo len 5)) =
        ∑ i ∈ range len,
          ((coefPlus (clipAt a b p q lo i % 6) : ℤ) -
           ((32 * (clipAt a b p q lo i % 3) * clipAt a b p q lo i : ℕ) : ℤ)) := by
      rw [← by_lane (by decide : 0 < 6) _ len]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [lo, len, hi]
      rw [amt_lowThreeLane a b p q n 0 (by decide), amt_lowThreeLane a b p q n 1 (by decide),
          amt_lowThreeLane a b p q n 2 (by decide), amt_lowThreeLane a b p q n 3 (by decide),
          amt_lowThreeLane a b p q n 4 (by decide), amt_lowThreeLane a b p q n 5 (by decide)]
      simp only [zero_add]
      ring
    rw [hHi, hLo, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold adjThree highThreeFast amt; dsimp only; simp only [fAdd_eq, fMul_eq]; push_cast; ring
  · rw [Nat.ble_eq] at hle
    simp only [↓reduceIte, Nat.sub_eq_zero_of_le hle, range_zero, sum_empty, amt]; rfl

private def runningFast (a w b u n : ℕ) : PairN :=
  if Nat.beq n 0 then (0, 0)
  else
    let a1 := Nat.add a 1
    plusNFast
      (plusNFast (sourceSumFast a w b u n) (clipOneFast w a1 b u n))
      (plusNFast (flipNFast (clipTwoFast w (Nat.mul 2 a1) (Nat.mul 2 b) u n))
                 (clipThreeFast w (Nat.mul 3 a1) (Nat.mul 3 b) u n))

private theorem amt_runningFast {a w b u n : ℕ}
    (ha : ∀ i, i < n → i * b ≤ a) (hw : ∀ i, i < n → i * u ≤ w) :
    amt (runningFast a w b u n) = amt (running a w b u n) := by
  rw [amt_running ha hw]
  unfold runningFast
  cases n with
  | zero => simp [amt]
  | succ m =>
    have hbeq : Nat.beq (m + 1) 0 = false := rfl
    rw [hbeq, if_neg (by decide)]
    dsimp only
    simp only [amt_plusNFast, amt_flipNFast, fAdd_eq, fMul_eq,
      amt_sourceSumFast ha hw, amt_clipOneFast, amt_clipTwoFast, amt_clipThreeFast]
    have hclip : ∀ (f : ℕ → PairN) (md : ℕ), 0 < md → Regular md f →
        ∀ (a0 b0 p0 q0 : ℕ) (x y : ℕ → ℕ),
        (∀ i, i < m + 1 → x i + (b0 + i * q0) = y i + (a0 + i * p0)) →
        ∑ i ∈ range (leave a0 b0 p0 q0 (m + 1) - enter a0 b0 p0 q0), amt (f (clipAt a0 b0 p0 q0 (enter a0 b0 p0 q0) i)) =
        ∑ i ∈ range (m + 1), amt (adjust f (x i) (y i)) := by
      intro f md hmd hf a0 b0 p0 q0 x y hxy
      rw [← amt_clipped hf hmd hxy]
      unfold clipped; dsimp only
      rw [hf.group hmd (a0 + (enter a0 b0 p0 q0 : ℤ) * p0 - (b0 + (enter a0 b0 p0 q0 : ℤ) * q0)) ((p0 : ℤ) - q0)]
      · rfl
      · intro i hi
        have hc := (clip a0 b0 p0 q0 (enter a0 b0 p0 q0 + i) (m + 1)).mp ⟨by omega, by omega⟩
        rw [Nat.cast_sub hc.2]; push_cast; ring
    have hx1 : ∀ i, i < m + 1 → w - i * u + (a + 1 + i * u) = (a - i * b + 1) + (w + i * b) := by
      intro i hi; have := ha i hi; have := hw i hi; omega
    have hxt (t : ℕ) : ∀ i, i < m + 1 → w - i * u + (t * (a + 1) + i * u) = t * (a - i * b + 1) + (w + i * (t * b)) := by
      intro i hi
      have he := Nat.sub_add_cancel (hw i hi)
      have hf := congrArg (fun v => t * v) (Nat.sub_add_cancel (ha i hi))
      linarith only [he, hf]
    rw [hclip adjOne 2 (by decide) reg_one w (a + 1) b u (fun i => w - i * u) (fun i => a - i * b + 1) hx1,
        hclip adjTwo 2 (by decide) reg_two w (2 * (a + 1)) (2 * b) u (fun i => w - i * u) (fun i => 2 * (a - i * b + 1)) (hxt 2),
        hclip adjThree 6 (by decide) reg_three w (3 * (a + 1)) (3 * b) u (fun i => w - i * u) (fun i => 3 * (a - i * b + 1)) (hxt 3)]
    simp only [rubric, amt_plus, amt_flip, sum_add_distrib, sum_neg_distrib]

private def tailFast (a w b u n : ℕ) : PairN :=
  let m := fMin n (fMin (Nat.div a b) (Nat.div w u))
  runningFast (Nat.sub a b) (Nat.sub w u) b u m

private theorem amt_tailFast (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailFast a w b u n) = amt (tailI a w b u n) := by
  unfold tailFast tailI
  dsimp only
  rw [fMin_eq, fMin_eq, fSub_eq, fSub_eq, fDiv_eq, fDiv_eq]
  apply amt_runningFast
  · intro i hi
    have h1 : i < a / b := lt_of_lt_of_le hi ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : (i + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp h1
    rw [Nat.add_mul, one_mul] at h2; omega
  · intro i hi
    have h1 : i < w / u := lt_of_lt_of_le hi ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (i + 1) * u ≤ w := (Nat.le_div_iff_mul_le hu).mp h1
    rw [Nat.add_mul, one_mul] at h2; omega

private def occFast (a w b u r t z : ℕ) : ℕ :=
  let x :=
    if Nat.beq z 0 then tailFast a w (Nat.add b r) (Nat.add u t) a
    else
      plusNFast (tailFast a w b u z)
                (tailFast (Nat.sub a (Nat.mul z b)) (Nat.sub w (Nat.mul z u))
                          (Nat.add b r) (Nat.add u t) (Nat.sub a z))
  Nat.div (Nat.sub x.1 x.2) 864

private theorem occFast_eq (hb : 0 < b) (hu : 0 < u) (ha : z * b ≤ a) (hw : z * u ≤ w) (r t : ℕ) :
    occFast a w b u r t z = occI a w b u r t z := by
  set xPair : PairN :=
    if Nat.beq z 0 then tailFast a w (Nat.add b r) (Nat.add u t) a
    else plusNFast (tailFast a w b u z)
      (tailFast (Nat.sub a (Nat.mul z b)) (Nat.sub w (Nat.mul z u))
                (Nat.add b r) (Nat.add u t) (Nat.sub a z))
  set yPair : PairN := floorN a w b u r t z
  have he : amt xPair = amt yPair := by
    dsimp only [xPair, yPair]
    cases z with
    | zero =>
      have hbeq : Nat.beq 0 0 = true := rfl
      rw [hbeq, if_pos rfl, fAdd_eq, fAdd_eq, amt_tailFast (by omega) (by omega)]
      simp only [floorN, amt_plus, headI, show (0 : ℕ) ≤ 24 by decide, ↓reduceIte, totalN,
        Nat.zero_mul, Nat.sub_zero]
      change amt (tailI a w (b + r) (u + t) a) = ((0 : ℕ) : ℤ) - (0 : ℕ) + amt (tailI a w (b + r) (u + t) a)
      omega
    | succ z' =>
      have hbeq : Nat.beq (z' + 1) 0 = false := rfl
      rw [hbeq, if_neg (by decide), amt_plusNFast, fSub_eq, fSub_eq, fSub_eq, fMul_eq, fMul_eq, fAdd_eq, fAdd_eq,
          amt_tailFast hb hu, amt_tailFast (by omega) (by omega)]
      simp only [floorN, amt_plus]
      congr 1
      rw [tailI_eq hb hu, headI_eq hb hu, mul_sum]
      exact sum_congr rfl (fun _ _ => (debitI_eq ..).symm)
  have hpos : amt yPair = 864 * occupancy a w b u r t z a :=
    floorN_eq hb hu ha hw r t
  have hXY : (xPair.1 : ℤ) - xPair.2 = (yPair.1 : ℤ) - yPair.2 := he
  have hY0 : (0 : ℤ) ≤ (yPair.1 : ℤ) - yPair.2 := by rw [← amt, hpos]; positivity
  change (xPair.1 - xPair.2) / 864 = (yPair.1 - yPair.2) / 864
  have hsub : xPair.1 - xPair.2 = yPair.1 - yPair.2 := by omega
  rw [hsub]

private def power4Fast (z k n : ℕ) : ℕ :=
  let x := Nat.add z k
  let q := Nat.add (Nat.div z k) 1
  let m0 := fMin n q
  let y := Nat.sub x (Nat.mul m0 k)
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  let x5 := Nat.mul x4 x
  let y2 := Nat.mul y y
  let y3 := Nat.mul y2 y
  let y4 := Nat.mul y2 y2
  let y5 := Nat.mul y4 y
  let k2 := Nat.mul k k
  let k4 := Nat.mul k2 k2
  let pos := Nat.add (Nat.add (Nat.mul 6 x5) (Nat.mul (Nat.mul 10 k2) x3))
                     (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                     (Nat.add (Nat.mul 6 y5) (Nat.mul (Nat.mul 10 k2) y3))
  Nat.div (Nat.sub pos neg) (Nat.mul 30 k)

private theorem power4Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power4Fast z k n = powerI z k n 4 := by
  unfold power4Fast powerI fourthPos fourthNeg
  dsimp only
  rw [if_pos ⟨rfl, hk⟩, fMin_eq]
  simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]
  congr 1; congr 1 <;> ring

private def power34Fast (z k n : ℕ) : ℕ × ℕ :=
  let x := Nat.add z k
  let q := Nat.add (Nat.div z k) 1
  let m0 := fMin n q
  let y := Nat.sub x (Nat.mul m0 k)
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  let x4 := Nat.mul x2 x2
  let x5 := Nat.mul x4 x
  let y2 := Nat.mul y y
  let y3 := Nat.mul y2 y
  let y4 := Nat.mul y2 y2
  let y5 := Nat.mul y4 y
  let k2 := Nat.mul k k
  let k4 := Nat.mul k2 k2
  let p3pos := Nat.add (Nat.add x4 (Nat.mul k2 x2)) (Nat.mul (Nat.mul 2 k) y3)
  let p3neg := Nat.add (Nat.mul (Nat.mul 2 k) x3) (Nat.add y4 (Nat.mul k2 y2))
  let p3 := Nat.div (Nat.sub p3pos p3neg) (Nat.mul 4 k)
  let p4pos := Nat.add (Nat.add (Nat.mul 6 x5) (Nat.mul (Nat.mul 10 k2) x3))
                       (Nat.add (Nat.mul (Nat.mul 15 k) y4) (Nat.mul k4 y))
  let p4neg := Nat.add (Nat.add (Nat.mul (Nat.mul 15 k) x4) (Nat.mul k4 x))
                       (Nat.add (Nat.mul 6 y5) (Nat.mul (Nat.mul 10 k2) y3))
  let p4 := Nat.div (Nat.sub p4pos p4neg) (Nat.mul 30 k)
  (p3, p4)

private theorem power34Fast_eq {k : ℕ} (hk : 0 < k) (z n : ℕ) :
    power34Fast z k n = (powerI z k n 3, powerI z k n 4) := by
  unfold power34Fast powerI fourthPos fourthNeg thirdPos thirdNeg
  dsimp only
  rw [if_neg (by omega), if_pos ⟨rfl, hk⟩, if_pos ⟨rfl, hk⟩, fMin_eq]
  simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq]
  have hmin : n - (n - (z / k + 1)) = min n (z / k + 1) := by generalize z / k + 1 = q; omega
  rw [hmin]
  ext
  · congr 1; congr 1 <;> ring
  · congr 1; congr 1 <;> ring

private def tierFeeFast (u : ℕ) : ℕ :=
  if Nat.ble 15 u && Nat.ble u 98 then
    if Nat.ble 85 u then 6102549800
    else if Nat.ble 51 u then 6189170162
    else if Nat.ble 30 u then 6468083253
    else 7041099633
  else 7702000000

private theorem tierFeeFast_eq (u : ℕ) : tierFeeFast u = tierFee u := by
  unfold tierFeeFast tierFee Trace.price Trace.buffer Trace.pulse vRate
  by_cases h1 : 15 ≤ u ∧ u ≤ 98
  · have hb : (Nat.ble 15 u && Nat.ble u 98) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h1
    rw [if_pos hb, if_pos h1]
    split_ifs <;> simp only [Nat.ble_eq] at * <;> omega
  · have hb : ¬((Nat.ble 15 u && Nat.ble u 98) = true) := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h1
    rw [if_neg hb, if_neg h1]

private structure RowCoverCtx where
  Wr : ℕ
  Wt : ℕ
  Wz : ℕ
  u : ℕ
  vU : ℕ
  v2 : ℕ
  v33 : ℕ
  v20 : ℕ
  v120 : ℕ
  u6 : ℕ
  u12 : ℕ
  u18 : ℕ
  u220v : ℕ
  p2890v : ℕ
  d720 : ℕ
  fTier : ℕ
  zuLong : Bool
  zuShort : Bool
  foreign : Bool
  vMax : ℕ

private def mkRowCoverCtx (W : Trial) (foreign : Bool) (u vMax : ℕ) : RowCoverCtx :=
  let vU := Nat.sub (Nat.mul 2 u) 5
  let n := Nat.mul (Nat.mul W.c (if foreign then Nat.mul 2 u else u)) 1000000000000
  ⟨W.r, W.t, W.z, u, vU, Nat.mul vU vU, Nat.mul 33 vU, Nat.mul 20 vU, Nat.mul 120 vU,
   Nat.mul 6 u, Nat.mul 12 u, Nat.mul 18 u, Nat.mul (Nat.mul 220 u) vU,
   Nat.mul 2890060 vU, Nat.mul 720 n, tierFeeFast u,
   Nat.ble (Nat.mul W.z u) 63000, Nat.ble (Nat.mul W.z u) 3284, foreign, vMax⟩

private def hvFast (c : RowCoverCtx) (b s : ℕ) : ℕ :=
  Nat.mul (Nat.sub (Nat.add (Nat.mul c.v120 b) (Nat.mul c.u18 s)) c.u220v) c.v2

private theorem hvFast_eq (W : Trial) (foreign : Bool) (u vMax b s : ℕ) :
    hvFast (mkRowCoverCtx W foreign u vMax) b s = hv b u s := by
  unfold hvFast mkRowCoverCtx hv vRate
  dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, sq, mul_assoc, mul_left_comm, mul_comm]

private def mvFast (c : RowCoverCtx) (b s a w : ℕ) : ℕ :=
  Nat.mul c.vU
    (Nat.sub
      (Nat.add
        (Nat.mul c.v20 (Nat.add (Nat.mul c.u6 a) (Nat.mul (Nat.mul 6 w) b)))
        (Nat.mul (Nat.mul c.u12 w) s))
      (Nat.mul c.u220v w))

private theorem mvFast_eq (W : Trial) (foreign : Bool) (u vMax b s a w : ℕ) :
    mvFast (mkRowCoverCtx W foreign u vMax) b s a w = mv b u s a w := by
  unfold mvFast mkRowCoverCtx mv vRate
  dsimp only
  simp only [fAdd_eq, fSub_eq, fMul_eq, mul_assoc, mul_left_comm, mul_comm]

private def belowFast (c : RowCoverCtx) (b : ℕ) : Bool :=
  let s := fMax c.v33 (Nat.mul 40 (Nat.sub b 1))
  let m := mvFast c b s b c.u
  Nat.ble (Nat.add (Nat.mul 13824115776 m) 1) c.d720

private theorem belowFast_sound {W : Trial} {foreign : Bool} {u vMax b : ℕ}
    (h : belowFast (mkRowCoverCtx W foreign u vMax) b = true) :
    Below b u b u (prize W foreign u) := by
  unfold belowFast at h
  dsimp only at h
  simp only [Nat.ble_eq, fAdd_eq, fMul_eq, fMax_eq, fSub_eq] at h
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hs : max (mkRowCoverCtx W foreign u vMax).v33 (40 * (b - 1)) = originRate b u := by
    unfold mkRowCoverCtx originRate vRate; rfl
  rw [hu_c, hs, mvFast_eq] at h
  unfold Below fee prize Trial.price
  have hd : (mkRowCoverCtx W foreign u vMax).d720 = 720 * (W.c * (if foreign then 2 * u else u) * 1000000000000) := rfl
  rw [hd] at h
  have hsq : (117576 : ℕ) ^ 2 = 13824115776 := by decide
  rw [hsq]
  omega

private def lightFast (c : RowCoverCtx) (l : ℕ) : Bool :=
  Nat.ble 1 l && Nat.ble 1 c.u &&
  let occ :=
    if c.zuShort && Nat.ble (Nat.mul c.Wz l) 7619 then
      occFast 7619 3284 l c.u c.Wr c.Wt c.Wz
    else
      occFast 7619 3284 l c.u 0 0 0
  Nat.ble (Nat.add (Nat.mul occ 46237) 1) 14850110451521139454

private theorem lightFast_sound {W : Trial} {foreign : Bool} {u vMax l : ℕ}
    (h : lightFast (mkRowCoverCtx W foreign u vMax) l = true) :
    light l u W.r W.t W.z := by
  unfold lightFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq] at h
  obtain ⟨⟨hl, hu⟩, hocc⟩ := h
  change 1 ≤ u at hu
  unfold light
  refine ⟨hl, hu, ?_⟩
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWt : (mkRowCoverCtx W foreign u vMax).Wt = W.t := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hzu : (mkRowCoverCtx W foreign u vMax).zuShort = true ↔ W.z * u ≤ 3284 := by
    simp only [mkRowCoverCtx, Nat.ble_eq, fMul_eq]
  rw [hWr, hWt, hWz, hu_c] at hocc
  split at hocc
  · rename_i hc
    have hc1 : W.z * l ≤ 7619 := hc.2
    have hc2 : W.z * u ≤ 3284 := hzu.mp hc.1
    rw [if_pos ⟨hc1, hc2⟩]
    rw [occFast_eq hl hu hc1 hc2 W.r W.t] at hocc
    omega
  · rename_i hc
    have hnc : ¬(W.z * l ≤ 7619 ∧ W.z * u ≤ 3284) := fun ⟨a1, a2⟩ => hc ⟨hzu.mpr a2, a1⟩
    rw [if_neg hnc]
    rw [occFast_eq hl hu (show 0 * l ≤ 7619 by simp) (show 0 * u ≤ 3284 by simp) 0 0] at hocc
    omega

private def centeredFast (A h2 nh k c z d f κ n : ℕ) : Bool :=
  let g := Nat.add k c
  let q := Nat.add (Nat.mul c f) d
  let f2 := Nat.mul 2 f
  let f2sq := Nat.mul f2 f2
  let f24 := Nat.mul f2sq f2sq
  let b := Nat.div (Nat.mul (power4Fast (Nat.sub (Nat.mul z f2) q) (Nat.mul g f2) n) f)
                   (Nat.mul (Nat.mul nh f24) q)
  if Nat.ble (Nat.add (Nat.add A b) 2) 850167744569484395674 then
    let t := Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 850167744569484395674 A) b) 2) d) (Nat.mul κ f)
    let p34 := power34Fast z g n
    let p := Nat.add (Nat.div (Nat.sub (Nat.mul z p34.1) p34.2) (Nat.mul (Nat.mul 4320 g) h2)) 1
    Nat.ble p t || Nat.ble (Nat.mul (Nat.mul p p) q) (Nat.mul (Nat.mul (Nat.mul 4 b) t) d)
  else false

private theorem centeredFast_sound {A h h2 nh k c z d f κ n : ℕ}
    (hk : 0 < k) (hf : 0 < f) (hh2 : h2 = h * h) (hnh : nh = normI h)
    (hres : centeredFast A h2 nh k c z d f κ n = true) :
    centeredI A h k c z d f κ n := by
  subst hh2 hnh
  unfold centeredFast at hres
  dsimp only at hres
  split at hres
  · rename_i hbud
    rw [Nat.ble_eq, fAdd_eq, fAdd_eq] at hbud
    simp only [Bool.or_eq_true, Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres hbud
    have hgf : 0 < (k + c) * (2 * f) := by positivity
    have hg : 0 < k + c := by omega
    rw [power4Fast_eq hgf] at hbud hres
    rw [power34Fast_eq hg] at hres
    dsimp only at hres
    have hf24 : 2 * f * (2 * f) * (2 * f * (2 * f)) = (2 * f) ^ 4 := by ring
    have hprem_den : 4320 * (k + c) * (h * h) = 6 * 720 * (k + c) * h ^ 2 := by ring
    rw [hf24] at hbud hres
    rw [hprem_den] at hres
    unfold centeredI centerI premI pay budget premiumOK
    dsimp only
    refine ⟨hbud, ?_⟩
    rcases hres with h1 | h2'
    · exact Or.inl h1
    · right; simpa only [sq] using h2'
  · cases hres

private def insideLoop (lhs z n nh f d c tcf : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, e, kec, cfed =>
    let rv := Nat.div (Nat.mul (power4Fast z kec n) f) (Nat.mul nh cfed)
    if Nat.ble lhs (Nat.add (Nat.mul d (Nat.mul e rv)) (Nat.mul (Nat.mul tcf e) (Nat.sub e 1))) then
      insideLoop lhs z n nh f d c tcf rem (Nat.add e 1) (Nat.add kec c) (Nat.add cfed d)
    else false

private theorem insideLoop_sound {b h k c z d f n t : ℕ}
    (hk : 0 < k) :
    ∀ rem e,
      insideLoop (d * (b + 1)) z n (normI h) f d c (t * c * f) rem e (k + e * c) (c * f + e * d) = true →
      ∀ j, j < rem → insideI b h k c z d f n t (e + j) := by
  intro rem
  induction rem with
  | zero => intro e _ j hj; omega
  | succ rem ih =>
    intro e h j hj
    unfold insideLoop at h
    dsimp only at h
    split at h
    · rename_i hcur
      rw [Nat.ble_eq] at hcur
      simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hcur h
      cases j with
      | zero =>
        rw [Nat.add_zero]
        unfold insideI rawI
        have hkc : 0 < k + e * c := by omega
        rw [power4Fast_eq hkc] at hcur
        have hR : t * c * f * e * (e - 1) = t * c * e * (e - 1) * f := by ring
        rw [hR] at hcur
        exact hcur
      | succ j' =>
        have hk1 : k + e * c + c = k + (e + 1) * c := by ring
        have hd1 : c * f + e * d + d = c * f + (e + 1) * d := by ring
        rw [hk1, hd1] at h
        have := ih (e + 1) h j' (by omega)
        rwa [show e + 1 + j' = e + (j' + 1) by omega] at this
    · cases h

private def splitFast (A nh k c z d f κ n m l : ℕ) : Bool :=
  if Nat.ble 1 c && Nat.ble 2 m then
    let kc := Nat.add k c
    let cf := Nat.mul c f
    let cfd := Nat.add cf d
    let p4kc := power4Fast z kc n
    let b := Nat.div (Nat.mul p4kc f) (Nat.mul nh cfd)
    if Nat.ble (Nat.add (Nat.add A b) 2) 850167744569484395674 then
      let t := Nat.div (Nat.mul (Nat.sub (Nat.sub (Nat.sub 850167744569484395674 A) b) 2) d) (Nat.mul κ f)
      let lhs := Nat.mul d (Nat.add b 1)
      let tc := Nat.mul t c
      if insideLoop lhs z n nh f d c (Nat.mul tc f) (Nat.sub m 2) 2 (Nat.add k (Nat.mul 2 c)) (Nat.add cf (Nat.mul 2 d)) then
        if Nat.ble m l then
          let gkc := Nat.div p4kc nh
          let gkm := Nat.div (power4Fast z (Nat.add k (Nat.mul m c)) n) nh
          Nat.ble (Nat.mul d (Nat.add gkc 1))
                  (Nat.add (Nat.mul d gkm) (Nat.mul (Nat.mul (Nat.mul tc cfd) m) (Nat.sub m 1)))
        else true
      else false
    else false
  else false

private theorem check_of_forall {p : ℕ → Bool} :
    ∀ n, (∀ i, i < n → p i = true) → check p n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [check, Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

private theorem splitFast_sound {A h nh k c z d f κ n m l : ℕ}
    (hk : 0 < k) (hnh : nh = normI h)
    (hres : splitFast A nh k c z d f κ n m l = true) :
    splitI A h k c z d f κ n m l := by
  subst hnh
  unfold splitFast at hres
  dsimp only at hres
  split at hres
  · rename_i hcm
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcm
    split at hres
    · rename_i hbud
      simp only [Nat.ble_eq, fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hbud
      have hkc : 0 < k + c := by omega
      rw [power4Fast_eq hkc] at hbud
      split at hres
      · rename_i hin
        simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hin
        rw [power4Fast_eq hkc] at hin
        have hinAll := insideLoop_sound hk (m - 2) 2 hin
        unfold splitI rawI pay budget
        dsimp only
        refine ⟨hcm.1, hcm.2, hbud, ?_, ?_⟩
        · apply check_of_forall
          intro i hi
          rw [decide_eq_true_eq]
          have := hinAll i hi
          rwa [Nat.add_comm 2 i] at this
        · intro hml
          have hmlb : Nat.ble m l = true := Nat.ble_eq.mpr hml
          rw [if_pos hmlb, Nat.ble_eq] at hres
          simp only [fAdd_eq, fSub_eq, fMul_eq, fDiv_eq] at hres
          have hkm : 0 < k + m * c := by omega
          rw [power4Fast_eq hkc, power4Fast_eq hkm] at hres
          unfold outsideI grossI
          exact hres
      · cases hres
    · cases hres
  · cases hres

private def gateFast (c : RowCoverCtx) (b s k κ eps p q f m L₀ depth j mFactor mRhs : ℕ) : Bool :=
  if Nat.ble 1 b && Nat.ble 1 c.u && Nat.ble (Nat.mul c.Wz b) 144500 && c.zuLong &&
     Nat.ble c.v33 s && Nat.ble (Nat.mul 40 b) (Nat.add s 40) && Nat.ble k κ &&
     Nat.ble (Nat.mul 2890060 q) (Nat.mul p s) then
    let y := mvFast c b s 144503 63003
    if Nat.ble (Nat.mul y mFactor) mRhs then
      let h := hvFast c b s
      if Nat.ble 1 h && Nat.ble 1 k && Nat.ble 1 c.d720 && Nat.ble 1 f then
        let cmv := mvFast c b s c.Wr c.Wt
        let A := occFast 144500 63000 b c.u c.Wr c.Wt c.Wz
        let zArg := Nat.add (Nat.add y eps) (Nat.mul c.Wz cmv)
        let h2 := Nat.mul h h
        let nh := Nat.mul 17280 h2
        if Nat.ble j 2 then
          centeredFast A h2 nh k cmv zArg c.d720 f κ depth
        else
          splitFast A nh k cmv zArg c.d720 f κ depth (Nat.sub j 2) m
      else false
    else false
  else false

private theorem gateFast_sound {W : Trial} {foreign : Bool} {u vMax b s κ eps p q f m L₀ j : ℕ}
    (hq : 0 < q) (hvert : 63003 * q ≤ p * vRate u)
    (hres : gateFast (mkRowCoverCtx W foreign u vMax) b s
              (mvFast (mkRowCoverCtx W foreign u vMax) b s b u) κ eps p q f m L₀
              (Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1) j
              (Nat.mul 117576 (Nat.mul p (Nat.add (Nat.mul 2 (mkRowCoverCtx W foreign u vMax).d720) (Nat.mul κ f))))
              (Nat.mul (Nat.mul (Nat.mul eps eps) f) (Nat.mul (Nat.mul q 2) f)) = true) :
    gateI b u W.r W.t W.z (prize W foreign u) m L₀ s f κ eps p q j := by
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWt : (mkRowCoverCtx W foreign u vMax).Wt = W.t := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  have hd720 : (mkRowCoverCtx W foreign u vMax).d720 = 720 * prize W foreign u := rfl
  unfold gateFast at hres
  dsimp only at hres
  split at hres
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq, fAdd_eq, fMul_eq, mvFast_eq, hu_c, hWz] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hb, hu⟩, hzb⟩, hzu⟩, hs⟩, h40⟩, hkκ⟩, hhoriz⟩ := h1
    have hzu' : W.z * u ≤ 63000 := by
      simpa only [mkRowCoverCtx, Nat.ble_eq, fMul_eq] using hzu
    have hs' : 33 * vRate u ≤ s := by
      simpa only [mkRowCoverCtx, vRate, fMul_eq, fSub_eq] using hs
    have hhoriz' : 144503 * 20 * q ≤ p * s := by omega
    split at hres
    · rename_i hmarg
      rw [Nat.ble_eq] at hmarg
      simp only [fAdd_eq, fMul_eq, mvFast_eq, hd720] at hmarg
      have hmarg' : 117576 * mv b u s 144503 63003 * p * (2 * (720 * prize W foreign u) + κ * f) ≤
          eps ^ 2 * f * (q * 2 * f) := by
        have hL : 117576 * mv b u s 144503 63003 * p * (2 * (720 * prize W foreign u) + κ * f) =
            mv b u s 144503 63003 * (117576 * (p * (2 * (720 * prize W foreign u) + κ * f))) := by ring
        have hR : eps ^ 2 * f * (q * 2 * f) = eps * eps * f * (q * 2 * f) := by ring
        rw [hL, hR]; exact hmarg
      split at hres
      · rename_i hpos
        simp only [Bool.and_eq_true, Nat.ble_eq, hvFast_eq, mvFast_eq, hd720] at hpos
        obtain ⟨⟨⟨hhp, hkp⟩, hdp⟩, hfp⟩ := hpos
        have hocc : occFast 144500 63000 b u W.r W.t W.z = occI 144500 63000 b u W.r W.t W.z :=
          occFast_eq hb hu hzb hzu' W.r W.t
        have hdep : Nat.add (Nat.div (Nat.add 144500 (Nat.mul W.z W.r)) (Nat.add L₀ W.r)) 1 =
            depthBound 144500 W.r W.z L₀ := rfl
        have hh2 : Nat.mul (hv b u s) (hv b u s) = hv b u s * hv b u s := rfl
        have hnh : Nat.mul 17280 (Nat.mul (hv b u s) (hv b u s)) = normI (hv b u s) := by
          unfold normI; simp only [fMul_eq]; ring
        unfold gateI
        dsimp only
        refine ⟨hb, hu, hzb, hzu', hs', h40, hkκ, hq, hhoriz', hvert, hmarg', ?_⟩
        unfold validI
        refine ⟨hhp, hkp, hdp, hfp, ?_⟩
        rw [hWr, hWt, hWz, hu_c, hd720, hvFast_eq, mvFast_eq, mvFast_eq, mvFast_eq, hdep, hocc] at hres
        by_cases hj : j ≤ 2
        · rw [if_pos hj]
          rw [if_pos (Nat.ble_eq.mpr hj)] at hres
          exact centeredFast_sound hkp hfp hh2 hnh hres
        · rw [if_neg hj]
          have hjb : ¬(Nat.ble j 2 = true) := by rw [Nat.ble_eq]; exact hj
          rw [if_neg hjb] at hres
          exact splitFast_sound hkp hnh hres
      · cases hres
    · cases hres
  · cases hres

private def windowFast (c : RowCoverCtx) (D : Window) (f : ℕ) : Bool :=
  if Nat.ble D.hi 251 && Nat.ble 1 D.eps then
    let kLo := mvFast c D.lo D.left D.lo c.u
    let kHi := mvFast c D.hi D.right D.hi c.u
    let κ := fMax kLo kHi
    let s := fMin D.left D.right
    let p := fMax c.p2890v (Nat.mul 63003 s)
    let q := Nat.mul s c.vU
    if Nat.ble 1 q && Nat.ble (Nat.mul 63003 q) (Nat.mul p c.vU) then
      let depth := Nat.add (Nat.div (Nat.add 144500 (Nat.mul c.Wz c.Wr)) (Nat.add D.lo c.Wr)) 1
      let mFactor := Nat.mul 117576 (Nat.mul p (Nat.add (Nat.mul 2 c.d720) (Nat.mul κ f)))
      let mRhs := Nat.mul (Nat.mul (Nat.mul D.eps D.eps) f) (Nat.mul (Nat.mul q 2) f)
      gateFast c D.lo D.left kLo κ D.eps p q f D.hi D.lo depth D.first mFactor mRhs &&
      gateFast c D.hi D.right kHi κ D.eps p q f D.hi D.lo depth D.last mFactor mRhs
    else false
  else false

private theorem windowFast_sound {W : Trial} {foreign : Bool} {u vMax f : ℕ} {D : Window}
    (hres : windowFast (mkRowCoverCtx W foreign u vMax) D f = true) :
    windowI D u W.r W.t W.z (prize W foreign u) f := by
  have hWr : (mkRowCoverCtx W foreign u vMax).Wr = W.r := rfl
  have hWz : (mkRowCoverCtx W foreign u vMax).Wz = W.z := rfl
  have hu_c : (mkRowCoverCtx W foreign u vMax).u = u := rfl
  unfold windowFast at hres
  dsimp only at hres
  rw [hu_c, hWr, hWz] at hres
  split at hres
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    split at hres
    · rename_i h2
      simp only [Bool.and_eq_true, Nat.ble_eq, fMul_eq] at h2
      rw [Bool.and_eq_true] at hres
      have hκ : fMax (mvFast (mkRowCoverCtx W foreign u vMax) D.lo D.left D.lo u)
                     (mvFast (mkRowCoverCtx W foreign u vMax) D.hi D.right D.hi u) =
                max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u) := by
        rw [fMax_eq, mvFast_eq, mvFast_eq]
      have hs : fMin D.left D.right = min D.left D.right := fMin_eq _ _
      have hp : fMax (mkRowCoverCtx W foreign u vMax).p2890v (63003 * min D.left D.right) =
                max (144503 * 20 * vRate u) (63003 * min D.left D.right) := by
        rw [fMax_eq]; rfl
      have hq : min D.left D.right * (mkRowCoverCtx W foreign u vMax).vU = min D.left D.right * vRate u := rfl
      unfold windowI
      dsimp only
      refine ⟨h1.1, h1.2, ?_, ?_⟩
      · have g1 := gateFast_sound h2.1 h2.2 hres.1
        simpa only [hκ, hs, hp, hq] using g1
      · have g2 := gateFast_sound h2.1 h2.2 hres.2
        simpa only [hκ, hs, hp, hq] using g2
    · cases hres
  · cases hres

private def lightFee115 (c : RowCoverCtx) (hi : ℕ) :=
  if Nat.ble hi 229 then c.fTier else 7702000000

private def coverLoop (c : RowCoverCtx) : ℕ → ℕ → List Window → Bool
  | l, _, [] => Nat.ble (Nat.add c.vMax 1) l
  | l, lightAt, D :: L =>
    if Nat.ble D.lo l then
      if c.foreign then
        let ok := if Nat.beq D.first 0 then belowFast c D.hi else windowFast c D 13824115776
        if ok then coverLoop c (Nat.add D.hi 1) 0 L else false
      else
        let hasLight :=
          (Nat.ble D.hi 229 || Nat.ble 230 D.lo) &&
            (if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true else lightFast c D.lo)
        if hasLight then
          if windowFast c D (lightFee115 c D.hi) then
            let nextLight := if Nat.ble 1 lightAt then lightAt else D.lo
            coverLoop c (Nat.add D.hi 1) nextLight L
          else false
        else
          if windowFast c D 13824115776 then
            coverLoop c (Nat.add D.hi 1) lightAt L
          else false
    else false

private theorem coverLoop_sound {W : Trial} {foreign : Bool} {u vMax b : ℕ}
    (hu : 3 ≤ u) :
    ∀ (L : List Window) (l lightAt : ℕ),
      (0 < lightAt → (occupancy 7619 3284 lightAt u W.r W.t W.z 7619 : ℚ) < shortSum) →
      coverLoop (mkRowCoverCtx W foreign u vMax) l lightAt L = true →
      l ≤ b → b ≤ vMax → allowed W foreign u b := by
  intro L
  induction L with
  | nil =>
    intro l lightAt _ h hl hv
    unfold coverLoop at h
    rw [Nat.ble_eq, fAdd_eq] at h
    change vMax + 1 ≤ l at h
    omega
  | cons D L ih =>
    intro l lightAt hLA h hl hv
    unfold coverLoop at h
    dsimp only at h
    split at h
    · rename_i hlo
      rw [Nat.ble_eq] at hlo
      cases foreign with
      | true =>
        have hft : (mkRowCoverCtx W true u vMax).foreign = true := rfl
        rw [hft, if_pos rfl] at h
        split at h
        · split at h
          · rename_i hB
            rcases le_or_gt b D.hi with hle | hgt
            · rw [allowed, if_pos rfl]
              exact Or.inl (Below.sound (lt_of_le_of_lt (fee_mono hle u) (belowFast_sound hB)))
            · exact ih (D.hi + 1) 0 (by intro h0; omega) h hgt hv
          · cases h
        · split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hWs := (windowFast_sound hW).sound hu (hlo.trans hl) hle
              have hsq : ((117576 : ℚ) ^ 2) = ((13824115776 : ℕ) : ℚ) := by norm_num
              rw [allowed, if_pos rfl]
              exact Or.inr (by unfold Plain; rwa [hsq])
            · exact ih (D.hi + 1) 0 (by intro h0; omega) h hgt hv
          · cases h
      | false =>
        have hff : (mkRowCoverCtx W false u vMax).foreign = false := rfl
        rw [hff, if_neg (by decide)] at h
        cases hL : ((Nat.ble D.hi 229 || Nat.ble 230 D.lo) &&
          (if Nat.ble 1 lightAt && Nat.ble lightAt D.lo then true else lightFast (mkRowCoverCtx W false u vMax) D.lo))
        · rw [hL, if_neg (by decide)] at h
          split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hWs := (windowFast_sound hW).sound hu (hlo.trans hl) hle
              have hsq : ((117576 : ℚ) ^ 2) = ((13824115776 : ℕ) : ℚ) := by norm_num
              exact Or.inl (by unfold Plain; rwa [hsq])
            · exact ih (D.hi + 1) lightAt hLA h hgt hv
          · cases h
        · rw [hL, if_pos rfl] at h
          obtain ⟨hrange, hL⟩ := Bool.and_eq_true_iff.mp hL
          split at h
          · rename_i hW
            rcases le_or_gt b D.hi with hle | hgt
            · have hDb : D.lo ≤ b := hlo.trans hl
              have hWs := (windowFast_sound hW).sound hu hDb hle
              unfold lightFee115 at hWs
              rw [show (mkRowCoverCtx W false u vMax).fTier = tierFee u from tierFeeFast_eq u] at hWs
              have hShort : (occupancy 7619 3284 b u W.r W.t W.z 7619 : ℚ) < shortSum := by
                split at hL
                · rename_i hreuse
                  simp only [Bool.and_eq_true, Nat.ble_eq] at hreuse
                  exact lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width (hreuse.2.trans hDb) ..)) (hLA hreuse.1)
                · exact (lightFast_sound hL).sound hDb
              refine Or.inr ⟨hShort, ?_⟩
              simp only [Bool.or_eq_true, Nat.ble_eq] at hrange
              rcases hrange with top | bot
              · rw [if_pos (hle.trans top)]
                rwa [if_pos (Nat.ble_eq.mpr top)] at hWs
              · rw [if_neg (show ¬ b ≤ 229 by omega)]
                have ht : ¬ Nat.ble D.hi 229 = true := by rw [Nat.ble_eq]; omega
                simpa only [if_neg ht, Nat.cast_ofNat] using hWs
            · have hNext : 0 < (if Nat.ble 1 lightAt then lightAt else D.lo) →
                  (occupancy 7619 3284 (if Nat.ble 1 lightAt then lightAt else D.lo) u W.r W.t W.z 7619 : ℚ) < shortSum := by
                by_cases h1 : 1 ≤ lightAt
                · rw [if_pos (Nat.ble_eq.mpr h1)]; exact hLA
                · have h1b : ¬(Nat.ble 1 lightAt = true) := by rw [Nat.ble_eq]; exact h1
                  rw [if_neg h1b]
                  intro _
                  have hreuse : ¬((Nat.ble 1 lightAt && Nat.ble lightAt D.lo) = true) := by
                    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
                  rw [if_neg hreuse] at hL
                  exact (lightFast_sound hL).sound le_rfl
              exact ih (D.hi + 1) _ hNext h hgt hv
          · cases h
    · cases h

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) (l : ℕ) (L : List Window) : Bool :=
  coverLoop (mkRowCoverCtx W foreign u v) l 0 L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b :=
  coverLoop_sound hu L l 0 (by intro h0; omega) h hl hv

end Aster71.Tests
end
end

/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (251-W.r)/2 else 251-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (109 < weightI foreign i+W.t)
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
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 109)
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

end Aster71.Tests
end
end

end
end

section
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
namespace Aster71.Biv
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
theorem sources : Contact.TwoSurpluses :=
  ⟨@Aster71.Bevel.Tilt.Mix.towerSmall,@Aster71.Bevel.Tilt.Stair.towerLarge⟩

end Aster71.Biv
end
end
end Arc033

section Arc034
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨2000,0,0,0,List.replicate 107 251⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home : List (List Window) := List.replicate 107 []
def far : List (List Window) := [
  [⟨1,125,0,0,0,0,0⟩],
  [⟨2,125,0,0,0,0,0⟩],
  [⟨2,125,0,0,0,0,0⟩],
  [⟨2,125,0,0,0,0,0⟩],
  [⟨3,125,0,0,0,0,0⟩],
  [⟨3,125,0,0,0,0,0⟩],
  [⟨3,125,0,0,0,0,0⟩],
  [⟨4,125,0,0,0,0,0⟩],
  [⟨4,125,0,0,0,0,0⟩],
  [⟨4,125,0,0,0,0,0⟩],
  [⟨5,125,0,0,0,0,0⟩],
  [⟨5,125,0,0,0,0,0⟩],
  [⟨5,125,0,0,0,0,0⟩],
  [⟨6,125,0,0,0,0,0⟩],
  [⟨6,125,0,0,0,0,0⟩],
  [⟨6,125,0,0,0,0,0⟩],
  [⟨7,125,0,0,0,0,0⟩],
  [⟨7,125,0,0,0,0,0⟩],
  [⟨7,125,0,0,0,0,0⟩],
  [⟨8,125,0,0,0,0,0⟩],
  [⟨8,125,0,0,0,0,0⟩],
  [⟨8,125,0,0,0,0,0⟩],
  [⟨9,125,0,0,0,0,0⟩],
  [⟨9,125,0,0,0,0,0⟩],
  [⟨9,125,0,0,0,0,0⟩],
  [⟨10,125,0,0,0,0,0⟩],
  [⟨10,125,0,0,0,0,0⟩],
  [⟨10,67,4960,4960,25264483367,1,1⟩,⟨68,125,4960,4960,28306743425,1,1⟩],
  [⟨11,125,4960,4960,41595709188,1,1⟩],
  [⟨11,125,4960,4960,42729598715,1,1⟩],
  [⟨11,125,4960,4960,43865786359,1,1⟩],
  [⟨12,125,4960,4960,45004386283,1,1⟩],
  [⟨12,125,4960,4960,46145501011,1,1⟩],
  [⟨12,125,4960,4960,47289222785,1,1⟩],
  [⟨13,125,4960,4960,48435634719,1,1⟩],
  [⟨13,125,4960,4960,49584811815,1,1⟩],
  [⟨13,125,4960,4960,50736821835,1,1⟩],
  [⟨14,125,4960,4960,51891726066,1,1⟩],
  [⟨14,125,4960,4960,53049579991,1,1⟩],
  [⟨14,125,4960,4960,54210733879,1,1⟩],
  [⟨15,125,4960,4960,55374333300,1,1⟩],
  [⟨15,125,4960,4960,56541319585,1,1⟩],
  [⟨15,125,4960,4960,57711430231,1,1⟩],
  [⟨16,125,4960,4960,58884699261,1,1⟩],
  [⟨16,125,4960,4960,60061157545,1,1⟩],
  [⟨16,125,4960,4960,61240833086,1,1⟩],
  [⟨17,125,4960,4960,62423751275,1,1⟩],
  [⟨17,125,4960,4960,63609935123,1,1⟩],
  [⟨17,125,4960,4960,64799405461,1,1⟩],
  [⟨18,125,4960,4960,65992181132,1,1⟩],
  [⟨18,125,4960,4960,67188279155,1,1⟩],
  [⟨18,125,4960,4960,68387714874,1,1⟩]]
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

def broad : Trial := ⟨2360,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩

end Aster71.Tests
end
end Arc034

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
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
namespace Trial
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

structure Scoped (W : Trial) (v : ℕ) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 109 → u≤v →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 251 → 2*u+W.t ≤ 109 → 2*u≤v →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

namespace Scoped
variable {V : ℕ}
theorem positive (h : Scoped W V) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem full (h : Scoped W V) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109) (hx : W.price u ≤ T.card) (hv : u≤V) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw hv
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

theorem descent (h : W.Scoped V) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109) (hx : W.price u ≤ T.card) (hv : u≤V) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Scoped V) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) (hv : u≤V) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx hv
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx hv
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Scoped
end Trial
end Aster71.Layers
end
end

section TrimTrial
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def limitA (W : Trial) (a : ℕ) := if a=0 then 251-W.r else a
def limitU (W : Trial) (v : ℕ) := if v=0 then 109-W.t else v
def flood (W : Trial) : Trial := ⟨W.c,W.r,W.t,W.z,List.replicate 107 251⟩

def smallProjection (W : Trial) (v : ℕ) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (limitU W v)

theorem small_sound (h : smallProjection W v = true)
    (hu : 0 < u) (hv : u≤limitU W v) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < limitU W v by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

structure Trimmed (W : Trial) (a v : ℕ) : Prop where
  globalCheck : (flood W).Scoped (limitU W v)
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

theorem Trimmed.checked (h : Trimmed W 0 0) : W.Checked := by
  refine ⟨h.globalCheck.rate,fun u hu hv => h.globalCheck.project u hu hv (by simp [limitU];omega),?_,fun b u hu he hb ht => h.globalCheck.foreign b u hu he hb ht (by simp [limitU];omega)⟩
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

def scanCap (v : ℕ) (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < weightI foreign i)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanCap v W foreign (i+1) M

theorem scanCap_ok {foreign : Bool} {L : List (List Window)} (h : scanCap v W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u ≤ limitU W v)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanCap,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanCap,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def trimTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && smallProjection W v && scanHere W a v 3 M && scanCap v W true 3 N

theorem trimTest.sound {M N : List (List Window)} (h : trimTest W a v M N = true) :
    Trimmed W a v := by
  simp only [trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu _ hv => small_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤251 at hb
    change u+W.t≤109 at ht
    have hh : u-3 < 107 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤251 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

end Aster71.Tests
end
end TrimTrial
end

section
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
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
structure First (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible broad H.totalDegree (index H)
  choice : Favored f y R H

end Aster71.Raw
end
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

structure Source (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  fits : accepts (grid ρ) (word ρ fam) 186 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end Aster71.Contact
end
end

/- AsterSectionCharge71 -/
section
/-! Combining the regular and exceptional points in a single proper section. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

theorem regular_section (h : Rich fam jets R H n) (g : Setup fam jets)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hH
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.frame_mul hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩ := mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end Aster71.Contact
end
end

/- AsterTallStrip71 -/
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433]

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178315) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178315 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩ := precision_exists hH (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩

end Aster71.Contact
end
end

/- AsterQuotientObstruction71 -/
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178315 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hd : d ≤ 132078) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (251+H.totalDegree) (109+Raw.index H) := by
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

end Aster71.Contact
end
end

/- AsterGridRoute71 -/
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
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

open Aster71.Bevel Aster71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

def Tight (d b u n a w m : ℕ) :=
  d ≤ 132080 ∧ a+b ≤ 7652 ∧
  m*178315+(132080-d)*a+33171000+(a+b+(w+u))*102332 < 2130706433 ∧
  7702000000*mv b u (originRate b u) (a+b) (w+u) < 720*n
instance : Decidable (Tight d b u n a w m) := by unfold Tight;infer_instance

theorem tight_section (h : Rich fam jets R H n)
    (g : Concrete k fam jets) (hr : Seed fam jets R)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0)
    (hh : altitude d F < m*178315)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  obtain ⟨hd,hdeg,hg,hnn⟩ := hc
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨((flat.mem_frame.mp hH).1.pd 3).mono (Nat.sub_le ..),
      ((flat.mem_frame.mp hH).2.pd 3).mono (Nat.sub_le ..)⟩
  let G := F * pderiv 3 H
  have hmap : toE G = toE F * pderiv 3 (toE H) := by rw [pderiv_map];exact map_mul _ _ _
  have hcap : toE G ∈ flat.frame E (a+H.totalDegree) (w+Raw.index H) := by
    rw [hmap];exact flat.frame_mul hf hp
  have hout : toE G ∉ Ideal.span {toE H} := by
    rw [hmap]
    intro he
    rcases h.full.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp he) with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  have heval : ∀ z ∈ hits fam jets H,eval (jets z) (toE G)=0 := by
    intro z hz'
    obtain ⟨hl,he⟩ := mem_filter.mp hz'
    rw [hmap,map_mul,mul_eq_zero,pderiv_map]
    exact or_iff_not_imp_right.mpr fun ht =>
      read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
  have hs : ShortEq k (toE G) := by
    refine ⟨G,_,_,⟨?_,?_⟩,hg,rfl⟩
    · have hG : G ≠ 0 := by
        intro he
        exact hout (by rw [he,map_zero];exact zero_mem _)
      have hh' : altitude 132080 F ≤ m*178315+(132080-d)*a := by
        apply altitude_iff.mpr
        intro i hi
        have h₀ : i.degree ≤ a := (le_totalDegree hi).trans (full_box.mp hb).1
        have h₁ := (ceiling d F i hi).trans hh.le
        have h₂ := Nat.mul_le_mul_left (132080-d) h₀
        rw [show 132080 = d + (132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
        exact Nat.add_le_add h₁ h₂
      have hh'' : Sheet Fin.val (H.totalDegree+Raw.index H) 33171000 H := by
        constructor
        · intro i hi
          have h₀ := (le_totalDegree hi).trans (h.toAtom.degree hr)
          have h₁ := (ceiling 132078 H i hi).trans (h.toAtom.short_height hr).le
          omega
        · intro i hi
          exact Nat.add_le_add (le_totalDegree hi) (le_weightedTotalDegree Fin.val hi)
      apply altitude_iff.mp
      rw [show G = F * pderiv 3 H from rfl,altitude_mul (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
      exact Nat.add_le_add hh' (altitude_iff.mpr (Layers.sheet_partial hh'').1)
    intro i hi
    have H₀ := hcap
    rw [flat_mem,base_degree,base_index] at H₀
    exact Nat.add_le_add ((le_totalDegree hi).trans H₀.1)
      ((le_weightedTotalDegree Fin.val hi).trans H₀.2)
  obtain ⟨B,l,hB⟩ := origin_gauge h.full.low h.full.small
  have hband := hB.band h.full.toTypeCap h.full.active
  have hj := g.jets_at h.full.inside
  have hrate := hband.solid g.rates g.properties hj (h.toAtom.box hr) (by decide)
    ⟨_,hout,(flat_mem.mp hcap).1.trans hdeg,hs,heval⟩
  have scene := hband.scene g.rates (by decide) hj (w₀:=fun _ => 1)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact h.full.vanishes z hz))
    (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
  rw [←cap_eq hB.toStandard] at hcap
  have hh₁ := (h.full.model hB.toRoom).portion_bound scene hout hcap
  rw [filter_true_of_mem heval] at hh₁
  have he : (7702000000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
      (a+H.totalDegree) (w+Raw.index H):ℚ) < 720*n := by exact_mod_cast hnn
  rw [mv_eq (show 33*vRate (Raw.index H) ≤ originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
  have heq := renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7702000000
  have hn₁ := Nat.cast_lt (α:=ℚ) |>.mpr h.large
  linarith only [hh₁,he,heq,hn₁]

theorem tight_cost (h : Rich fam jets R H n) (hr : Seed fam jets R)
    (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply tight_section h table hr hb hn _ (hh.trans_le (Nat.sub_le ..)) hc
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh


def SlopeSupply (d b u n r L : ℕ) :=
  ∃ a w y m e δ, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (limitAt d L m e) L δ ∧ Below b u (a+b) (w+u) n

structure GridCertificate (d b u n : ℕ) : Prop where
  tall : Below b u (251+b) (109+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178315 →
    ∀ r : ℕ,b ≤ r → r ≤ b+u →
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n) ∨
      SlopeSupply d b u n r L ∨
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Tight d b u n a w m)

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132078) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

end Aster71.Contact
end
end
end
