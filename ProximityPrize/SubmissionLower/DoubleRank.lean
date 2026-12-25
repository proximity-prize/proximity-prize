import ProximityPrize.SubmissionLower.DoubleUpper

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
abbrev PairedC (k : Type) [Field k] (a w z q₀ m : ℕ) :=
  seriesSpace k (Hinge.pool a w z q₀) ord × seriesSpace k (Hinge.pool a w z q₀) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z q₀ m : ℕ) :
    PairedC k a w z q₀ m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z q₀ m) :
    registerC α β s₀ a w z q₀ m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z q₀ m) = Hinge.space a w z q₀ 1 m := by
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) ord) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) ord)
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,Hinge.space]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := Hinge.inside.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    Hinge.space a w z q₀ 1 m ≤ finrank k (area α β a w z q₀ m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z q₀ m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z q₀ m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ area α β a w z q₀ m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z q₀ m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ hm] at h
  exact h

def BalancedC (a w z q₀ n : ℕ) :=
  a+2*w ≤ n ∧ amount a w z q₀ n ≤ Hinge.space a w z q₀ 1 n

def columnListC (α : k) (a w z q₀ m : ℕ) (j : ↥(marks a w z q₀ m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z q₀ : ℕ) (x : Shape) : Hinge.charge w z q₀ m x ≤ Hinge.charge w z q₀ n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z q₀ n) (α β : k) :
    area α β a w z q₀ n = targets α a w z q₀ n :=
  Submodule.eq_of_le_of_finrank_le (area_le ..)
    ((target_bound ..).trans (h.2.trans (high_lowerC α β z q₀ h.1)))

theorem BalancedC.free (h : BalancedC a w z q₀ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(marks a w z q₀ n) ≤ finrank k (targets α a w z q₀ n)
  rw [Fintype.card_coe,mark_count,←h.full α α]
  exact h.2.trans (high_lowerC α α z q₀ h.1)

theorem BalancedC.smaller (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    area α β a w z q₀ m = targets α a w z q₀ m := by
  apply le_antisymm (area_le ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := mark_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z q₀ : ℕ) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    ↥(marks a w z q₀ n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < Hinge.charge w z q₀ n j.val.1
    unfold Hinge.charge Tickets.Joint.fee at hh ⊢
    omega⟩

theorem column_injC (a w z q₀ : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z q₀ hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(marks a w z q₀ m) → k)
    (hc : ∑ j, c j • columnListC α a w z q₀ m j = 0) :
    ∑ j, c j • columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) = 0 := by
  let u (j : ↥(marks a w z q₀ m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z q₀ hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    finrank k (area α β a w z q₀ m) = amount a w z q₀ m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,mark_count] at he
  exact he


end Aster71.DoubleCut
end
end
