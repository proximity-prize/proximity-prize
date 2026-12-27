-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky096
import ProximityPrize.SubmissionLower.TwiceSky062
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSlicesCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
theorem map_sum_bound {T : Type} {f g : T → ℚ} {t : List T}
    (h : ∀ i ∈ t, f i ≤ g i) : (t.map f).sum ≤ (t.map g).sum := by
  induction t with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact add_le_add (h a (.head _)) (ih fun i hi => h i (.tail _ hi))
theorem sliced (hp : P.IsPrime) (hd : dim P = n+l₀.length) : ∃ S, Sliced P n l₀ S := by
  induction l₀ generalizing n P with
  | nil =>
    refine ⟨[P],?_,?_,?_⟩
    · intro J h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hp,le_rfl,hd,by simp⟩
    · intro x hx _
      exact .inl ⟨P,.head _,hx⟩
    · intro r _ _
      simp
  | cons f l ih =>
    have he : dim P = n+l.length+1 := by simpa [Nat.add_assoc] using hd
    by_cases hh : f ∈ P
    · obtain ⟨C,hC⟩ := ih (n:=n+1) hp (by omega)
      refine ⟨[],by simp,?_,?_⟩
      · intro x hx hz
        right
        rcases hC.covers x hx (fun g hg => hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl,hdj,hm,hxj⟩
        · obtain ⟨hj',hl,hdj,hm⟩ := hC.has J hj
          exact ⟨J,hj',hl,by omega,by simpa only [List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
        · exact ⟨J,hj,hl,by omega,by simpa only [List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
      · intro r hr h
        exact mixed_nonneg (proper_append (proper_varied _) hr) (by simp only [hd,List.length_append,List.length_map,h]; omega)
    obtain ⟨C,hC⟩ := proper_cut hp hh he
    have hex : ∀ J, ∃ S, J ∈ C → Sliced J n l S := by
      intro J
      by_cases hj : J ∈ C
      · obtain ⟨h0,_,_,h1⟩ := hC.has J hj
        obtain ⟨S,hS⟩ := ih h0 h1
        exact ⟨S,fun _ => hS⟩
      · exact ⟨[],fun h => (hj h).elim⟩
    choose F hF using hex
    refine ⟨C.flatMap F,?_,?_,?_⟩
    · intro J hJ
      obtain ⟨M,hm,h⟩ := List.mem_flatMap.mp hJ
      obtain ⟨_,hl,hf,_⟩ := hC.has M hm
      obtain ⟨hj,hl',hdj,hg⟩ := (hF M hm).has J h
      exact ⟨hj,hl.trans hl',hdj,by simpa only [List.forall_mem_cons] using And.intro (hl' hf) hg⟩
    · intro x hx hz
      obtain ⟨M,hm,hx'⟩ := through hp he hC hx (hz f (.head _))
      obtain ⟨_,hl,hf,_⟩ := hC.has M hm
      rcases (hF M hm).covers x hx' (fun g hg => hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl',hdj,hg,hxj⟩
      · exact .inl ⟨J,List.mem_flatMap.mpr ⟨M,hm,hj⟩,hxj⟩
      · exact .inr ⟨J,hj,hl.trans hl',hdj,by
          simpa only [List.forall_mem_cons] using And.intro (hl' hf) hg,hxj⟩
    · intro r hr h
      rw [flat_sum]
      refine le_trans ?_ (hC.globals (l.map (varied K) ++ r) (varied K f)
        (proper_append (proper_varied _) hr) (by simp [h,Nat.add_comm]) (varied_good _)
          (Submodule.subset_span (by simp)))
      exact map_sum_bound fun J hj => (hF J hj).bound r hr h
end Atlas71.Multi.External
end
end

/- AtlasIdentify71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
def eqn (K : Type) [Field K] (i : ι) : MvPolynomial (ι ⊕ ι) K :=
  lmap K ι ι («X» i) - rmap K ι ι («X» i)
def base (J : Ideal Z₁) := J.comap (lmap K ι ι)
def collapse (K ι : Type) [Field K] :
    MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K := rename (Sum.elim id id)
theorem values_eq (h : ∀ i, eqn K i ∈ J) (y : pts J) :
    y.val = Sum.elim (y.val ∘ Sum.inl) (y.val ∘ Sum.inl) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    have e := y.property _ (h i)
    simpa [eqn,lmap,rmap,sub_eq_zero] using (sub_eq_zero.mp
      (show y.val (Sum.inl i) - y.val (Sum.inr i) = 0 by simpa [eqn,lmap,rmap] using e)).symm
theorem base_dim (hj : J.IsPrime) (h : ∀ i, eqn K i ∈ J) : dim (base J) = dim J := by
  have he : (base J).comap (collapse K ι) = J := by
    ext f
    change lmap K ι ι (collapse K ι f) ∈ J ↔ f ∈ J
    rw [← vanish hj,← vanish hj]
    apply forall_congr'
    intro y
    rw [lmap,collapse,aeval_rename,aeval_rename]
    have hh : y.val ∘ Sum.inl ∘ (Sum.elim id id : ι ⊕ ι → ι) = y.val := by
      conv => rhs;rw [values_eq h y]
      ext i
      cases i <;> rfl
    rw [Function.comp_assoc,hh]
  exact le_antisymm (dim_pullback _ hj) (by
    conv => lhs;rw [←he]
    exact dim_pullback _ (hj.comap _))
theorem base_contains (hj : J.IsPrime) (hl : outer P Q₁ ≤ J) (h : ∀ i, eqn K i ∈ J) :
    P ≤ base J ∧ Q₁ ≤ base J := by
  constructor
  · intro f hf
    apply hl
    exact outer_mem.mpr fun x y => by rw [lmap,aeval_rename];exact x.property f hf
  intro f hf
  have hr : rmap K ι ι f ∈ J := hl (outer_mem.mpr fun x y => by
    rw [rmap,aeval_rename];exact y.property f hf)
  apply (vanish hj).mp
  intro y
  have he := y.property _ hr
  rw [lmap,aeval_rename]
  rw [values_eq h y,rmap,aeval_rename] at he
  exact he
theorem base_point (hx : Sum.elim x x ∈ zeroLocus K J) : x ∈ zeroLocus K (base J) := by
  intro f hf
  have he := hx (lmap K ι ι f) hf
  rw [lmap,aeval_rename] at he
  exact he
end Atlas71.Multi.External
end
end

/- AtlasShared71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
theorem base_price (hj : J.IsPrime) (h : ∀ i, eqn K i ∈ J)
    (ha : Good A) (hd : dim J = 1) :
    mixed (base J) [A] ≤ mixed J [west ι A] := by
  letI := Fintype.ofFinite ι
  have he := base_dim hj h
  obtain ⟨d,hd',hm⟩ := projection_degree hj (lmap K ι ι) he.symm
  have hn : ProperList [A] := by simpa [ProperList] using ha
  have hle : dim (base J) ≤ [A].length := by rw [he,hd]; exact le_rfl
  refine le_trans ?_ (hm [A] hn hle).ge
  exact le_mul_of_one_le_left (mixed_nonneg hn hle) (by exact_mod_cast hd')
theorem eliminate_dup {I : Type} {a : List I} {b : I → ℚ}
    (h : ∀ i ∈ a, 0 ≤ b i) : ∑ i ∈ a.toFinset, b i ≤ (a.map b).sum := by
  induction a with
  | nil => simp
  | cons i t ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    have ht := ih fun j hj => h j (.tail _ hj)
    by_cases e : i ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem e]
      exact ht.trans (le_add_of_nonneg_left (h i (.head _)))
    rw [Finset.sum_insert e]
    exact add_le_add le_rfl ht
structure Shared (P Q : Ideal L) (v : List ι) (S : Finset (Ideal L)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ dim J = 1
  covers : ∀ x ∈ zeroLocus K P, x ∈ zeroLocus K Q →
    (∃ J ∈ S, x ∈ zeroLocus K J) ∨
    ∃ J : Ideal L, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ 2 ≤ dim J ∧ x ∈ zeroLocus K J
  bound : ∀ A, Good A → ∑ J ∈ S, mixed J [A] ≤
    mixed (outer P Q) (((v.map (eqn K)).map (varied K)) ++ [west ι A])
theorem shared (hp : P.IsPrime) (hq : Q₁.IsPrime)
    (hv : ∀ i, i ∈ v) (hd : dim P + dim Q₁ = 1+v.length) : ∃ S, Shared P Q₁ v S := by
  obtain ⟨C,hC⟩ := sliced (n:=1) (l₀:=v.map (eqn K)) (outer_prime hp hq)
    (by rw [outer_dim hp hq,List.length_map,hd])
  have he : ∀ J ∈ C, ∀ i, eqn K i ∈ J := fun J hJ i =>
    (hC.has J hJ).2.2.2 _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
  have hs : ∀ J ∈ C.map base, J.IsPrime ∧ P ≤ J ∧ Q₁ ≤ J ∧ dim J = 1 := by
    intro J hj
    obtain ⟨M,hm,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hm',hl,h1,_⟩ := hC.has M hm
    obtain ⟨h₂,h₃⟩ := base_contains hm' hl (he M hm)
    exact ⟨hm'.comap _,h₂,h₃,(base_dim hm' (he M hm)).trans h1⟩
  refine ⟨(C.map base).toFinset,fun J hj => hs J (List.mem_toFinset.mp hj),?_,?_⟩
  · intro x hx hy
    have hx' : Sum.elim x x ∈ zeroLocus K (outer P Q₁) :=
      fun f hf => outer_mem.mp hf ⟨x,hx⟩ ⟨x,hy⟩
    have hz : ∀ f ∈ v.map (eqn K), aeval (Sum.elim x x) f = 0 := by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      simp [eqn,lmap,rmap]
    rcases hC.covers _ hx' hz with ⟨J,hj,hj'⟩|⟨J,hj,hl,hdj,hg,hxj⟩
    · exact .inl ⟨base J,List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hj,rfl⟩),base_point hj'⟩
    have he' : ∀ i, eqn K i ∈ J := fun i => hg _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
    obtain ⟨h₁,h₂⟩ := base_contains hj hl he'
    exact .inr ⟨base J,hj.comap _,h₁,h₂,(base_dim hj he').symm ▸ hdj,base_point hxj⟩
  · intro A ha
    have hn : ProperList [A] := by simpa [ProperList] using ha
    refine (eliminate_dup (fun J hj => mixed_nonneg hn (I:=J) (by
      rw [(hs _ hj).2.2.2];exact le_rfl))).trans ?_
    rw [List.map_map]
    refine le_trans (map_sum_bound (g:=fun J => mixed J [west ι A]) fun J hj =>
      base_price (hC.has J hj).1 (he J hj) ha (hC.has J hj).2.2.1) ?_
    exact hC.bound _ (by simpa [ProperList] using west_good (τ:=ι) ha) rfl
end Atlas71.Multi.External
end
end

/- AtlasStepCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
structure Price (J : Ideal L) («X» «Y» : Submodule K L) (n : ℕ) : Prop where
  first : Good «X»
  last : Good «Y»
  valid : ∀ l, ProperList l → dim J ≤ l.length+1 → n*mixed J («X»::l) ≤ mixed J («Y»::l)
theorem Price.next (h : Price P A D n) (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    n*mixed P (A::l) ≤ mixed P (l ++ [D]) := by
  refine (h.valid l hl hd).trans_eq (mixed_perm (hl.cons h.last) hd ?_)
  simpa using (show (D::(l++[])).Perm (l++[D]) from List.perm_middle.symm)
theorem xprice (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) (hD : Good D)
    (hle : A^n ≤ D) : Price J (varied K (eqn K i)) (both D D) n := by
  refine ⟨varied_good _,both_good hD hD,?_⟩
  intro l hl hd
  have h₁ : (west ι A)^n ≤ west ι D := by
    rw [west,west,carry,carry,←Submodule.map_pow]
    exact Submodule.map_mono hle
  have h₂ : (east ι A)^n ≤ east ι D := by
    rw [east,east,carry,carry,←Submodule.map_pow]
    exact Submodule.map_mono hle
  exact diff_price hl hd (west_good ι hA) (east_good ι hA) (both_good hD hD)
    ⟨_,hx,rfl⟩ ⟨_,hx,rfl⟩ (h₁.trans le_sup_left) (h₂.trans le_sup_right)
theorem seed_price (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) :
    Price J (varied K (eqn K i)) (dual A A) 1 := by
  refine ⟨varied_good _,dual_good hA hA,?_⟩
  intro l hl hd
  rw [Nat.cast_one,one_mul]
  apply mixed_mono hl hd (varied_good _) (dual_good hA hA)
  apply Submodule.span_le.mpr
  rintro _ (rfl|hr)
  · exact (dual_good hA hA).1
  rw [Set.mem_singleton_iff] at hr
  rw [hr,eqn]
  have hl : lmap K ι ι («X» i) ∈ west ι A := ⟨_,hx,rfl⟩
  have hr : rmap K ι ι («X» i) ∈ east ι A := ⟨_,hx,rfl⟩
  exact Submodule.sub_mem _
    (by simpa only [dual,mul_one] using Submodule.mul_mem_mul hl (east_good ι hA).1)
    (by simpa only [dual,one_mul] using Submodule.mul_mem_mul (west_good ι hA).1 hr)
end Atlas71.Multi.External
end
end

/- AtlasStepFees71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
variable {U V W H G F : Submodule K (MvPolynomial ι K)}
theorem ok3 (ha : Good A) (hD : Good D) (hu : Good U) : ProperList [A,D,U] :=
  (((show ProperList [] by simp [ProperList]).cons hu).cons hD).cons ha
theorem three_price (h₁ : Price P U D n) (h₂ : Price P V D m) (h₃ : Price P W D k)
    (hh : Good H) (hg : Good G) (ha : Good A) (hd : dim P ≤ 6) :
    (k:ℚ)*m*n*mixed P [U,V,W,H,G,A] ≤ mixed P [H,G,A,D,D,D] := by
  have he := h₁.last
  have h₄ := h₁.next (((ok3 hh hg ha).cons h₃.first).cons h₂.first) hd
  have h₅ := h₂.next (((ok3 hg ha he).cons hh).cons h₃.first) hd
  have h₆ := h₃.next (((ok3 ha he he).cons hg).cons hh) hd
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg m)).trans h₅)
    (Nat.cast_nonneg k)).trans h₆
theorem pair_price (h₁ : Price P U A 1) (h₂ : Price P V D 1)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U::V::l) ≤ mixed P (A::D::l) := by
  have h₃ := h₁.valid _ (hl.cons h₂.first) hd
  have h₄ := h₂.valid _ (hl.cons h₁.last) hd
  rw [Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₂.first).cons h₁.last)
    hd (List.Perm.swap V A l)] at h₃
  rw [Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₁.last).cons h₂.last)
    hd (List.Perm.swap A D l)] at h₄
  exact h₃.trans h₄
theorem second_mul (hu : Good U) (ha : Good A) (hd' : Good D)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U::A*D::l) = mixed P (U::A::l) + mixed P (U::D::l) := by
  rw [mixed_perm ((hl.cons (ha.mul hd')).cons hu) hd (List.Perm.swap (A*D) U l),
    mixed_mul (hl.cons hu) hd ha hd',
    mixed_perm ((hl.cons hu).cons ha) hd (List.Perm.swap U A l),
    mixed_perm ((hl.cons hu).cons hd') hd (List.Perm.swap U D l)]
theorem split_both (hu : Good U) (hv : Good V) (ha : Good A) (hd' : Good D)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U*V::A*D::l) = (mixed P (U::A::l) + mixed P (U::D::l)) +
      (mixed P (V::A::l) + mixed P (V::D::l)) := by
  rw [mixed_mul (hl.cons (ha.mul hd')) hd hu hv, second_mul hu ha hd' hl hd,second_mul hv ha hd' hl hd]
end Atlas71.Multi.External
end
end

/- AtlasPairSlot71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
abbrev jetBoth := both «Y» «Y»
abbrev facet (i : ι) := varied Ω (eqn Ω i)
abbrev row : List ι := [0,1,2,3,4]
theorem proper_jet : Good jetBoth := both_good jet_good jet_good
theorem dims (hp : Parent P false) (hq : Parent Q false) : dim (outer P Q) = 6 := by
  rw [outer_dim hp.prime hq.prime,hp.size,hq.size]
theorem atom (J : Ideal B₀) (i : Fin 3)
    (hn : n ≤ 88024) (hd : n*i.val ≤ 28896) :
    Price J (facet (xSlot slots i)) jetBoth n := by
  let A := boxSpace slots Ω 1 i.val ![0,0]
  have ha : Good A := box_good ..
  have hx : (MvPolynomial.X (xSlot slots i) : R) ∈ A := by
    apply (MvPolynomial.monomial_mem_restrictSupport Ω).mpr
    left
    fin_cases i <;> simp [box,xSlot,seedSlot]
  apply xprice _ _ ha hx jet_good
  intro f hf
  exact box_incl slots (show n*1 ≤ 88024 by omega) hd
    (show ∀ k, n*(![0,0] : Fin 2 → ℕ) k ≤ (![0,0] : Fin 2 → ℕ) k by
      intro k;fin_cases k <;> simp) (box_pow slots hf)
theorem price0' (J : Ideal B₀) : Price J (facet 0) jetBoth 88024 :=
  atom J 0 le_rfl (by decide)
theorem price1' (J : Ideal B₀) : Price J (facet 1) jetBoth 28896 :=
  atom J 1 (by decide) (by decide)
theorem price2' (J : Ideal B₀) : Price J (facet 2) jetBoth 14448 :=
  atom J 2 (by decide) (by decide)
theorem price3' (J : Ideal B₀) : Price J (facet 3) (dual S S) 1 :=
  Atlas71.Multi.External.seed_price J 3 S_good (by rw [S_varied];exact Submodule.subset_span (by simp))
theorem price4' (J : Ideal B₀) : Price J (facet 4) (dual T T) 1 :=
  Atlas71.Multi.External.seed_price J 4 T_good (by rw [T_varied];exact Submodule.subset_span (by simp))
theorem jet_null (hp : Parent P false) : mixed P [«Y»,«Y»,«Y»] = 0 := by
  have hm := Flow.projection_drop hp.prime fromJet _
    (ok3 jet_box_good jet_box_good jet_box_good) hp.size.le
    (show dim (jetIdeal P) < 3 from Nat.lt_succ_of_le (show dim (jetIdeal P) = 2 from hp.jets).le)
  change mixed P [jetCarry jetBox,jetCarry jetBox,jetCarry jetBox] = 0 at hm
  rwa [jet_box_eq] at hm
end Iris71.Geo.Pairing
end
end

/- AtlasPairPrice71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
def scale : ℚ := 14448*28896*88024
def bill (P Q : Ideal R) (U : Submodule Ω B₀) :=
  mixed (outer P Q) [dual S S,dual T T,U,jetBoth,jetBoth,jetBoth]
theorem shared_bound (hp : Parent P false) (hq : Parent Q false)
    (hc : Shared P Q row C) (ha : Good A) :
    scale * ∑ J ∈ C, mixed J [A] ≤ bill P Q (west ι A) := by
  have hd := (dims hp hq).le
  let M := outer P Q
  have h₁ := price3' M
  have h₂ := price4' M
  have hw := west_good ι ha
  have hh := three_price (price0' M) (price1' M) (price2' M) h₁.first h₂.first hw hd
  push_cast at hh
  have hg := proper_jet
  refine (mul_le_mul_of_nonneg_left (hc.bound A ha) (show (0:ℚ) ≤ scale by
    unfold scale;norm_num)).trans (hh.trans ?_)
  exact pair_price h₁ h₂ ((ok3 hg hg hg).cons hw) hd
theorem swap_bill (hp : Parent P false) (hq : Parent Q false) (hu : Good U) :
    bill P Q U =
    mixed (outer P Q) [U,dual S S,dual T T,jetBoth,jetBoth,jetBoth] := by
  have hg := proper_jet
  exact mixed_perm ((((ok3 hg hg hg).cons hu).cons (dual_good T_good T_good)).cons
    (dual_good S_good S_good)) (dims hp hq).le
      (List.perm_middle (l₁:=[dual S S,dual T T]) (l₂:=[jetBoth,jetBoth,jetBoth]))
theorem jet_bound (hp : Parent P false) (hq : Parent Q false)
    (hc : Shared P Q row C) :
    scale * ∑ J ∈ C, mixed J [«Y»] ≤ bill P Q jetBoth := by
  have hg := proper_jet
  refine (shared_bound hp hq hc jet_good).trans ?_
  rw [swap_bill hp hq (west_good ι jet_good),swap_bill hp hq hg]
  exact mixed_mono (((ok3 hg hg hg).cons (dual_good T_good T_good)).cons
    (dual_good S_good S_good)) (dims hp hq).le (west_good ι jet_good) hg le_sup_left
def part (P Q : Ideal R) (U V W : Submodule Ω B₀) :=
  mixed (outer P Q) [U,V,W,jetBoth,jetBoth,jetBoth]
theorem spread_bill (hp : Parent P false) (hq : Parent Q false) (hu : Good U) :
    bill P Q U =
      (part P Q (west ι S) (west ι T) U + part P Q (west ι S) (east ι T) U) +
      (part P Q (east ι S) (west ι T) U + part P Q (east ι S) (east ι T) U) := by
  have hg := proper_jet
  exact split_both (west_good ι S_good) (east_good ι S_good)
    (west_good ι T_good) (east_good ι T_good) ((ok3 hg hg hg).cons hu) (dims hp hq).le
end Iris71.Geo.Pairing
end
end

/- AtlasPairCollect71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
variable {W : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)} {l r : List System} {m : ℕ}
theorem collect (hp : Parent P false) (hq : Parent Q false)
    (hu : Good U) (hv : Good V) (hw : Good W)
    (n m : ℕ) (hl : ProperList l) (hr : ProperList r)
    (hn : 3 = n+l.length) (hm : 3 = m+r.length)
    (h : [jetBoth,jetBoth,jetBoth,U,V,W].Perm
       (List.replicate (n+m) jetBoth ++ separate l r)) :
    part P Q U V W = mixed P (List.replicate n «Y» ++ l) *
      mixed Q (List.replicate m «Y» ++ r) := by
  have hg := proper_jet
  have h₀ := (List.perm_append_comm (l₁:=[U,V,W]) (l₂:=[jetBoth,jetBoth,jetBoth])).trans h
  exact (mixed_perm ((((ok3 hg hg hg).cons hw).cons hv).cons hu)
    (dims hp hq).le h₀).trans (outer_price hp.prime hq.prime jet_good jet_good hl hr
      (hp.size.trans hn).le (hq.size.trans hm).le (by rw [dims hp hq];omega))
theorem roll3 (U V W : Submodule Ω B₀) :
    [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,U,V] :=
  List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.perm_middle (l₁:=[U,V]) (l₂:=[]))
theorem flip3 (U V W : Submodule Ω B₀) :
    [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,V,U] :=
  (List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.Perm.swap V U [W])).trans
    (roll3 V U W)
theorem ok1 (ha : Good A) : ProperList [A] :=
  (show ProperList [] by simp [ProperList]).cons ha
theorem nilok : ProperList ([] : List System) := by simp [ProperList]
theorem cost_seed (hp : Parent P false) (hq : Parent Q false) (ha : Good A)
    (hj : degreeJ Q = 0) :
    bill P Q (west ι A) = mixed P [«Y»,A,T]*mixed Q [«Y»,«Y»,S] +
      mixed P [«Y»,«Y»,A]*mixed Q [«Y»,S,T] := by
  have hs := west_good ι S_good
  have ht := west_good ι T_good
  have hs' := east_good ι S_good
  have ht' := east_good ι T_good
  have hw := west_good ι ha
  have h₀ : part P Q (west ι S) (west ι T) (west ι A) =
      mixed P [A,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
    collect hp hq hs ht hw 0 3 (ok3 ha S_good T_good) nilok rfl rfl (roll3 _ _ _)
  have h₁ : part P Q (west ι S) (east ι T) (west ι A) =
      mixed P [«Y»,A,S] * mixed Q [«Y»,«Y»,T] :=
    collect hp hq hs ht' hw 1 2 ((ok1 S_good).cons ha) (ok1 T_good) rfl rfl (roll3 _ _ _)
  have h₂ : part P Q (east ι S) (west ι T) (west ι A) =
      mixed P [«Y»,A,T] * mixed Q [«Y»,«Y»,S] :=
    collect hp hq hs' ht hw 1 2 ((ok1 T_good).cons ha) (ok1 S_good) rfl rfl (flip3 _ _ _)
  have h₃ : part P Q (east ι S) (east ι T) (west ι A) =
      mixed P [«Y»,«Y»,A] * mixed Q [«Y»,S,T] :=
    collect hp hq hs' ht' hw 2 1 (ok1 ha) seeds_proper rfl rfl (roll3 _ _ _)
  have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
  rw [spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,h₄,mul_zero,mul_zero,zero_add,zero_add]
end Iris71.Geo.Pairing
end
end

/- AtlasPairRates71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
theorem cost_jet (hp : Parent P false) (hq : Parent Q false) (hj : degreeJ Q = 0) :
    bill P Q jetBoth = mixed P [«Y»,«Y»,T]*mixed Q [«Y»,«Y»,S] := by
  have hs := west_good ι S_good
  have ht := west_good ι T_good
  have hs' := east_good ι S_good
  have ht' := east_good ι T_good
  have hw := proper_jet
  have h₀ : part P Q (west ι S) (west ι T) jetBoth =
      mixed P [«Y»,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
    collect hp hq hs ht hw 1 3 seeds_proper nilok rfl rfl (roll3 _ _ _)
  have h₁ : part P Q (west ι S) (east ι T) jetBoth =
      mixed P [«Y»,«Y»,S] * mixed Q [«Y»,«Y»,T] :=
    collect hp hq hs ht' hw 2 2 (ok1 S_good) (ok1 T_good) rfl rfl (roll3 _ _ _)
  have h₂ : part P Q (east ι S) (west ι T) jetBoth =
      mixed P [«Y»,«Y»,T] * mixed Q [«Y»,«Y»,S] :=
    collect hp hq hs' ht hw 2 2 (ok1 T_good) (ok1 S_good) rfl rfl (flip3 _ _ _)
  have h₃ : part P Q (east ι S) (east ι T) jetBoth =
      mixed P [«Y»,«Y»,«Y»] * mixed Q [«Y»,S,T] :=
    collect hp hq hs' ht' hw 3 1 nilok seeds_proper rfl rfl (roll3 _ _ _)
  have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
  rw [spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,jet_null hp,h₄,
    mul_zero,mul_zero,zero_mul,zero_add,zero_add,add_zero]
theorem first_bound (hp : Parent P false) (hq : Parent Q false) (hi : degreeI P = 0)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, lineN J ≤ degreeG P * degreeI Q / Link.c θ := by
  have hm := shared_bound hp hq hc S_good
  have h₄ : mixed P [«Y»,«Y»,S] = 0 := by unfold degreeI at hi;linarith only [hi]
  rw [cost_seed hp hq S_good hj,h₄,zero_mul,add_zero] at hm
  unfold scale at hm
  unfold lineN degreeG degreeI Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
theorem second_bound (hp : Parent P false) (hq : Parent Q false)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, lineR J ≤ degreeG Q * degreeJ P / Link.c θ := by
  have hm := shared_bound hp hq hc T_good
  have h₄ : mixed P [«Y»,T,T] = 0 := (mixed_perm (ok3 jet_good T_good T_good)
    hp.size.le (List.Perm.swap T «Y» [T])).trans (Flow.reverse_zero hp jet_good)
  rw [cost_seed hp hq T_good hj,h₄,zero_mul,zero_add] at hm
  unfold scale at hm
  unfold lineR degreeG degreeJ Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
theorem third_bound (hp : Parent P false) (hq : Parent Q false)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, mixed J [«Y»] ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
  have hm := jet_bound hp hq hc
  rw [cost_jet hp hq hj] at hm
  unfold scale at hm
  unfold degreeJ degreeI Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
end Iris71.Geo.Pairing
end
end

/- AtlasDormant71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
theorem incidence (hp : Parent P false) (hq : Parent Q false)
    (hi : degreeI P = 0) (hj : degreeJ Q = 0) :
    ∃ C : Finset (Ideal R),
      (∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ dim J = 1) ∧
      (∀ x ∈ zeroLocus Ω P, x ∈ zeroLocus Ω Q →
        (∃ J ∈ C, x ∈ zeroLocus Ω J) ∨
        ∃ J : Ideal R, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ 2 ≤ dim J ∧ x ∈ zeroLocus Ω J) ∧
      (∑ J ∈ C, lineN J) ≤ degreeG P * degreeI Q / Link.c θ ∧
      (∑ J ∈ C, lineR J) ≤ degreeG Q * degreeJ P / Link.c θ ∧
      (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
  obtain ⟨C,hc⟩ := shared (v:=row) hp.prime hq.prime
    (by intro i;fin_cases i <;> simp [row]) (by rw [hp.size,hq.size];rfl)
  exact ⟨C,hc.has,hc.covers,first_bound hp hq hi hj hc,second_bound hp hq hj hc,
    third_bound hp hq hj hc⟩
end Iris71.Geo.Pairing
end
end

/- IrisStillSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
theorem up_omit (f : PairRing) (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 4) :
    degreeOf i (up f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem up_first (f : PairRing) : degreeOf 3 (up f) = degreeOf 0 f :=
  degreeOf_rename_of_injective Radial.scalar_inj 0
theorem up_second (f : PairRing) : degreeOf 0 (up f) = degreeOf 1 f :=
  degreeOf_rename_of_injective Radial.scalar_inj 1
theorem lift_bound (l : Lift (up f) H) :
    Bound H (degreeOf 1 f) 0 ![degreeOf 0 f,0] := by
  apply bound_iff.mpr
  intro m hm
  rw [←raw_support] at hm
  have hu := l.small hm
  have h₀ := degreeOf_le_iff.mp (up_second f).le m hu
  have h₁ := degreeOf_le_iff.mp (up_omit f 1 (.inl rfl)).le m hu
  have h₂ := degreeOf_le_iff.mp (up_omit f 2 (.inr (.inl rfl))).le m hu
  have h₃ := degreeOf_le_iff.mp (up_first f).le m hu
  have h₄ := degreeOf_le_iff.mp (up_omit f 4 (.inr (.inr rfl))).le m hu
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem up_down (h : Bound H d 0 ![a,0]) : up (down (includeRaw H)) = includeRaw H := by
  have hh : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 4 → degreeOf i (includeRaw H) = 0 := by
    intro i hi
    rw [raw_var]
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    have hu := bound_iff.mp h m hm
    change _ ∧ _ ∧ _ ∧ m 4 ≤ 0 at hu
    rcases hi with rfl|rfl|rfl <;> omega
  obtain ⟨p,hp⟩ := Radial.scalar_pre (hh 2 (.inr (.inl rfl))) (hh 1 (.inl rfl))
    (hh 4 (.inr (.inr rfl)))
  change up p = includeRaw H at hp
  rw [←hp,down_up]
theorem down_degrees (h : Bound H d 0 ![a,0]) :
    degreeOf 0 (down (includeRaw H)) ≤ a ∧ degreeOf 1 (down (includeRaw H)) ≤ d := by
  rw [←up_first,←up_second,up_down h,raw_var,raw_var]
  refine ⟨degreeOf_le_iff.mpr (fun _ hm => (bound_iff.mp h _ hm).2.2.1),?_⟩
  exact degreeOf_le_iff.mpr fun _ hm =>
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (bound_iff.mp h _ hm).1
theorem down_sample (l : Lift (up f) H) (hz : aeval (pair g s z) f = 0) :
    eval (pair g s z) (down (includeRaw H)) = 0 := by
  rw [← aeval_eq_eval,← pair_eval,up_down (lift_bound l),raw_eval]
  exact (congrArg _ (l.zeros _ _ _ ((pair_eval ..).trans hz))).trans (map_zero _)
end Iris71.Geo.Still
end
end

/- IrisStillPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
variable {h : ℕ} {t : Finset K}
theorem derivative_cut (l : Lift (up f) H) (hd : f ∣ down (includeRaw H))
    (hu : 0 < degreeOf 1 f) (hl : degreeOf 1 f < p7000) :
    ¬ f ∣ down (includeRaw (pderiv 0 H)) := by
  have h := lift_bound l
  have hn : down (includeRaw H) ≠ 0 :=
    fun he => l.ne ((up_down h).symm.trans (by rw [he,map_zero]))
  have he := ((down_degrees h).2).antisymm (var_dvd 1 hd hn)
  have ht : degreeOf 0 (includeRaw H) = degreeOf 1 f := by
    rw [← up_down h,up_second,he]
  have hw : pderiv 0 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [ht];exact nat_ne hu hl)
  have hb : includeRaw (pderiv 0 H) = pderiv 0 (includeRaw H) :=
    (pderiv_map ..).symm
  have hz := up_down (u_bound h)
  have hx : down (includeRaw (pderiv 0 H)) ≠ 0 :=
    fun he => hw (hb.symm.trans (hz.symm.trans (by rw [he,map_zero])))
  intro ha
  have hc := var_dvd 1 ha hx
  rw [←up_second (down (includeRaw (pderiv 0 H))),hz,hb] at hc
  have hh := hc.trans (degreeOf_pderiv_le_sub_one ..)
  rw [ht] at hh
  omega
theorem price (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hf : Prime f) (hj : dim (Ideal.span {f}) = 1)
    (ha : 1 ≤ degreeOf 0 f) (hu : 1 ≤ degreeOf 1 f) (hl : degreeOf 1 f < p7000)
    (hz : ∀ z ∈ Γ, aeval (pair g s z) f = 0) :
    (Γ.card:ℚ) ≤ 524890 * (degreeOf 0 f:ℚ) * degreeOf 1 f := by
  have hn : up f ≠ 0 := fun he => hf.ne_zero ((down_up f).symm.trans (by rw [he,map_zero]))
  obtain ⟨H,l⟩ := choose_lift hn
  have hF := lift_bound l
  have hv (z) (hm : z ∈ Γ) := down_sample l (hz z hm)
  by_cases hd : f ∣ down (includeRaw H)
  case neg =>
    have ht := intersection (Γ:=Γ) (pair_inj g s).injOn hf hd le_rfl le_rfl
      (down_degrees hF).1 (down_degrees hF).2 hz
      (fun z hm => by rw [aeval_eq_eval];exact hv z hm)
    apply ht.trans
    gcongr
    norm_num
  let D := down (includeRaw (pderiv 0 H))
  let bad (z : K) := aeval (pair g s z) D = 0
  let L := Γ.filter bad
  let U := Γ.filter (fun z => ¬bad z)
  have hu' : U ⊆ Γ := filter_subset _ _
  have hB (z) (hm : z ∈ U) :
      eval (pair g s z) (down (includeRaw (den H))) ≠ 0 := by
    have he : aeval (pair g s z) D ≠ 0 := (mem_filter.mp hm).2
    rw [aeval_eq_eval] at he
    rw [den,map_pow,map_pow,map_pow]
    exact pow_ne_zero _ he
  have ht := intersection (Γ:=L) (pair_inj g s).injOn hf (derivative_cut l hd hu hl) le_rfl le_rfl
    (down_degrees (u_bound hF)).1 (down_degrees (u_bound hF)).2
    (fun z hm => hz z (mem_filter.mp hm).1) (fun z hm => (mem_filter.mp hm).2)
  have hr := senses (fun z hm => hv z (hu' hm)) hB
  have hi := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hc := (ladder hF hu ha).total hg hh (hu'.trans hs) hr hB (pair_inj g s).injOn
    hi bot_le hj (fun z hm => by
      rw [mem_zeroLocus_iff]
      intro p hp
      obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul,hz z (hu' hm),zero_mul])
  have hm : (L.card:ℚ)+U.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not bad
  have hx := (panel_area hf.ne_zero le_rfl le_rfl)
  rw [List.replicate_succ,List.replicate_zero,pow_one] at hc
  linarith only [ht,hm,hx,hc]
end Iris71.Geo.Still
end
end

/- IrisHollowSlots -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {n m k : ℕ} {axis : Bool}
abbrev view (e : Fin n → Fin 5) (P : Ideal R) :=
  P.comap (rename e : MvPolynomial (Fin n) Ω →ₐ[Ω] R)
theorem nested (P : Ideal R) (e : Fin m → Fin 5) (f : Fin n → Fin m) :
    (view e P).comap (rename f : MvPolynomial (Fin n) Ω →ₐ[Ω] _) = view (e ∘ f) P := by
  ext g
  simp only [view,Ideal.mem_comap,rename_rename]
theorem lower (hp : P.IsPrime) (e : Fin n → Fin 5) (f : Fin m → Fin 5)
    (h : ∀ i, ∃ j, f j = e i) : dim (view e P) ≤ dim (view f P) := by
  choose k hk using h
  have he : f ∘ k = e := funext hk
  have hq : (view f P).IsPrime := hp.comap _
  have hd := dim_pullback (rename k) hq
  rw [nested,he] at hd
  exact hd
theorem equal (hp : P.IsPrime) (e : Fin n → Fin 5) (f : Fin m → Fin 5)
    (h : ∀ i, ∃ j, f j = e i) (h' : ∀ i, ∃ j, e j = f i) :
    dim (view e P) = dim (view f P) :=
  (lower hp e f h).antisymm (lower hp f e h')
def reorder : Fin 5 → Fin 5 := ![0,3,4,1,2]
def swapJets : Fin 5 → Fin 5 := ![0,2,1,3,4]
def three : Fin 3 → Fin 5 := ![0,3,4]
abbrev swapped (P : Ideal R) := view swapJets P
abbrev sorted (P : Ideal R) := view reorder P
theorem full_dim (hp : P.IsPrime) (e : Fin 5 → Fin 5) (he : Function.Surjective e) :
    dim (view e P) = dim P := by
  have h := equal hp e id (fun i => ⟨e i,rfl⟩) he
  have h₀ : view id P = P := by ext x;simp [view]
  rwa [h₀] at h
theorem sorted_dim (hp : P.IsPrime) : dim (sorted P) = dim P :=
  full_dim hp _ (fun i => ⟨(![0,3,4,1,2] : Fin 5 → Fin 5) i,by fin_cases i <;> rfl⟩)
theorem swapped_dim (hp : P.IsPrime) : dim (swapped P) = dim P :=
  full_dim hp _ (fun i => ⟨swapJets i,by fin_cases i <;> rfl⟩)
theorem seed_lower (h : Parent P axis) (e : Fin n → Fin 5)
    (he : ∀ i, ∃ j, e j = seedSlot slots i) : 2 ≤ dim (view e P) := by
  have hh := lower h.prime (seedSlot slots) e he
  change dim (seedIdeal P) ≤ _ at hh
  rwa [h.seeds,dim_zero_ideal,Fintype.card_fin] at hh
theorem plane_lower (h : Parent P axis) : 2 ≤ dim (planeIdeal P) := by
  apply seed_lower h planeVar
  intro i;fin_cases i
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩
theorem three_dim (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    dim (view three P) = 2 := by
  apply le_antisymm
  · rw [← hv]
    exact lower h.prime three planeVar (fun i => ⟨(![0,2,3] : Fin 3 → Fin 4) i,
      by fin_cases i <;> rfl⟩)
  exact seed_lower h three (fun i => ⟨i.succ,by fin_cases i <;> rfl⟩)
end Iris71.Geo.Hollow
end
end

/- IrisHollowPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
theorem sorted_jets (P : Ideal R) : jetIdeal (sorted P) = view three P := by
  have he : reorder ∘ xSlot slots = three := by funext i;fin_cases i <;> rfl
  rw [←he]
  exact nested ..
theorem reordered_three (hp : P.IsPrime) :
    dim (removeOne 3 (sorted P)) = dim (planeIdeal P) := by
  unfold removeOne sorted projectVar
  rw [nested]
  exact equal hp (reorder ∘ retainVar 3) planeVar
    (fun i => ⟨(![0,2,3,1] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
    (fun i => ⟨(![0,3,1,2] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
theorem reordered_four (hp : P.IsPrime) :
    dim (removeOne 4 (sorted P)) = dim (planeIdeal (swapped P)) := by
  unfold removeOne sorted projectVar planeIdeal swapped
  rw [nested,nested]
  exact equal hp (reorder ∘ retainVar 4) (swapJets ∘ planeVar)
    (fun i => ⟨(![0,2,3,1] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
    (fun i => ⟨(![0,3,1,2] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
theorem replane (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    dim (planeIdeal (swapped P)) = 3 := by
  have hs : (sorted P).IsPrime := h.prime.comap _
  have hd : dim (removeOne 3 (sorted P)) < dim (sorted P) := by
    rw [reordered_three h.prime,hv,sorted_dim h.prime,h.size]
    decide
  rw [←reordered_four h.prime,extra_t hs hd,sorted_jets,cylinder_dim
    (I:=view three P) (h.prime.comap _),three_dim h hv]
theorem three_inj : Function.Injective three := by
  intro i j;fin_cases i <;> fin_cases j <;> decide
theorem no_slope (h : Parent P axis) (hv : dim (planeIdeal P) = 2)
    (q : PlaneLaw (swapped P) F d) : planeY F = 0 := by
  obtain ⟨p,hp,he⟩ := prime_view h.prime three_inj
    (show dim (view three P)+1 = Fintype.card (Fin 3) by rw [three_dim h hv,Fintype.card_fin])
  have hm : rename three p ∈ P := by
    change p ∈ view three P
    rw [view,he]
    exact Ideal.mem_span_singleton_self _
  have hu : swapJets ∘ three = three := by funext i;fin_cases i <;> rfl
  have hs : rename three p ∈ swapped P := by
    rw [swapped,view,Ideal.mem_comap,rename_rename,hu]
    exact hm
  have hz (i : Fin 5) (hi : i = 1 ∨ i = 2) : degreeOf i (rename three p) = 0 := by
    by_contra hh
    obtain ⟨j,_,hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
    subst i
    fin_cases j <;> revert hi <;> decide
  exact Nat.eq_zero_of_le_zero ((var_dvd 1 ((q.test _ (hz 2 (.inr rfl))).mp hs)
    hp.ne_zero).trans (hz 1 (.inl rfl)).le)
theorem stable (hw : degreeOf 2 F = 0) (hy : planeY F = 0) :
    rename swapJets F = F := by
  obtain ⟨p,hp⟩ := exists_rename_eq_of_vars_subset_range F three three_inj (by
    intro i hi
    have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact (hn hy).elim
    · exact (hn hw).elim
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩)
  have hu : swapJets ∘ three = three := by funext i;fin_cases i <;> rfl
  rw [←hp,rename_rename,hu]
theorem scalar_mem (q : PlaneLaw (swapped P) F d) (hy : planeY F = 0) : F ∈ P := by
  have hh := q.mem
  rwa [swapped,view,Ideal.mem_comap,stable q.free hy] at hh
theorem swapped_law (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    ∃ F d, PlaneLaw (swapped P) F d ∧ planeY F = 0 ∧ F ∈ P := by
  obtain ⟨F,d,q⟩ := plane_law (P:=swapped P) (h.prime.comap _)
    ((swapped_dim h.prime).trans h.size) (replane h hv)
  exact ⟨F,d,q,no_slope h hv q,scalar_mem q (no_slope h hv q)⟩
end Iris71.Geo.Hollow
end
end

/- IrisHollowWidth -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
variable {l : List System}
open Iris71.Height
abbrev flipMap : R →ₐ[Ω] R := rename swapJets
theorem swap_inj : Function.Injective swapJets := by
  intro i j;fin_cases i <;> fin_cases j <;> decide
theorem carry_axis (i : Fin 5) (hi : swapJets i = i) :
    carry flipMap (varied Ω (v i : R)) = varied Ω (v i : R) := by
  simp [carry,flipMap,varied,Submodule.map_span,hi]
theorem carry_u : carry flipMap axisU = axisU := carry_axis _ rfl
theorem carry_s : carry flipMap S = S := by rw [S_varied,carry_axis _ rfl]
theorem carry_t : carry flipMap T = T := by rw [T_varied,carry_axis _ rfl]
theorem carry_frame : carry flipMap (frame 1 1) ≤ frame 1 2 := by
  rintro _ ⟨f,hf,rfl⟩
  change rename swapJets f ∈ frame 1 2
  rw [frame,boxSpace,mem_restrictSupport_iff]
  intro m hm
  rw [Finset.mem_coe,support_rename_of_injective swap_inj] at hm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
  change f ∈ frame 1 1 at hf
  rw [frame,boxSpace,mem_restrictSupport_iff] at hf
  have h₁ : a 0+a 1+a 2 ≤ 1 := (hf ha).1
  have h₂ : a 3 ≤ 0 := (hf ha).2.2 0
  have h₃ : a 4 ≤ 0 := (hf ha).2.2 1
  have he (i : Fin 5) : Finsupp.mapDomain swapJets a (swapJets i) = a i :=
    Finsupp.mapDomain_apply_of_injective swap_inj _ _
  let b := Finsupp.mapDomain swapJets a
  change b (swapJets 0)+b (swapJets 2)+b (swapJets 1) ≤ 1 ∧
    b (swapJets 2)+2*b (swapJets 1) ≤ 2 ∧ ∀ j : Fin 2, b (seedSlot slots j) ≤ _
  unfold b
  simp only [he]
  refine ⟨by omega,by omega,?_⟩
  intro j
  fin_cases j
  · exact (he 3).trans_le h₂
  exact (he 4).trans_le h₃
theorem projected (hp : P.IsPrime) (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 3) :
    mixed (swapped P) l ≤ mixed P (l.map (carry flipMap)) := by
  have he : dim P = dim (P.comap flipMap) := (swapped_dim hp).symm
  have h₀ : dim (P.comap flipMap) ≤ l.length := by rw [←he,hd,hn]
  obtain ⟨e,h₁,h₂⟩ := projection_degree hp flipMap he
  rw [h₂ l hl h₀]
  exact le_mul_of_one_le_left (mixed_nonneg hl h₀) (by exact_mod_cast h₁)
theorem front_scale_gen (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2)
    (k : ℕ) (h₀ : k ≤ 14448) :
    k*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
  have hd' : dim P ≤ l.length+1 := by rw [hd,hn]
  have h₁ := mixed_mono hl hd' (carry_good _ (frame_good 1 1)) (frame_good 1 2) carry_frame
  have hy : Good «Y» := frame_good 88024 28896
  have h₂ := frame_power (n:=k) (d:=1) (w:=2) (m:=1) (by omega) (by omega)
  have h₃ := mixed_mono hl hd' ((frame_good 1 2).pow k) (hy.pow 1) h₂
  rw [mixed_pow hl hd' (frame_good 1 2),pow_one] at h₃
  exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans h₃
theorem front_scale (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2) :
    14448*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using front_scale_gen hd hl hn 14448 le_rfl
theorem base_scale_gen (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2)
    (k : ℕ) (hk : k ≤ 88024) :
    k*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
  have hd' : dim P ≤ l.length+1 := by rw [hd,hn]
  have hy : Good «Y» := frame_good 88024 28896
  have h₂ := (axisU_cap k).trans
    (frame_power (n:=k) (d:=1) (w:=0) (m:=1) (by omega) (by omega))
  have h₃ := mixed_mono hl hd' (axisU_good.pow k) (hy.pow 1) h₂
  rw [mixed_pow hl hd' axisU_good,pow_one] at h₃
  exact h₃
theorem base_scale (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2) :
    88024*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using base_scale_gen hd hl hn 88024 le_rfl
end Iris71.Geo.Hollow
end
end

/- IrisHollowDegrees -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
open Iris71.Height
open Iris71.Dual (θ)
theorem scalar_degree (h : Parent P axis) (q : PlaneLaw (swapped P) F d) :
    (θ/2)*(planeX F:ℚ) ≤ degreeG P := by
  have hl : ProperList [S,T] := (proper1 T_good).cons S_good
  have hu := projected h.prime h.size (hl.cons (frame_good 1 1)) rfl
  simp only [List.map_cons,List.map_nil,carry_s,carry_t,q.total] at hu
  have hd := front_scale h.size hl rfl
  have he : (planeX F:ℚ) ≤ d*(planeX F:ℚ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast q.pos)
  unfold θ degreeG
  linarith only [he,hu,hd]
theorem scalar_side (h : Parent P axis) {L : System} (hl : Good L) (hc : carry flipMap L = L)
    (hw : mixed (swapped P) [axisU,frame 1 1,L] = mixed (swapped P) [frame 1 1,frame 1 1,L]) :
    θ/2*mixed (swapped P) [frame 1 1,frame 1 1,L] ≤ mixed P [«Y»,«Y»,L]/88024^2 := by
  have hv := frame_good 1 1
  have hy : Good «Y» := frame_good ..
  have hp := proper1 hl
  have h₀ := projected h.prime h.size ((hp.cons hv).cons axisU_good) rfl
  simp only [List.map_cons,List.map_nil,carry_u,hc,hw] at h₀
  have h₁ := base_scale h.size (hp.cons (carry_good flipMap hv)) rfl
  rw [three_swap h.size hy (carry_good flipMap hv) hl] at h₁
  have h₂ := front_scale h.size (hp.cons hy) rfl
  unfold θ
  linarith only [h₀,h₁,h₂]
theorem scalar_heights (h : Parent P axis) (hv : dim (planeIdeal P) = 2)
    (q : PlaneLaw (swapped P) F d) :
    (θ/2)*(planeB F:ℚ) ≤ degreeI P ∧ (θ/2)*(planeA F:ℚ) ≤ degreeJ P := by
  obtain ⟨h₁,h₂⟩ := plane_widths (P:=swapped P) (h.prime.comap _)
    ((swapped_dim h.prime).trans h.size) (replane h hv)
  have hi := scalar_side h S_good carry_s h₁
  have hj := scalar_side h T_good carry_t h₂
  rw [q.first] at hi
  rw [q.second] at hj
  have hm (n : ℕ) : (θ/2)*(n:ℚ) ≤ (θ/2)*(d*(n:ℚ)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast q.pos)) (by norm_num [θ])
  exact ⟨(hm _).trans hi,(hm _).trans hj⟩
end Iris71.Geo.Hollow
end
end

/- IrisHollowSingle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
open Still
variable {f : PairRing} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
theorem no_single (hp : P.IsPrime) (hf : F ∈ P) (hn : F ≠ 0)
    (i : Fin 5) (hi : Nonconstant P i) (hs : ∀ j : Fin 5, j ≠ i → degreeOf j F = 0) :
    False := by
  let e := slotsT.trans (Equiv.swap 4 i)
  let k : Fin 1 → Fin 5 := fun _ => i
  have he : e (.inr 0) = i := Equiv.swap_apply_left (4:Fin 5) i
  have hm : seedPoly e Ω 0 = v i := congrArg v he
  have hu : independent e P := single_independent e hp (by rw [hm];exact hi)
  have hh : (aeval (R:=Ω) (seedPoly e Ω)) = rename k := by
    ext j : 1
    rw [aeval_X,rename_X]
    fin_cases j
    exact hm
  rw [independent,hh] at hu
  obtain ⟨p,rfl⟩ := exists_rename_eq_of_vars_subset_range F k
    (fun _ _ _ => Subsingleton.elim ..) (by
      intro j hj
      exact ⟨0,(show j = i from Classical.byContradiction fun h => mem_vars_iff_degreeOf_ne_zero.mp hj
        (hs j h)).symm⟩)
  change p ∈ view k P at hf
  rw [view,hu,Ideal.mem_bot] at hf
  exact hn (by rw [hf,map_zero])
theorem pair_dim (hp : Parent P axis) (hf : Prime f) (hm : up f ∈ P) :
    dim (Ideal.span {f}) = 1 := by
  let J := Ideal.span {f}
  have hi : J.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hd := (NZ.bot hf.ne_zero).cut_dim (n:=1) (by simp)
  rw [bot_sup_eq] at hd
  by_contra hn
  have hz : dim J = 0 := by change dim J ≤ 1 at hd;change dim J ≠ 1 at hn;omega
  let : J.IsPrime := hi
  let : Module.Finite Ω (PairRing ⧸ J) :=
    moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let π := Ideal.Quotient.mkₐ Ω J
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (π (v 1))).isAlgebraic
  have hh : v 1-MvPolynomial.C a ∈ J := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  have he : J ≤ P.comap up := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have ht := he hh
  rw [Ideal.mem_comap,up,map_sub,rename_X,rename_C] at ht
  exact hp.value a ht
theorem scalar_price (hp : Parent P axis) (hf : Prime F) (hm : F ∈ P)
    (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hb : planeB F = 0)
    (hd : planeX F < p7000) (pk : Packet g s t h) (hl : h ≤ 5433)
    (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ 524890*(planeA F:ℚ)*planeX F := by
  have hu : 0 < degreeOf 0 F := by
    by_contra! he
    apply no_single hp.prime hm hf.ne_zero 3 (seed_first hp.seeds)
    intro i hi
    fin_cases i
    · exact Nat.eq_zero_of_le_zero he
    · exact hy
    · exact hw
    · exact (hi rfl).elim
    exact hb
  have ha : 0 < degreeOf 3 F := by
    by_contra! he
    apply no_single hp.prime hm hf.ne_zero 0 hp.value
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hy
    · exact hw
    · exact Nat.eq_zero_of_le_zero he
    exact hb
  have hx : degreeOf 0 F ≤ planeX F := by
    apply degreeOf_le_iff.mpr
    intro m hh
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hh)
  obtain ⟨f,hf'⟩ := Radial.scalar_pre hw hy hb
  change up f = F at hf'
  have hn : f ≠ 0 := fun he => hf.ne_zero (hf'.symm.trans (by rw [he,map_zero]))
  subst F
  have hi := (Ideal.isPrime_span_singleton_of_prime hf).comap up
  rw [up,pull_span Radial.scalar_inj] at hi
  have hq := (Ideal.span_singleton_prime hn).mp hi
  rw [up_first] at ha
  rw [up_second] at hu hx
  have ht := Still.price pk hl hs hq (pair_dim hp hq hm) ha hu (hx.trans_lt hd)
    (fun z hΓ => (pair_eval ..).symm.trans (hz z hΓ _ hm))
  unfold planeA
  rw [up_first]
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
end Iris71.Geo.Hollow
end
end
end Twice
