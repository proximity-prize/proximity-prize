import ProximityPrize.SubmissionLower.QuadJetAltitude
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadJetAccount
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadLoomImage
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Circle
open Finset Cubic.Grid.Arc
open scoped Classical
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
section
def Pays (δ D B L n u : ℕ) : Prop :=
  let K := cells (D-δ) (B-2) (L-1)
  let m := 2*δ-1
  let e := contact (D-δ) (B-2) (4*K) (5*m*(L-1+1)^2) (n-1)
  1≤u ∧ e u ≤ e (u-1) ∧ e u ≤ e (u+1) ∧
    5*m*(132162*degrees D B L) + 262144*(5*m*toll D B L n - e u) <
    (4*(δ^2*132162)+m*(δ*132162))*K +
      5*m*(132162*degrees (D-δ) (B-2) (L-1)+n*178305*(cells D B L-K))

private instance (δ D B L n u : ℕ) : Decidable (Pays δ D B L n u) := by
  unfold Pays
  infer_instance


def Valid (δ D B L n u : ℕ) : Prop :=
  δ≤D ∧ 2≤B ∧ 1≤L ∧ B-2≤D-δ ∧ B≤D ∧ bound δ D B L < 45000000000000000 ∧ Pays δ D B L n u

private def check (δ u : ℕ) : Bool :=
  let L := (148981-4*530-3*δ*182)/(8*δ)
  let P := Valid δ 530 182 L 351 u
  @decide P (by unfold P Valid; infer_instance)

private def checks : List ℕ → ℕ → Bool
  | [], _ => true
  | u::l, d => check d u && checks l (d+1)

private theorem covers (l : List ℕ) (a d : ℕ) (ha : a≤d) (hb : d<a+l.length)
    (h : checks l a = true) : ∃ u, check d u = true := by
  induction l generalizing a with
  | nil => simp at hb; omega
  | cons u l ih =>
    rw [checks,Bool.and_eq_true] at h
    by_cases he : a=d
    · exact ⟨u,he ▸ h.1⟩
    · rw [List.length_cons] at hb
      exact ih (a+1) (by omega) (by omega) h.2

private def tags : List ℕ := [40,40,41,42,43,43,44,45,45,46,47,47,48,49,50,50,51,52,52,53,54,54,55,56,56,57,58,59,59,60,61,61,62,63,63,64,65,65,66,67,67,68,69,70,70,71,72,72,73,74,74,75,76,76,77,78,78,79,80,80,81,82,82,83,84,84,85,86,87,87,88,89,89,90,91,91,92,93,93,94,95,95,96,97,97,98,99,99,100,101,101,102,103,103,104,105,105,106,107,107,108,109,109,110,111,111,112,113,113,114,115,115,116,117,117,118,119,119,120]

private theorem checked : checks tags 55 = true := by decide +kernel

theorem certificate {δ : ℕ} (hd : 55≤δ) (hd' : δ≤173) :
    ∃ L u, Valid δ 530 182 L 351 u := by
  obtain ⟨u,hu⟩ := covers tags 55 δ hd (by
    rw [show tags.length=119 by decide +kernel]
    omega) checked
  refine ⟨(148981-4*530-3*δ*182)/(8*δ),u,?_⟩
  unfold check at hu
  unfold Valid
  exact @of_decide_eq_true _ _ hu

end
section
private theorem contradiction_of_cost {m K H r R h M e «Z» «X» P W F : ℕ}
    (hm : M≤262144) (hr : R+r ≤ m*H) (hh : h≤H)
    (he : M*e ≤ 4*K*r + 5*m*P)
    (hc : H*K+«Z»+«X»+P ≤ W+M*F)
    (hp : 5*m*W + 262144*(5*m*F-e) < (4*R+m*h)*K+5*m*(«Z»+«X»)) : False := by
  have ht : M*(5*m*F) ≤ M*e + 262144*(5*m*F-e) := by
    calc
      _ ≤ M*(e+(5*m*F-e)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
  have hs : (4*R+m*h)*K+4*K*r ≤ 5*m*(H*K) := by
    calc
      _ = (4*(R+r)+m*h)*K := by ring
      _ ≤ (4*(m*H)+m*H)*K := Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hr) (Nat.mul_le_mul_left m hh))
      _ = _ := by ring
  have hpay : 5*m*(H*K) + 5*m*(«Z»+«X») + 5*m*P ≤ 5*m*W + M*(5*m*F) := by
    calc
      _ = 5*m*(H*K+«Z»+«X»+P) := by ring
      _ ≤ 5*m*(W+M*F) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  omega


private theorem price_mono {D B n t : ℕ} (h : B≤D) (ht : n≤t) : price D B n ≤ price D B t := by
  have hh (n : ℕ) : price D B n = ∑ e : Col D B 0,(n-wt B e.val) := by
    simpa using (price_formula D B 0 n h).symm
  rw [hh,hh]
  exact Finset.sum_le_sum (fun i _ => Nat.sub_le_sub_right ht _)

theorem large_exclude {H δ : ℕ} (hN : I.card≤262144)
    (hδ₁ : 55≤δ) (hδ₂ : δ≤173)
    (hres : ∀ D B L n : ℕ, δ≤D → 2≤B → 1≤L → B-2≤D-δ → B≤D →
        bound δ D B L < 45000000000000000 →
      H*cells (D-δ) (B-2) (L-1)+132162*degrees (D-δ) (B-2) (L-1)+
      n*178305*(cells D B L-cells (D-δ) (B-2) (L-1))+
      (∑i∈I,toll (D-δ) (B-2) (L-1) (n-μ i)) ≤
      132162*degrees D B L + I.card*toll D B L n)
    (hR : δ^2*132162+(∑i∈I,Cubic.Grid.Arc.charge (μ i)) ≤ (2*δ-1)*H) (hH : δ*132162≤H) : False := by
  obtain ⟨L,u,hd,hb,hl,hw,hbd,hm,hu,h₁,h₂,hcost⟩ := certificate hδ₁ hδ₂
  have hc := hres 530 182 L 351 hd hb hl hw hbd hm
  apply contradiction_of_cost hN hR hH _ hc hcost
  have hmin := contact_min _ _ _ _ (351-1) u hw hu h₁ h₂
  have hi := Finset.sum_le_sum (s:=I) fun i _ => hmin (μ i-1)
  rw [sum_const,smul_eq_mul] at hi
  refine hi.trans ?_
  unfold toll Cubic.Grid.Arc.charge
  simp only [contact,sum_add_distrib,← Finset.mul_sum,mul_assoc]
  gcongr with i hi'
  exact price_mono hw (by omega)

end
end Aster71.Plane.Cramer.Circle
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Finset Cramer
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433] {F : Poly k}
  {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
theorem Scene.short (h : Scene Γ g S T I site value F) : weightedTotalDegree total F≤54 := by
  by_contra! he
  obtain ⟨μ,hμ,hres⟩ := h.costs
  have hR := (circle_resultant h.prime h.velocity h.sites μ (fun i _ => (hμ i).1) 132162).1
  rw [add_comm] at hR
  refine Circle.large_exclude h.size he h.total_bounds.2 ?_ hR (by rw [mul_comm]; exact min_altitude ..)
  intro D B L n hd hb hl hu hv hm
  have hs := hres D B L (n*178305) n (fun _=> n) (fun _ _ => le_rfl) hd hb hl hu hv
    (hm.trans_le h.count) (by
    intro z hz
    simp only [sum_const,smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (h.hits z hz))
  simpa only [sum_const,smul_eq_mul] using hs

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer.Circle
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
end Aster71.Plane.Cramer.Circle
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Finset Cramer
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433] {F : Poly k}
  {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1750000
set_option maxRecDepth 20000
theorem Scene.sieve {δ : ℕ} (h : Scene Γ g S T I site value F)
    (he : weightedTotalDegree total F=δ) :
    ∃ μ : α → ℕ, Sieve.Data Γ g S T I site value F δ 2 132162 μ ∧
      ∀ i∈I,μ i≤56 := by
  obtain ⟨μ,hμ,_⟩ := h.costs
  have hr := (circle_resultant h.prime h.velocity h.sites μ (fun i _ => (hμ i).1) 132162).2
  exact ⟨μ,⟨h.prime.ne_zero,he,h.velocity,h.first,h.second,
    fun i _ => (hμ i).1,fun i _ => (hμ i).2,h.sites,h.degrees,h.equation⟩,
    fun i hi => le_trans (hr i hi) (Nat.add_le_add_right h.short 2)⟩

theorem Scene.sieveCuts {δ D B L : ℕ} (h : Scene Γ g S T I site value F)
    (he : weightedTotalDegree total F=δ) (hc : bound δ D B L < 45000000000000000) :
    Sieve.Cuts Γ g S T F D B L := by
  obtain ⟨μ,hd,_⟩ := h.sieve he
  intro G hG hv
  exact narrow_force h.size h.marks h.sites h.inj h.degrees δ D B L
    (he ▸ le_trans (by decide : 1≤2) h.total_bounds.1) h.prime
    (Circle.four_bound hd.size) (Circle.four_bound hG) h.equation h.smooth hv (hc.trans_le h.count)

theorem Scene.near (h : Scene Γ g S T I site value F) : weightedTotalDegree total F≤16 := by
  by_contra! he
  obtain ⟨D,B,L,n,c,p,hd,hb,hl,h₁,h₂,hc,hpay⟩ := Circle.pole_certificate he h.short
  obtain ⟨μ,hdata,hμ⟩ := h.sieve rfl
  exact hpay.exclude h.size (by rw [mul_comm]; exact min_altitude ..) hμ
    (hdata.sieve ⟨hd,hb,hl,h₁,h₂⟩ (h.sieveCuts rfl hc) h.hits n c)

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical
variable {D m n L p q t r j b h c : ℕ}
section
variable {k ι κ : Type} [Field k] [CharP k 2130706433]
    {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
    {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
    {δ e β N A : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
theorem Data.balance (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D (2*m) L) (he : 2*m-e=2*t)
    (hc : Cuts Γ g S F (D+p) (2*m) L)
    (hit : ∀ z∈Γ, A≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hμ : ∀ i∈I, μ i ≤ n)
    (hp : D+2*m≤p) (hn : n+m≤D+1) (hn' : n+t≤D-δ+1) :
    12*(altitude N F:ℤ)*num (D-δ) t (L-β) + (N:ℤ)*cost (D-δ) t (L-β) +
    12*(n:ℤ)*A*(num D m L-num (D-δ) t (L-β)) +
    (∑i∈I, toll12 (D-δ) t (L-β) (n-μ i)) ≤
      (N:ℤ)*cost D m L + (I.card:ℤ)*toll12 D m L n := by
  have hh := h.account w he hc hit hμ
  have hd : 2*t≤D-δ := he ▸ w.inner
  have hd' : 2*m≤D := w.outer
  have hu :
      (∑i∈I, toll12 (D-δ) t (L-β) (n-μ i)) =
      12*(∑i∈I,paid (D-δ) t (L-β) (n-μ i) p) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [paid_eq hd (by omega : D-δ+2*t≤p) (by omega : n-μ i+t≤D-δ+1)]
  rw [←num_eq hd,←num_eq hd',←cost_eq hd,←cost_eq hd',←paid_eq hd' hp hn,hu]
  linear_combination 12*hh

theorem Data.height_floor (h : Data Γ g S I site value F δ e β N μ) :
    δ*N ≤ altitude N F := by
  obtain ⟨u,hu,he⟩ := F.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr h.ne)
    (Finsupp.weight total)
  change MvPolynomial.weightedTotalDegree total F=_ at he
  rw [h.weight,total_eq] at he
  rw [he,mul_comm]
  exact le_trans (Nat.le_add_left _ _) (le_sup
    (f:=fun u => (F.coeff u).natDegree + N*(u 0+u 1+u 2)) hu)

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
def floorCost (β : ℕ) : ℤ := ((↑(825-β:ℕ):ℤ)+1)*242068680
def innerFee (u : ℕ) : ℤ :=
  let v : ℤ := ↑(93-u:ℕ)
  6*(79+1:ℤ)^2*(v*(v+1)-2*v*79+79*(2*79+1))-2*payStrip (93-u+2*79-171) (79+1)
private theorem lower_test : ∀ u:Fin 35, (242068680:ℤ) ≤ innerFee u.val := by
  decide +kernel

theorem lower_bill (β u : ℕ) (hu : u≤34) :
    floorCost β ≤ toll12 171 79 (825-β) (93-u) := by
  unfold floorCost toll12
  exact mul_le_mul_of_nonneg_left (lower_test ⟨u,by omega⟩) (by omega)

def Ready (d β : ℕ) : Prop :=
  0 ≤ num 171 79 (825-β) ∧
  0 ≤ toll12 (171+d) 80 825 93 - floorCost β ∧
  132162*cost (171+d) 80 825 +
    262144*(toll12 (171+d) 80 825 93 - floorCost β) <
    12*(d:ℤ)*132162*num 171 79 (825-β) + 132162*cost 171 79 (825-β) +
    12*93*178305*(num (171+d) 80 825 - num 171 79 (825-β))
instance (d β : ℕ) : Decidable (Ready d β) := by unfold Ready; infer_instance

private theorem ready_test : ∀ d:Fin 19,∀ β:Fin 3, Ready (14+d.val) β.val := by
  decide +kernel

theorem ready (d β : ℕ) (hd : 14≤d) (hd' : d≤32) (hb : β≤2) : Ready d β := by
  have h := ready_test ⟨d-14,by omega⟩ ⟨β,by omega⟩
  simpa only [Nat.add_sub_of_le hd] using h

end
section
variable {k ι κ : Type} [Field k] [CharP k 2130706433]
    {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
    {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
    {δ e β N A : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
private theorem shortage {D H f : ℕ} {b c v g a t : ℤ}
    (hb : 0≤b) (hl : 0≤v-g) (hd : D*132162≤H) (hf : f≤262144)
    (hs : (f:ℤ)*g≤t)
    (ha : 12*(H:ℤ)*b+132162*c+a+t ≤ (f:ℤ)*v)
    (hr : 262144*(v-g)<12*(D:ℤ)*132162*b+132162*c+a) : False := by
  have h₁ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℤ)).mpr hd) hb
  have h₂ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℤ)).mpr hf) hl
  push_cast at h₁ h₂
  have h₃ : 262144*(v-g) < 262144*(v-g) := by
    linear_combination hr+ha+12*h₁+h₂+hs
  exact lt_irrefl _ h₃

theorem Data.thirteen (h : Data Γ g S I site value F δ 2 β 132162 μ)
    (hd : δ≤32) (hb : β≤2) (hsize : I.card≤262144)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hu : ∀ i, μ i≤δ+2) (hc : Cuts Γ g S F (171+δ+365) 160 825) : δ≤13 := by
  by_contra! hl
  obtain ⟨h₁,h₂,h₃⟩ := ready δ β hl hd hb
  have hw : Room δ 2 β (171+δ) (2*80) 825 := by
    constructor <;> omega
  have hh := h.balance hw (by decide : 2*80-2=2*79) (p:=365) hc hit
    (fun i _ => show μ i≤93 by have := hu i;omega)
    (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hh
  have hs : (I.card:ℤ)*floorCost β ≤ ∑ i∈I,toll12 171 79 (825-β) (93-μ i) := by
    have hh' := Finset.sum_le_sum (s:=I) (fun i _ => lower_bill β (μ i) (by have := hu i;omega))
    rwa [sum_const,nsmul_eq_mul] at hh'
  apply shortage (a:=12*93*178305*(num (171+δ) 80 825-num 171 79 (825-β))-
      132162*cost (171+δ) 80 825) (c:=cost 171 79 (825-β))
      h₁ h₂ h.height_floor hsize hs
  · push_cast at hh
    linear_combination hh
  · linear_combination h₃

end
end Aster71.Plane.Jet.Sieve
end
noncomputable section
namespace Aster71.Plane.Jet
section
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical
variable {D m n L p q t r j b h c : ℕ}
open MvPolynomial Sieve
variable {k ι κ : Type} [Field k] [CharP k 2130706433]
    {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
    {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
    {P Q G:Poly k} {T:ι→k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
theorem Projected.thirteen (z : Projected Γ g S T F P Q G h b)
    (hv : Force Γ g S T h) (hi : Set.InjOn site ↑I) (hd : h≤16) (hb : b≤2)
    (hsize : I.card≤262144) (hl:∀z∈Γ,(g z).natDegree≤132162)
    (hit : ∀z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (he : weightedTotalDegree heat G=2) :
    weightedTotalDegree total G ≤ 13 := by
  obtain ⟨d,e,β,μ,ha,hc,hu,h₁,_,_,h₂⟩ := z.data (value:=value) hv hi hl
  rw [ha.velocity] at he
  subst e
  rw [ha.weight]
  apply ha.thirteen (by omega) h₂ hsize (fun x hx => hit x (mem_filter.mp hx).1) hu
  apply hc
  unfold Allow
  have h' : h*(160 + 160/2*(2-2) + b)≤16*162 :=
    Nat.mul_le_mul hd (by omega)
  rw [Nat.mul_assoc 3 h]
  omega

end
section
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433] {F:Poly k}
  {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
theorem conic_thirteen (h:Scene Γ g S T I site value F) (hc:Shape F) :
    ∃P Q G:Poly k,Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2 ∧
      weightedTotalDegree heat G=2 ∧ weightedTotalDegree total G≤13 := by
  obtain ⟨P,Q,G,p,he⟩:=conic_project h hc
  exact ⟨P,Q,G,p,he,
    p.thirteen (force_of_scene h) h.sites h.near Dp h.size h.degrees h.hits he⟩

end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.EulerFive
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
def Size (j a b c : ℕ) (P : Four k) : Prop :=
  degreeOf 0 P ≤ a ∧ degreeOf 1 P ≤ a ∧ degreeOf 2 P ≤ b ∧ j * degreeOf 3 P ≤ c

variable {j a b c d e f : ℕ} {P Q : Four k}

theorem Size.up (h : Size j a b c P) (ha : a≤d) (hb : b≤e) (hc : c≤f) :
    Size j d e f P :=
  ⟨h.1.trans ha,h.2.1.trans ha,h.2.2.1.trans hb,h.2.2.2.trans hc⟩

theorem Size.mul (h : Size j a b c P) (g : Size j d e f Q) :
    Size j (a+d) (b+e) (c+f) (P*Q) := by
  refine ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add h.1 g.1),
    (degreeOf_mul_le ..).trans (Nat.add_le_add h.2.1 g.2.1),
    (degreeOf_mul_le ..).trans (Nat.add_le_add h.2.2.1 g.2.2.1),
    (Nat.mul_le_mul_left _ (degreeOf_mul_le ..)).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add h.2.2.2 g.2.2.2

theorem Size.add (h : Size j a b c P) (g : Size j a b c Q) : Size j a b c (P+Q) := by
  refine ⟨(degreeOf_add_le ..).trans (max_le h.1 g.1),
    (degreeOf_add_le ..).trans (max_le h.2.1 g.2.1),
    (degreeOf_add_le ..).trans (max_le h.2.2.1 g.2.2.1),
    (Nat.mul_le_mul_left _ (degreeOf_add_le ..)).trans ?_⟩
  rcases le_total (degreeOf 3 P) (degreeOf 3 Q) with hh|hh
  · rw [max_eq_right hh]; exact g.2.2.2
  rw [max_eq_left hh]; exact h.2.2.2

theorem Size.scale (h : Size j a b c P) (x:k) : Size j a b c (C x*P) :=
  ⟨(degreeOf_C_mul_le ..).trans h.1,(degreeOf_C_mul_le ..).trans h.2.1,
    (degreeOf_C_mul_le ..).trans h.2.2.1,
    (Nat.mul_le_mul_left _ (degreeOf_C_mul_le ..)).trans h.2.2.2⟩

theorem Size.pow (h : Size j a b 0 P) (r:ℕ) : Size j (a*r) (b*r) 0 (P^r) := by
  induction r with
  | zero => simp [Size]
  | succ n ih => rw [pow_succ,mul_add,mul_add,mul_one,mul_one]; exact ih.mul h

structure Sheet (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 4 → k
  j : ℕ
  vary : Bool
  L : ℕ → Four k
  dims : ∀i, Size j 1 1 0 (L i)
  init : ∀z∈labels, x z 2 ≠ 0
  live : ∀z∈labels, ∀i : ℕ, 1 ≤ i → i≤132162 → eval (x z) (L i) ≠ 0

def weight (a:ℕ→ℕ) := ∑ i ∈ Icc 1 132162, a i

theorem weight_add (a b:ℕ→ℕ) : weight (a+b) = weight a + weight b := by
  simp only [weight,Pi.add_apply,Finset.sum_add_distrib]

namespace Sheet
variable (t:Sheet ι k)
def den (q:ℕ) (a:ℕ→ℕ) : Four k :=
  «X» 2 ^ (2*q) * ∏ i ∈ Icc 1 132162, t.L i ^ a i

theorem den_mul (q r : ℕ) (a b:ℕ→ℕ) :
    t.den (q+r) (a+b) = t.den q a * t.den r b := by
  simp only [den,Pi.add_apply,mul_add,pow_add,Finset.prod_mul_distrib]
  ring

theorem den_size (q:ℕ) (a:ℕ→ℕ) :
    Size t.j (weight a) (2*q+weight a) 0 (t.den q a) := by
  have aux (s:Finset ℕ) : Size t.j (∑ i∈s,a i) (∑ i∈s,a i) 0 (∏ i∈s, t.L i ^ a i) := by
    induction s using Finset.induction_on with
    | empty => simp [Size]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      have e := (t.dims i).pow (a i)
      rw [one_mul] at e
      exact e.mul ih
  have h : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
  have e := h.pow (2*q)
  rw [zero_mul,one_mul] at e
  simpa only [Nat.zero_add,den,weight] using e.mul (aux (Icc 1 132162))

theorem den_live {z : ι} (hz:z∈t.labels) (q:ℕ) (a:ℕ→ℕ) :
    eval (t.x z) (t.den q a) ≠ 0 := by
  rw [den,map_mul,map_pow,eval_X,map_prod]
  refine mul_ne_zero (pow_ne_zero _ (t.init z hz)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i hi
  rw [map_pow]
  exact pow_ne_zero _ (t.live z hz i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

def Can (q m:ℕ) (a:ℕ→ℕ) (F:ι→k) : Prop :=
  ∃ P:Four k, Size t.j (weight a) (2*q+weight a+2*m) m P ∧
    ∀z∈t.labels, eval (t.x z) P = eval (t.x z) (t.den q a) * F z

theorem const (q m:ℕ) (a:ℕ→ℕ) (x:k) : t.Can q m a (fun _=>x) := by
  refine ⟨C x*t.den q a, ((t.den_size q a).scale _).up le_rfl (by omega) (by omega), ?_⟩
  intro z hz
  rw [map_mul,eval_C,mul_comm]

theorem zero (q m:ℕ) (a:ℕ→ℕ) : t.Can q m a (fun _=>0) := t.const q m a 0

variable {t} {F G:ι→k} {q r m n:ℕ} {a b:ℕ→ℕ}

theorem Can.like (h:t.Can q m a F) (he:∀z∈t.labels,G z=F z) : t.Can q m a G := by
  obtain ⟨P,hP,hv⟩ := h
  exact ⟨P,hP,fun z hz => by rw [he z hz,hv z hz]⟩

theorem Can.mul (h:t.Can q m a F) (g:t.Can r n b G) :
    t.Can (q+r) (m+n) (a+b) (fun z => F z*G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P*Q,(hP.mul hQ).up (weight_add a b).ge ?_ le_rfl,?_⟩
  · rw [weight_add];omega
  intro z hz
  rw [map_mul,den_mul,map_mul,hv z hz,hw z hz]
  ring

theorem Can.raise (h:t.Can q m a F) (hq:q≤r) (hm:m≤n) (ha:a≤b) : t.Can r n b F := by
  have he := h.mul (t.const (r-q) (n-m) (b-a) 1)
  have e:a+(b-a)=b := by funext i;exact Nat.add_sub_of_le (ha i)
  simpa only [Nat.add_sub_of_le hq,Nat.add_sub_of_le hm,e,mul_one] using he

theorem Can.scale (h:t.Can q m a F) (x:k) : t.Can q m a (fun z => F z*x) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨C x*P,hP.scale _,?_⟩
  intro z hz
  rw [map_mul,eval_C,hv z hz];ring

theorem Can.add (h:t.Can q m a F) (g:t.Can q m a G) : t.Can q m a (fun z => F z+G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  exact ⟨P+Q,hP.add hQ,fun z hz => by rw [map_add,hv z hz,hw z hz,mul_add]⟩

theorem can_sum {α:Type} {s:Finset α} {F:α→ι→k}
    (h:∀i∈s,t.Can q m a (F i)) : t.Can q m a (fun z => ∑ i∈s,F i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero q m a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Sheet

end
section
def tip (j:ℕ) : ℕ→ℕ := fun i => if i=j then 1 else 0

theorem tip_weight {j:ℕ} (hj:1 ≤ j) (hj':j ≤ 132162) : weight (tip j) = 1 := by
  simp [weight,tip, Finset.mem_Icc,hj,hj']

namespace Sheet
variable (t:Sheet ι k)
def fuel (cut q n:ℕ) : ℕ→ℕ :=
  if t.vary then fun i => if i ≤ cut then n/i else 0 else fun i => if i=1 then q else 0

def pos (n:ℕ) := if t.vary then n else 1

def divAt (n:ℕ) : Four k := «X» 2 ^ 2 * t.L (t.pos n)

theorem pos_ok {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : 1 ≤ t.pos n ∧ t.pos n ≤ 132162 := by
  unfold pos; split <;> omega

theorem divAt_live {n:ℕ} {z:ι} (hz:z∈t.labels) (hn:1 ≤ n) (hn':n ≤ 132162) :
    eval (t.x z) (t.divAt n) ≠ 0 := by
  rw [divAt,map_mul,map_pow,eval_X]
  have hp := t.pos_ok hn hn'
  exact mul_ne_zero (pow_ne_zero _ (t.init z hz)) (t.live z hz _ hp.1 hp.2)

theorem den_tip {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : t.den 1 (tip (t.pos n))=t.divAt n := by
  have hp := t.pos_ok hn hn'
  unfold den divAt
  rw [Finset.prod_eq_single_of_mem (t.pos n) (mem_Icc.mpr hp)]
  · simp [tip]
  intro i _ hi
  simp [tip,hi]

theorem fuel_mono {c d q r m n:ℕ} (hc:c ≤ d) (hq:q ≤ r) (hm:m ≤ n) :
    t.fuel c q m  ≤  t.fuel d r n := by
  intro i
  unfold fuel
  split <;> dsimp only
  · split <;> split
    · exact Nat.div_le_div_right hm
    all_goals first | exact Nat.zero_le _ | omega
  split <;> omega

theorem fuel_combine (c q r m n:ℕ) :
    t.fuel c q m + t.fuel c r n  ≤  t.fuel c (q+r) (m+n) := by
  intro i
  rw [Pi.add_apply]
  unfold fuel
  split <;> dsimp only
  · split
    · by_cases hi:i=0
      · simp [hi]
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi)).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self m i) (Nat.div_mul_le_self n i)
    omega
  split <;> omega

theorem fuel_next {q m n:ℕ} (hn:1 ≤ n) (hm:m ≤ n) :
    t.fuel (n-1) q m + tip (t.pos n)  ≤  t.fuel n (q+1) n := by
  intro i
  rw [Pi.add_apply]
  unfold fuel pos tip
  split <;> dsimp only
  · by_cases hi:i=n
    · subst i
      rw [if_neg (by omega : ¬ n ≤ n-1), if_pos rfl, if_pos le_rfl, Nat.div_self (by omega)]
    rw [if_neg hi,add_zero]
    split <;> split
    · exact Nat.div_le_div_right hm
    all_goals omega
  split <;> omega

variable {t} {n q m v : ℕ} {F : ι→k} {P : Four k}

theorem Can.tap (h:t.Can q m (t.fuel (n-1) q m) F) (hm:m ≤ n)
    (hn:1 ≤ n) (hn':n ≤ 132162) (hP:Size t.j 1 v 0 P) (hv:v+2*m ≤ 3+2*n) :
    t.Can (q+1) n (t.fuel n (q+1) n)
      (fun z => eval (t.x z) P * F z / eval (t.x z) (t.divAt n)) := by
  refine Can.raise (a:=t.fuel (n-1) q m + tip (t.pos n)) ?_ le_rfl le_rfl (t.fuel_next hn hm)
  obtain ⟨Q,hQ,hval⟩ := h
  have hp := t.pos_ok hn hn'
  refine ⟨Q*P,?_,?_⟩
  · rw [weight_add,tip_weight hp.1 hp.2]
    exact (hQ.mul hP).up le_rfl (by omega) (by omega)
  intro z hz
  rw [map_mul,hval z hz,den_mul,den_tip _ hn hn',map_mul,
    mul_assoc _ (eval (t.x z) (t.divAt n)) _,mul_div_cancel₀ _ (t.divAt_live hz hn hn')]
  ring
end Sheet

end
section
namespace Sheet

structure Series (t:Sheet ι k) (c r a:ℕ) (F:ι→Polynomial k) : Prop where
  ok : a ≤ r
  low : ∀n<r, ∀z∈t.labels, (F z).coeff n = 0
  fits : ∀n<r+c,t.Can (2*n-r-a) (n-a) (t.fuel c (2*n-r-a) (n-a)) (fun z => (F z).coeff n)

variable {t:Sheet ι k} {a b c r s:ℕ} {F G : ι→Polynomial k}

theorem Series.theta (h : t.Series c r a F) :
    t.Series c r a (fun z => Aster71.Plane.QuadTaylor.Euler.theta (F z)) := by
  refine ⟨h.ok,?_,?_⟩
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : t.Series c r a F) (g : t.Series c s b G) :
    t.Series c (r+s) (a+b) (fun z => F z * G z) := by
  refine ⟨Nat.add_le_add h.ok g.ok,?_,?_⟩
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    rw [g.low _ (by omega : u.2<s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (t.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (t.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hr := h.ok
  have hs := g.ok
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  exact hp.raise (by omega) (by omega)
    ((t.fuel_combine c _ _ _ _).trans (t.fuel_mono le_rfl (by omega) (by omega)))

theorem X_series (t : Sheet ι k) (c : ℕ) : t.Series c 1 1 (fun _ => Polynomial.X) := by
  refine ⟨le_rfl,?_,?_⟩
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n ≤ 0)]
    simp
  intro n hn
  exact t.const _ _ _ ((Polynomial.X:Polynomial k).coeff n)

theorem Series.pow (h : t.Series c 1 a F) (m : ℕ) :
    t.Series c m (m*a) (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero,zero_mul]
    exact ⟨le_rfl,fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      t.const _ _ _ ((1:Polynomial k).coeff n)⟩
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using ih.prod h

theorem Series.term (h : t.Series c 1 0 F) (u v w : ℕ) :
    t.Series c (u+v+w) u (fun z => product u v w (F z)) := by
  simpa only [mul_one,mul_zero,add_zero,product,euler,Aster71.Plane.QuadTaylor.Euler.theta] using
    (((X_series t c).pow u |>.prod (h.pow v)).prod (h.theta.pow w))
end Sheet


end
end
section
open Generic (layer shift contribution window)
local notation "px" => Polynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem pick_out {P:Four k} {i j:ℕ} (h:(i,j)∉bounds P) : Aster71.Plane.QuadTaylor.Euler.Simple.pick P i j=0 := by
  apply Finset.sum_eq_zero
  intro m hm
  split
  · rename_i e
    exact (h (Finset.mem_image.mpr ⟨m,hm,Prod.ext e.1 e.2⟩)).elim
  rfl

theorem eval_layer {P:Four k} (h:degreeOf 1 P ≤ 5) (s t v:k) (b:ℕ) :
    eval ![s,t,v] (layer P 0 b) =
      ∑ y∈range 6, if b ≤ y then
        (y.choose b:k)*eval ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P 0 y)*v^(y-b) else 0 := by
  let L := range (degreeOf 0 P+1) ×ˢ range 6
  have hs : bounds P ⊆ L := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (monomial_le_degreeOf 0 hm)),
      mem_range.mpr (Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hm).trans h))⟩
  unfold layer
  rw [Finset.sum_subset hs (by
    intro u hu hn
    simp [pick_out hn])]
  rw [show L=_ from rfl,Finset.sum_product,Finset.sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp only [eq_self,true_and,map_sum,apply_ite (eval ![s,t,v]),map_zero,map_mul,
      eval_C,incl_eval,map_pow,eval_X]
    rfl
  intro i _ hi
  simp [hi]

theorem layer_out {P:Four k} (h:(0,1)∉window P) : layer P 0 1=0 := by
  have he : degreeOf 1 P=0 := by
    simp [window] at h
    omega
  apply Finset.sum_eq_zero
  rintro m hm
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  have hm := (monomial_le_degreeOf 1 hu).trans he.le
  simp [Nat.eq_zero_of_le_zero hm]

theorem linearized {g:Polynomial k} {s t:k} {D N:Four k}
    (he : px^132187 ∣ applyTo g s t D * theta g - applyTo g s t N)
    (n:ℕ) (hn:n ≤ 132162) :
    ((n:k)*eval ![s,t,g.coeff 0] (layer D 0 0) -
      eval ![s,t,g.coeff 0] (layer N 0 1)) * (Aster71.Plane.Cubic.Grid.Generic.shift g).coeff n =
    (∑ u∈(window N).erase (0,1), Generic.term N 0 0 n (Aster71.Plane.Cubic.Grid.Generic.shift g) ![s,t,g.coeff 0] u) -
      ∑ u∈(window D).erase (0,0), Generic.term D 0 1 n (Aster71.Plane.Cubic.Grid.Generic.shift g) ![s,t,g.coeff 0] u := by
  have hv : px^132187 ∣ applyTo g s t D * (px^0 * theta (Aster71.Plane.Cubic.Grid.Generic.shift g)^1) -
      applyTo g s t N * (px^0 * theta (Aster71.Plane.Cubic.Grid.Generic.shift g)^0) := by
    simpa only [pow_zero,one_mul,pow_one,mul_one,theta,Aster71.Plane.Cubic.Grid.Generic.shift,map_sub,Polynomial.derivative_C,
      sub_zero] using he
  have h := Polynomial.X_pow_dvd_iff.mp hv n (by omega)
  rw [Generic.expand_contribution,Generic.expand_contribution,Polynomial.coeff_sub,
    Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff,
    ←Finset.add_sum_erase _ _ (Generic.origin D)] at h
  have hd : (contribution D 0 1 (Aster71.Plane.Cubic.Grid.Generic.shift g) ![s,t,g.coeff 0] (0,0)).coeff n =
      (n:k) * eval ![s,t,g.coeff 0] (layer D 0 0) * (Aster71.Plane.Cubic.Grid.Generic.shift g).coeff n := by
    simp only [contribution,product,Nat.add_zero,pow_zero,pow_one,one_mul,Polynomial.coeff_C_mul]
    change _ * (theta (Aster71.Plane.Cubic.Grid.Generic.shift g)).coeff n = _
    rw [theta_coeff]
    ring
  have hn' : ∑ u∈window N, (contribution N 0 0 (Aster71.Plane.Cubic.Grid.Generic.shift g) ![s,t,g.coeff 0] u).coeff n =
      eval ![s,t,g.coeff 0] (layer N 0 1) * (Aster71.Plane.Cubic.Grid.Generic.shift g).coeff n +
        ∑ u∈(window N).erase (0,1), (contribution N 0 0 (Aster71.Plane.Cubic.Grid.Generic.shift g) ![s,t,g.coeff 0] u).coeff n := by
    by_cases hu:(0,1)∈window N
    · rw [←Finset.add_sum_erase _ _ hu]
      simp [contribution,product]
    rw [Finset.erase_eq_of_notMem hu,layer_out hu,map_zero (eval ![s,t,g.coeff 0]),zero_mul,zero_add]
  rw [hd,hn'] at h
  simp only [contribution,Polynomial.coeff_C_mul] at h
  simp only [Generic.term]
  rw [sub_mul,sub_eq_sub_iff_add_eq_add]
  exact (sub_eq_zero.mp h).trans (add_comm ..)

end
section
open Generic (layer window shift)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def lift3 (P:Tri k) : Four k := rename Fin.castSucc P

theorem eval_lift (P:Tri k) (s t v w:k) :
    eval ![s,t,v,w] (lift3 P) = eval ![s,t,v] P := by
  rw [lift3,eval_rename]
  congr 2
  ext i
  fin_cases i <;> rfl

theorem size_lift {Q:Tri k} {j a b:ℕ}
    (h0:degreeOf 0 Q ≤ a) (h1:degreeOf 1 Q ≤ a) (h2:degreeOf 2 Q ≤ b) :
    Size j a b 0 (lift3 Q) := by
  have e (i:Fin 3) : degreeOf (Fin.castSucc i) (lift3 Q)  ≤  degreeOf i Q :=
    (degreeOf_rename_of_injective (p:=Q) (Fin.castSucc_injective 3) i).le
  refine ⟨(e 0).trans h0,(e 1).trans h1,(e 2).trans h2,?_⟩
  suffices degreeOf 3 (lift3 Q)=0 by rw [this,Nat.mul_zero]
  clear e h0 h1 h2
  unfold lift3
  induction Q using MvPolynomial.induction_on with
  | C x => simp
  | add P Q ih jh =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [ih,jh];decide))
  | mul_X P i ih =>
    rw [map_mul,rename_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
      (by rw [ih,degreeOf_X_of_ne (by fin_cases i <;> decide)]))

theorem size_layer {P:Four k} {d j:ℕ} (hP:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy:degreeOf 1 P ≤ d) (a b:ℕ) :
    Size j 1 (d-b) 0 (lift3 (layer P a b)) := by
  obtain ⟨g,h,_⟩ := Generic.layer_box hP hy a b
  refine size_lift g h ?_
  unfold layer
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  split
  · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..)
      (degreeOf_pow_le ..)).trans ?_)
    have hb : m.2  ≤  d := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
      exact (monomial_le_degreeOf 1 ht).trans hy
    have he : degreeOf 2 (incl (Aster71.Plane.QuadTaylor.Euler.Simple.pick P m.1 m.2))=0 := incl_no _
    rw [he,degreeOf_X,if_pos rfl,mul_one]
    omega
  simp

namespace Sheet
variable {t:Sheet ι k} {n:ℕ} {f:ι→Polynomial k}
def x3 (t:Sheet ι k) (z:ι) : Fin 3→k := ![t.x z 0,t.x z 1,t.x z 2]

theorem charges {P:Four k} {d:ℕ} (hP:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy:degreeOf 1 P ≤ d)
    (hs:t.Series (n-1) 1 0 f) (hn:1 ≤ n) (hn':n ≤ 132162)
    {c:ℕ} {L:Finset (ℕ×ℕ)} (hc: (c=0 ∧ d ≤ 5) ∨ (c=1 ∧ d ≤ 3))
    (hu:∀u∈L,u.1≠0 ∨ u.2+c≠1) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z =>
      ∑ u∈L, Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n)) := by
  apply can_sum (F:=fun (u:ℕ×ℕ) z =>
    Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n))
  intro u hv
  have hx := hu u hv
  by_cases h0:u.1+u.2+c=0
  · apply (t.zero ..).like
    intro z _
    simp [Generic.term,product,show u.1=0 by omega,show u.2=0 by omega,
      show c=0 by omega,Polynomial.coeff_one,Nat.ne_of_gt hn]
  by_cases ht:u.1+u.2+c=1
  · have h1 : u.1=1 := by omega
    have hv : Size t.j 1 (d-u.2) 0 (lift3 (layer P u.1 u.2)) := size_layer hP hy _ _
    have hh := (t.const (2*n-2) (n-u.1) (t.fuel (n-1) (2*n-2) (n-u.1))
      (((Polynomial.X:Polynomial k)^u.1).coeff n))
    have ha := hh.tap (Nat.sub_le n u.1) hn hn' hv (by omega)
    rw [show 2*n-2+1=2*n-1 by omega] at ha
    apply ha.like
    intro z hz
    have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
      ext i;fin_cases i <;> rfl
    simp only [Generic.term,add_zero,x3,product,show u.2=0 by omega,show c=0 by omega,pow_zero,mul_one]
    conv_rhs => lhs;lhs;rw [he,eval_lift]
  have hh := (hs.term u.1 u.2 c).fits n (by omega)
  have hr := hh.raise (show _ ≤ 2*n-2 by omega) le_rfl
    (t.fuel_mono le_rfl (show _ ≤ 2*n-2 by omega) le_rfl)
  have ha := hr.tap (Nat.sub_le n u.1) hn hn' (size_layer hP hy u.1 u.2) (by omega)
  rw [show 2*n-2+1=2*n-1 by omega] at ha
  apply ha.like
  intro z hz
  have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
    ext i;fin_cases i <;> rfl
  simp only [Generic.term,add_zero,x3]
  conv_rhs => lhs;lhs;rw [he,eval_lift]

theorem solve (t:Sheet ι k) (f:ι→Polynomial k) (D N:Four k)
    (hD:Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN:Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hyD:degreeOf 1 D ≤ 3) (hyN:degreeOf 1 N ≤ 5)
    (hz:∀z∈t.labels,(f z).coeff 0=0)
    (hv:∀z∈t.labels, (f z).coeff t.j=t.x z 3)
    (σ:ℕ→k) (hj:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠t.j → σ i≠0)
    (he:∀z∈t.labels,∀ n:ℕ,1 ≤ n → n ≤ 132162 → n≠t.j →
      σ n*eval (t.x z) (t.divAt n) * (f z).coeff n =
      (∑ u∈(window N).erase (0,1), Generic.term N 0 0 n (f z) (t.x3 z) u) -
      ∑ u∈(window D).erase (0,0), Generic.term D 0 1 n (f z) (t.x3 z) u)
    (n:ℕ) (hn:n ≤ 132162) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z => (f z).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz' : n=0
    · subst n
      exact (t.zero ..).like hz
    have hp := Nat.pos_of_ne_zero hz'
    by_cases hj' : n=t.j
    · subst n
      refine ⟨t.den (2*t.j-1) (t.fuel t.j (2*t.j-1) t.j) * «X» 3,?_,?_⟩
      · have hx : Size t.j 0 0 t.j («X» 3 : Four k) := by simp [Size,degreeOf_X]
        exact ((t.den_size _ _).mul hx).up (by omega) (by omega) (by omega)
      intro z h
      rw [map_mul,eval_X,←hv z h]
    have hs : t.Series (n-1) 1 0 f := by
      refine ⟨Nat.zero_le _,?_,?_⟩
      · intro i hi
        rw [show i=0 by omega]
        exact hz
      intro i hi
      simp only [Nat.sub_zero]
      exact (ih i (by omega) (by omega)).raise le_rfl le_rfl (t.fuel_mono (by omega) le_rfl le_rfl)
    have h1 := charges hN hyN hs hp hn (c:=0) (L:=(window N).erase (0,1))
      (Or.inl ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! heq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    have h2 := charges hD hyD hs hp hn (c:=1) (L:=(window D).erase (0,0))
      (Or.inr ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! hq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    apply ((h1.add (h2.scale (-1))).scale (σ n)⁻¹).like
    intro z h
    rw [←Finset.sum_div,←Finset.sum_div,mul_neg_one,←sub_eq_add_neg,
      ←sub_div,←he z h n hp hn hj']
    have hm := t.divAt_live h hp hn
    have hne := hj n hp hn hj'
    field_simp
end Sheet

end
section
open Generic (layer shift)
section
open Arc Generic.Budget
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Sheet
variable (t:Sheet ι k)

def profile : Rect := if t.vary then ![7,7,10,1] else ![1,1,4,1]

theorem profile_pos : ∀i,0<t.profile i := by
  intro i
  unfold profile
  split <;> fin_cases i <;> decide

def ψ (z:ι) : Wide k →ₐ[k] k :=
  { toRingHom := eval (t.x z), commutes' := fun _ => eval_C _ }

theorem fuel_le (n:ℕ) : weight (t.fuel n (2*n-1) n)  ≤  if t.vary then 13*n else 2*n := by
  unfold fuel
  split
  · exact Arc.sum_le _ n (by
      intro j hj hk
      split
      · exact Nat.div_mul_le_self n j
      simp)
  simp only [weight]
  rw [Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp
  intro i _ hi
  simp [hi]

theorem room_fit {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    {P:Four k} {n:ℕ} (h:Size t.j (weight (t.fuel n (2*n-1) n))
      (2*(2*n-1)+weight (t.fuel n (2*n-1) n)+2*n+1) n P) :
    P∈(fast (stride k t.profile t.profile_pos J hj)).W (n+1) := by
  apply Arc.mem_room.mpr
  intro i
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hh := t.fuel_le n
  have he : degreeOf 3 P ≤ 2*(n+1)/J := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ htu).trans (h3.trans (by omega))
  unfold profile sizes
  by_cases hv:t.vary=true <;> fin_cases i <;>
    simp only [hv, if_true, Bool.false_eq_true, if_false] at hh ⊢ <;>
    norm_num at * <;> omega

theorem packet {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    (δ : ι→Polynomial k) (hv:∀ z∈t.labels,t.x z 2=(δ z).coeff 0)
    (h : ∀ i ≤ 132162, t.Can (2*i-1) i (t.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i)) :
    Covers (fast (stride k t.profile t.profile_pos J hj)) t.labels t.ψ δ := by
  intro n hn
  let q := 2*n-1
  let a := t.fuel n q n
  let W := (fast (stride k t.profile t.profile_pos J hj)).W (n+1)
  have fit (l:ℕ) (hl:l ≤ n) : ∃ P:Four k, P∈W ∧ ∀ z∈t.labels,
      eval (t.x z) P=eval (t.x z) (t.den q a)*(δ z).coeff l := by
    by_cases h0:l=0
    · subst l
      have hx : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
      refine ⟨t.den q a*«X» 2, t.room_fit hj htu ?_,?_⟩
      · exact ((t.den_size q a).mul hx).up (by unfold a q;omega)
          (by unfold a q;omega) (by omega)
      intro z h
      rw [map_mul,eval_X,hv z h]
    obtain ⟨P,hP,hvP⟩ := (h l (by omega)).raise (show 2*l-1 ≤ q by unfold q;omega) hl
      (t.fuel_mono hl (show 2*l-1≤q by unfold q;omega) hl)
    refine ⟨P,t.room_fit hj htu (hP.up le_rfl (Nat.le_succ _) le_rfl),?_⟩
    intro z hz'
    simpa only [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero h0,
      sub_zero] using hvP z hz'
  choose! P hP hval using fit
  refine ⟨t.den q a,P,t.room_fit hj htu ?_,hP,
    fun z hz' => ⟨t.den_live hz' _ _, fun l hl => hval l hl z hz'⟩⟩
  exact (t.den_size q a).up le_rfl (by unfold a q;omega) (by omega)
end Sheet

end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def quadRes (a b c e : PairPoly k) (j : ℕ) : PairPoly k :=
  (C (j:k)*e+b)^2 - C ((j:k)+2)*b*(C (j:k)*e+b) + C ((j:k)+2)^2*a*c

def tag : PairPoly k →+* Four k :=
  (rename (@Fin.castSucc 3)).toRingHom.comp (incl : PairPoly k →+* Tri k)

theorem tag_eval (P:PairPoly k) (s t v w:k) :
    eval ![s,t,v,w] (tag P) = eval ![s,t] P := by
  change eval _ (lift3 (incl P))=_
  rw [eval_lift,incl_eval]

theorem tag_inj : Function.Injective (tag (k:=k)) := by
  intro P Q e
  exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 2))
    ((MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)) e)

theorem tag_size {P:PairPoly k} (hP:∀i,degreeOf i P ≤ 1) (j:ℕ) : Size j 1 0 0 (tag P) := by
  exact size_lift
    ((degreeOf_rename_of_injective (p:=P) (Fin.castSucc_injective 2) 0).le.trans (hP 0))
    ((degreeOf_rename_of_injective (p:=P) (Fin.castSucc_injective 2) 1).le.trans (hP 1))
    (incl_no P).le

theorem tag_no (P:PairPoly k) : degreeOf 2 (tag P)=0 := by
  exact (degreeOf_rename_of_injective (p:=incl P) (Fin.castSucc_injective 3) 2).trans (incl_no _)

def quadratic (a b c : PairPoly k) : Four k := tag a + tag b * «X» 2 + tag c * «X» 2^2
def line (a b e : PairPoly k) (j:ℕ) : Four k :=
  C ((j:k)+2) * tag a + (C (j:k)*tag e+tag b)*«X» 2
def polar (a e : PairPoly k) : Four k := tag a + tag e * «X» 2
def affine (a b : PairPoly k) : Four k := tag a + tag b * «X» 2

theorem line_diff (a b e:PairPoly k) (i j:ℕ) :
    line a b e i = line a b e j + C ((i:k)-(j:k))*polar a e := by
  simp only [line,polar,map_sub,map_add]
  ring

theorem root_zero {g:Polynomial k} {s t:k} {D N:Four k}
    (he : Polynomial.X^132187 ∣ applyTo g s t D * theta g - applyTo g s t N) :
    eval ![s,t,g.coeff 0] (layer N 0 0) = 0 := by
  have hh := Polynomial.X_pow_dvd_iff.mp he 0 Dp
  rw [Polynomial.coeff_sub,Polynomial.mul_coeff_zero,theta_coeff,Nat.cast_zero,mul_zero,
    mul_zero,zero_sub,neg_eq_zero,Generic.regular] at hh
  exact hh

theorem edge_four {g:Polynomial k} {s t:k} {D N:Four k}
    {a b c e : PairPoly k} (w:k)
    (hD : degreeOf 1 D ≤ 3) (hN : degreeOf 1 N ≤ 5) (hz : g.coeff 0 ≠ 0)
    (he : Polynomial.X^132187 ∣ applyTo g s t D * theta g - applyTo g s t N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)+(if j=5 then c else 0)) :
    eval ![s,t,g.coeff 0,w] (quadratic a b c)=0 ∧
    ∀ n:ℕ, (n:k)*eval ![s,t,g.coeff 0] (layer D 0 0)-eval ![s,t,g.coeff 0] (layer N 0 1) =
      (g.coeff 0)^2*eval ![s,t,g.coeff 0,w] (line a b e n) := by
  have hh := root_zero he
  rw [eval_layer hN] at hh
  norm_num [Finset.sum_range_succ,hN0,Nat.choose] at hh
  have hroot : eval ![s,t] a + eval ![s,t] b * g.coeff 0 +
      eval ![s,t] c * (g.coeff 0)^2=0 := by
    apply (mul_eq_zero.mp (show (g.coeff 0)^3 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hz)
    convert hh using 1
    ring
  refine ⟨?_,fun n => ?_⟩
  · simpa [quadratic,tag_eval] using hroot
  rw [eval_layer (hD.trans Dp),eval_layer hN]
  norm_num [Finset.sum_range_succ,hN0,hD0,Nat.choose,line,tag_eval]
  linear_combination -5*(g.coeff 0)^2*hroot

theorem edge_five {g:Polynomial k} {s t:k} {D N:Four k}
    {a b : PairPoly k} (w:k)
    (hD : degreeOf 1 D ≤ 3) (hN : degreeOf 1 N ≤ 5) (hz : g.coeff 0 ≠ 0)
    (he : Polynomial.X^132187 ∣ applyTo g s t D * theta g - applyTo g s t N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0)) :
    eval ![s,t,g.coeff 0,w] (affine a b)=0 ∧
    ∀ n:ℕ, (n:k)*eval ![s,t,g.coeff 0] (layer D 0 0)-eval ![s,t,g.coeff 0] (layer N 0 1) =
      ((n:k)+1)*((g.coeff 0)^2*eval ![s,t,g.coeff 0,w] (tag a*«X» 2)) := by
  have hh := root_zero he
  rw [eval_layer hN] at hh
  norm_num [Finset.sum_range_succ,hN0,Nat.choose] at hh
  have hroot : eval ![s,t] a + eval ![s,t] b * g.coeff 0=0 := by
    apply (mul_eq_zero.mp (show (g.coeff 0)^4 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hz)
    convert hh using 1
    ring
  refine ⟨?_,fun n => ?_⟩
  · simpa [affine,tag_eval] using hroot
  rw [eval_layer (hD.trans Dp),eval_layer hN]
  norm_num [Finset.sum_range_succ,hN0,hD0,Nat.choose,tag_eval]
  linear_combination -5*(g.coeff 0)^3*hroot

end
end
section
open Arc (sizes Rect)
section
variable {a b c e : PairPoly k} {P Q : Four k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem x_size (j:ℕ) : Size j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]

theorem affine_size (ha:∀i, degreeOf i a ≤ 1) (hb:∀i, degreeOf i b ≤ 1) (j:ℕ) :
    Size j 1 1 0 (affine a b) :=
  ((tag_size ha j).up le_rfl Dp le_rfl).add ((tag_size hb j).mul (x_size j))

theorem quadratic_size (ha:∀i, degreeOf i a ≤ 1) (hb:∀i, degreeOf i b ≤ 1)
    (hc:∀i, degreeOf i c ≤ 1) :
    Size 1 1 2 0 (quadratic a b c) :=
  ((affine_size ha hb 1).up le_rfl Dp le_rfl).add
    ((tag_size hc 1).mul ((x_size 1).pow 2))

theorem line_size (ha:∀i, degreeOf i a ≤ 1) (hb:∀i, degreeOf i b ≤ 1)
    (he:∀i, degreeOf i e ≤ 1) (j n:ℕ) :
    Size j 1 1 0 (line a b e n) :=
  (((tag_size ha j).scale _).up le_rfl Dp le_rfl).add
    ((((tag_size he j).scale _).add (tag_size hb j)).mul (x_size j))

theorem Size.rect {n:ℕ} (h:Size 1 1 n 0 P) : sizes P  ≤  ![1,1,n,0] := by
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · simpa [sizes] using h.2.2.2

theorem degree_le {F G : Four k} (h:F∣G) (hg:G≠0) (i:Fin 4) :
    degreeOf i F  ≤  degreeOf i G := by
  obtain ⟨U,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact Nat.le_add_right ..

theorem fourth {n:ℕ} (h:Size 1 1 n 0 P) (hp:P≠0) : IsRelPrime P («X» 3) := by
  apply IsRelPrime.symm
  have pr:Prime («X» 3:Four k) := MvPolynomial.prime_X
  apply pr.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hh
  have hz := (degree_le hh hp 3).trans (h.rect 3)
  simp [degreeOf_X] at hz

theorem no_y (hp:degreeOf 2 P=0) (s t v w:k) :
    eval ![s,t,v,w] P = eval ![s,t,0,w] P := by
  refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
  · ext z; simp
  have he : i≠2 := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hi hp
  rw [eval_X,eval_X]
  fin_cases i <;> simp_all

theorem peel {r t:Rect} (hp:P≠0) (hq:Q≠0)
    (hP:sizes P ≤ r) (hQ:sizes Q ≤ t)
    (hd : ∀R:Four k,R∣P → R∣Q → degreeOf 2 R=0) :
    ∃ U V : Four k, U≠0 ∧ V≠0 ∧ IsRelPrime U V ∧ sizes U ≤ r ∧ sizes V ≤ t ∧
      ∀ s t v w:k, eval ![s,t,0,w] P≠0 → eval ![s,t,v,w] P=0 → eval ![s,t,v,w] Q=0 →
      eval ![s,t,v,w] U=0 ∧ eval ![s,t,v,w] V=0 := by
  letI : GCDMonoid (Four k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hU,hV,h₀⟩ := extract_gcd P Q
  let G := gcd P Q
  change P=G*U at hU
  change Q=G*V at hV
  have hg := hd G ⟨U,hU⟩ ⟨V,hV⟩
  refine ⟨U,V,right_ne_zero_of_mul (hU ▸ hp),right_ne_zero_of_mul (hV ▸ hq),
    gcd_isUnit_iff_isRelPrime.mp h₀,
    fun i => (degree_le (dvd_of_mul_left_eq G hU.symm) hp i).trans (hP i),
    fun i => (degree_le (dvd_of_mul_left_eq G hV.symm) hq i).trans (hQ i),?_⟩
  intro s t v w hx hy hz
  rw [hU,map_mul] at hx hy
  rw [hV,map_mul] at hz
  have e : eval ![s,t,v,w] G≠0 := (no_y hg s t v w).symm ▸ left_ne_zero_of_mul hx
  exact ⟨(mul_eq_zero.mp hy).resolve_left e,(mul_eq_zero.mp hz).resolve_left e⟩

end
section
variable {a b c e : PairPoly k} {s t v w:k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem affine_ne (h:eval ![s,t] a≠0) (b:PairPoly k) : affine a b≠0 := by
  intro hh
  apply h
  simpa [affine,tag_eval] using congrArg (eval ![s,t,0,0]) hh

theorem quad_ne (h:eval ![s,t] (if a=0 then b else a)≠0) (c:PairPoly k) :
    quadratic a b c≠0 := by
  split at h
  · next h0 =>
      rw [show quadratic a b c = affine b c * «X» 2 by simp [h0,quadratic,affine]; ring]
      exact mul_ne_zero (affine_ne h _) (X_ne_zero _)
  intro hh
  apply h
  simpa [quadratic,tag_eval] using congrArg (eval ![s,t,0,0]) hh

theorem tag_C (u:k) : tag (C u) = C u := by simp [tag,incl]

theorem eliminate (a b c e : PairPoly k) (j:ℕ) :
    tag (a * quadRes a b c e j) =
      (C (j:k)*tag e+tag b)^2 * quadratic a b c -
      (tag b*(C (j:k)*tag e+tag b)+tag c*((C (j:k)*tag e+tag b)*«X» 2-C ((j:k)+2)*tag a)) *
      line a b e j := by
  simp only [line,quadratic,quadRes,map_mul,map_add,map_sub,map_pow,tag_C]
  ring

theorem live_one {j:ℕ} (hx:eval ![s,t] (quadRes a b c e j) ≠ 0)
    (hy:eval ![s,t] (if a=0 then b else a)≠0) (hz:v≠0)
    (hf:eval ![s,t,v,w] (quadratic a b c)=0) :
    eval ![s,t,v,w] (line a b e j)≠0 := by
  intro hl
  apply hx
  split at hy
  · next ha =>
      have he : eval ![s,t] (C (j:k)*e+b)=0 := by
        apply (mul_eq_zero.mp (show eval ![s,t] (C (j:k)*e+b)*v = 0 by
          simpa [line,ha,tag_eval] using hl)).resolve_right hz
      simp at he; simp [quadRes,ha,he]
  have h := congrArg (eval ![s,t,v,w]) (eliminate a b c e j)
  rw [tag_eval,map_mul,map_sub,map_mul,hf,map_mul _ _ (line ..),hl,
    mul_zero,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hy

theorem plus_live [CharP k 2130706433] {j u:ℕ} (hj:j ≤ 132162) (hu:1 ≤ u) (hu':u ≤ 2) :
    (j:k)+(u:k)≠0 := by
  rw [←Nat.cast_add,Ne,CharP.cast_eq_zero_iff k 2130706433]
  intro hd
  have := Nat.le_of_dvd (by omega : 0<j+u) hd
  omega

theorem resonant_pair [CharP k 2130706433] {j:ℕ} (hj:j ≤ 132162)
    (ha:∀i,degreeOf i a ≤ 1) (hb:∀i,degreeOf i b ≤ 1)
    (hc:∀i,degreeOf i c ≤ 1) (he:∀i,degreeOf i e ≤ 1)
    (hr:quadRes a b c e j≠0)
    (hy:eval ![s,t] (if a=0 then b else a)≠0) :
    ∃ U V : Four k, U≠0 ∧ V≠0 ∧ IsRelPrime U V ∧ sizes U ≤ ![1,1,2,0] ∧ sizes V ≤ ![1,1,1,0] ∧
      ∀ s t v w:k, eval ![s,t] (if a=0 then b else a)≠0 → v≠0 →
        eval ![s,t,v,w] (quadratic a b c)=0 → eval ![s,t,v,w] (line a b e j)=0 →
        eval ![s,t,v,w] U=0 ∧ eval ![s,t,v,w] V=0 := by
  by_cases h0:a=0
  · subst a
    simp only [if_true] at hy ⊢
    let L := C (j:k)*e + b
    have hl : L≠0 := by intro hh; apply hr; rw [quadRes,show C (j:k)*e+b=0 from hh]; simp
    have hL : tag L≠0 := (map_ne_zero_iff _ tag_inj).mpr hl
    have hl' : Size 1 1 0 0 (tag L) := by
      unfold L
      rw [map_add,map_mul,tag_C]
      exact ((tag_size he 1).scale _).add (tag_size hb 1)
    have hh := peel (affine_ne hy c) hL ((affine_size hb hc 1).up le_rfl (by decide : 1 ≤ 2) le_rfl).rect
      (hl'.up le_rfl (by decide : 0 ≤ 1) le_rfl).rect
      (fun R _ h => Nat.eq_zero_of_le_zero ((degree_le h hL 2).trans (tag_no _).le))
    obtain ⟨U,V,hu,hv,huv,hU,hV,h⟩ := hh
    refine ⟨U,V,hu,hv,huv,hU,hV,fun s t v w hx hz hf hg => h s t v w ?_ ?_ ?_⟩
    · simpa [affine,tag_eval] using hx
    · apply (mul_eq_zero.mp (show eval ![s,t,v,w] (affine b c) * v = 0 from ?_)).resolve_right hz
      rw [show quadratic (0:PairPoly k) b c = affine b c * «X» 2 by simp [quadratic,affine];ring,
        map_mul,eval_X] at hf
      exact hf
    · apply (mul_eq_zero.mp (show eval ![s,t,v,w] (tag L) * v = 0 from ?_)).resolve_right hz
      simpa [line,tag_eval,L] using hg
  have hp := quad_ne hy c
  rw [if_neg h0] at hy
  have hq : line a b e j≠0 := by
    intro hh
    have hj' : (j:k)+2≠0 := by simpa using plus_live (k:=k) hj (u:=2) Dp Dp
    apply mul_ne_zero hj' hy
    simpa [line,tag_eval] using congrArg (eval ![s,t,0,0]) hh
  have hd : ∀R:Four k,R∣quadratic a b c → R∣line a b e j → degreeOf 2 R=0 := by
    intro R h₁ h₂
    have ht : tag (a*quadRes a b c e j)≠0 := (map_ne_zero_iff _ tag_inj).mpr (mul_ne_zero h0 hr)
    have h : R ∣ tag (a*quadRes a b c e j) := by
      rw [eliminate]
      exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
    exact Nat.eq_zero_of_le_zero ((degree_le h ht 2).trans (tag_no _).le)
  obtain ⟨U,V,hu,hv,huv,hU,hV,h⟩ := peel hp hq (quadratic_size ha hb hc).rect
    (line_size ha hb he 1 j).rect hd
  refine ⟨U,V,hu,hv,huv,hU,hV,fun s t v w hx _ => h s t v w ?_⟩
  simpa [h0,quadratic,tag_eval] using hx

end
end
section
open Generic (layer shift)
open Arc (sizes Rect mix amplify)
variable {α : Type} {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem subchart (h:Chart Γ δ I site value) {Ω:Finset ι} (hs:Ω⊆Γ) :
    Chart Ω δ I site value := by
  exact ⟨h.hN,fun z h' => h.hA z (hs h'),h.hs,h.hz,h.hi.mono hs,fun z h'=>h.hd z (hs h')⟩

theorem count (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (j J:ℕ) (hj:1 ≤ J) (hj':J ≤ 132162) (hc:J ≤ j)
    (w:ι→k) (hw:∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j=w z)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size j 1 1 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,w z] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠j → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 2*eval ![S z,T z,(δ z).coeff 0,w z] (L (if b then n else 1))))
    (F G:Four k) (r t:Rect) (hf:F≠0) (hg:G≠0)
    (hp:IsRelPrime F G) (hF:sizes F ≤ r) (hG:sizes G ≤ t)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,w z] F=0 ∧ eval ![S z,T z,(δ z).coeff 0,w z] G=0) :
    Γ.card*J^2  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,10,1] else ![1,1,4,1]) J) r t := by
  let u : Sheet ι k := ⟨Γ,fun z => ![S z,T z,(δ z).coeff 0,w z],j,b,L,hL,h0,hl⟩
  have hh : ∀i ≤ 132162, u.Can (2*i-1) i (u.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i) := by
    apply u.solve (fun z=>Aster71.Plane.Cubic.Grid.Generic.shift (δ z)) D N hd hn hD hN (fun z _ => Generic.shift_zero _) hw σ hs
    intro z hz n h1 h2 h3
    have ht := linearized (he z hz) n h2
    rw [hr z hz n] at ht
    rw [Sheet.divAt,map_mul, map_pow,eval_X]
    exact ht
  have hpack := u.packet hj hc δ (fun z _ => rfl) hh
  exact Arc.project_j u.profile u.profile_pos J hj hj' r t hf hg hp hF hG
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hpack (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)

theorem count_no (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size 132163 1 1 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,0] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠132163 → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 2*eval ![S z,T z,(δ z).coeff 0,0] (L (if b then n else 1))))
    (F:Four k) (d:ℕ) (hf:F≠0) (hF:Size 1 1 d 0 F)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] F=0) :
    Γ.card  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,10,1] else ![1,1,4,1]) 1)
      ![1,1,d,0] ![0,0,0,1] := by
  have hw : ∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff 132163=0 := by
    intro z hz
    have hd := h.hd z hz
    rw [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero (by decide : 132163≠0),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hs₃ : sizes («X» 3:Four k) ≤ ![0,0,0,1] := by
    intro i
    fin_cases i <;> simp [sizes,degreeOf_X]
  have hc := count h S T D N hd hn hD hN h0 he 132163 1 Dp Dp
    Dp (fun _=>0) hw b L hL hl σ hs hr F («X» 3) _ _ hf (X_ne_zero _) (fourth hF hf)
    hF.rect hs₃ (fun z hz=>⟨hv z hz,by simp⟩)
  rwa [one_pow,mul_one] at hc

end
end Aster71.Plane.Cubic.Grid.EulerFive
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι α : Type} [Field k] [CharP k 2130706433]
  {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
open EulerFive
open Generic (shift layer)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
theorem Chart.euler_five (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (a b : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0))
    (hy : ∀z∈Γ, eval ![S z,T z] a ≠ 0) :
    Γ.card  ≤  2*(2*194310)^2*9 := by
  by_cases hg:Γ.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hg
    have edge (z:ι) (hz:z∈Γ) :=
      edge_five 0 hD hN (h0 z hz) (he z hz) hD0 hN0
    have hh := count_no h S T D N hd hn hD hN h0 he false (fun _ => tag a*«X» 2)
      (fun _ => (tag_size ha 132163).mul (x_size _))
      (fun z hz i _ _ => by simp [tag_eval,hy z hz,h0 z hz])
      (fun i => (i:k)+1) (fun i _ hei _ => by
        simpa using plus_live (k:=k) hei (u:=1) Dp Dp)
      (fun z hz => (edge z hz).2)
      (affine a b) 1 (affine_ne (hy z₀ hz₀) b) (affine_size ha hb 1)
      (fun z hz => (edge z hz).1)
    exact hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hg]

theorem Chart.euler_quad_free (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)+(if j=5 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0)
    (hf:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 →
      eval ![S z,T z,(δ z).coeff 0,0] (line a b e i)≠0) :
    Γ.card  ≤  2*(2*194310)^2*238 := by
  by_cases hg:Γ.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hg
    have edge (z:ι) (hz:z∈Γ) (w:k) :=
      edge_four w hD hN (h0 z hz) (he z hz) hD0 hN0
    have hh := count_no h S T D N hd hn hD hN h0 he true (line a b e)
      (line_size ha hb he' 132163) hf (fun _=>1) (fun _ _ _ _ => one_ne_zero)
      (fun z hz n => by simpa using (edge z hz 0).2 n)
      (quadratic a b c) 2 (quad_ne (hy z₀ hz₀) c) (quadratic_size ha hb hc)
      (fun z hz => (edge z hz 0).1)
    exact hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hg]


end
section
theorem Chart.euler_quad_fixed (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)+(if j=5 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0)
    (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162)
    (hf:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] (line a b e j)=0) :
    Γ.card*j  ≤  2*(2*194310)^2*14 := by
  by_cases hg:Γ.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hg
    have edge (z:ι) (hz:z∈Γ) (w:k) :=
      edge_four w hD hN (h0 z hz) (he z hz) hD0 hN0
    let w := fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j
    have hval (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] (line a b e j)=0 := by
      simpa [line,tag_eval] using hf z hz
    have hp (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] (polar a e)≠0 := by
      intro hh
      apply live_one (hx z hz) (hy z hz) (h0 z hz) (edge z hz (w z)).1
      rw [line_diff _ _ _ 1 j,map_add,hval z hz,map_mul,hh,mul_zero,zero_add]
    have hs (i:ℕ) (_:1 ≤ i) (h2:i ≤ 132162) (hne:i≠j) : (i:k)-(j:k)≠0 := by
      exact sub_ne_zero.mpr (fun h=>hne (CharP.natCast_injOn_Iio k 2130706433
        (show i<2130706433 by omega) (show j<2130706433 by omega) h))
    obtain ⟨U,V,hu,hv,huv,hU,hV,hpair⟩ :=
      resonant_pair hj' ha hb hc he' (hR j hj hj') (hy z₀ hz₀)
    have hh := EulerFive.count h S T D N hd hn hD hN h0 he j j hj hj' le_rfl w (fun _ _=>rfl) false
      (fun _=>polar a e) (fun _=>affine_size ha he' j)
      (fun z hz _ _ _=>hp z hz) (fun n=>(n:k)-(j:k)) hs
      (fun z hz n=>by
        rw [(edge z hz (w z)).2 n,line_diff _ _ _ n j,
          map_add,hval z hz,map_mul,eval_C,zero_add]
        ring)
      U V _ _ hu hv huv hU hV
      (fun z hz=>hpair (S z) (T z) _ (w z) (hy z hz) (h0 z hz)
        (edge z hz (w z)).1 (hval z hz))
    have mx : Arc.mix (Arc.amplify ![1,1,4,1] j) ![1,1,2,0] ![1,1,1,0]=14*j := by
      simp [Arc.mix,Arc.amplify]
      ring
    apply Nat.le_of_mul_le_mul_right _ (show 0<j from hj)
    rw [mul_assoc,←sq,mul_assoc (2*(2*194310)^2),←mx]
    exact hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hg]


end
section
theorem Chart.euler_quad (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  3) (hN : degreeOf 1 N  ≤  5)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)+(if j=5 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0) :
    Γ.card  ≤  2*(2*194310)^2*420 := by
  let m (z:ι) (j:ℕ) := eval ![S z,T z,(δ z).coeff 0,0] (line a b e j)
  let free := Γ.filter fun z => ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
  let fixed (j:ℕ) := Γ.filter fun z => m z j=0
  have hfree : free.card  ≤  2*(2*194310)^2*238 := by
    have hs : free ⊆ Γ := filter_subset _ _
    exact Chart.euler_quad_free (subchart h hs) S T D N hd hn hD hN a b c e ha hb hc he'
      (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hD0 hN0 hR
      (fun z hz=>hx z (hs hz)) (fun z hz=>hy z (hs hz)) (fun _ hz=>(mem_filter.mp hz).2)
  have hfix (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162) :
      (fixed j).card*j  ≤  2*(2*194310)^2*14 := by
    have hs : fixed j ⊆ Γ := filter_subset _ _
    exact Chart.euler_quad_fixed (subchart h hs) S T D N hd hn hD hN a b c e ha hb hc he'
      (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hD0 hN0 hR
      (fun z hz=>hx z (hs hz)) (fun z hz=>hy z (hs hz)) j hj hj'
      (fun _ hz=>(mem_filter.mp hz).2)
  have hsum := Arc.sum_le (fun j=>(fixed j).card) _ hfix
  have hu : Γ ⊆ free ∪ (Icc 1 132162).biUnion fixed := by
    intro z hz
    by_cases hr : ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hr⟩)
    push Not at hr
    obtain ⟨j,hj,hj',hval⟩ := hr
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,mem_filter.mpr ⟨hz,hval⟩⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans
    ((Nat.add_le_add hfree (card_biUnion_le.trans hsum)).trans Dp))


end
end Aster71.Plane.Cubic.Grid
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
namespace Pent
private def fiveTags : Fin 2 → Fin 4 := ![2,3]

private theorem inj_fiveTags : Function.Injective fiveTags := by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [fiveTags]

private theorem read_fiveTags (p : k[X]) (s t : k) (P : PairPoly k) :
    applyTo p s t (MvPolynomial.rename fiveTags P) = C (ev ![s,t] P) := by
  have he : (applyTo p s t).comp (MvPolynomial.rename (R:=k) fiveTags).toRingHom =
      C.comp (ev ![s,t]) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [applyTo]
    · fin_cases i <;> simp [fiveTags,applyTo]
  exact DFunLike.congr_fun he P

theorem label_width [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    {d q:ℕ} (hd:1 ≤ d) (hA:degreeOf 1 A ≤ d) (hB:degreeOf 1 B ≤ d) (hΔ : Δ⊆Γ)
    {P : PairPoly k} (hp : P≠0) (hw : ∀i, degreeOf i P ≤ q)
    (he : ∀z∈Δ, ev ![S z,T z] P=0) : Δ.card  ≤  2*(2*194310)^2*(2*d*q) := by
  have hJ : MvPolynomial.rename fiveTags P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ inj_fiveTags)).mpr hp
  have h₁ : degreeOf 1 (MvPolynomial.rename fiveTags P)  ≤  0 := by
    by_contra! hn
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn.ne')
    fin_cases j <;>simp [fiveTags] at hj
  have h₂ : degreeOf 2 (MvPolynomial.rename fiveTags P)  ≤  q :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_fiveTags 0).trans_le (hw 0)
  have h₃ : degreeOf 3 (MvPolynomial.rename fiveTags P)  ≤  q :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_fiveTags 1).trans_le (hw 1)
  simpa using Cubic.Grid.Generic.mixed_transfer h.size
    (fun z hz => le_trans (by decide : 178304 ≤ 178305) (h.hits z (hΔ hz))) h.sites
    (h.inj.mono (fun _ hz => hΔ hz)) (fun z hz => h.degrees z (hΔ hz)) S T A B d
    hd h.num.2 h.den.2 (by omega) (by omega) (fun z hz => h.equation z (hΔ hz))
    (fun z hz => h.reg z (hΔ hz)) q 0 _ hJ h₁ h₂ h₃ (fun z hz => by
      rw [read_fiveTags,he z hz,map_zero])


theorem divide_face {m:ℕ} (h : Firm Γ g S T I site value A B)
    (hB:degreeOf 1 B<m) (ht : mc («X»-C ξ)^m ∣ tube ξ r (law A B)) :
    (∃ j:ℕ, Euler.Simple.pick (drift ξ r A) 0 j ≠0) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D ≤ degreeOf 1 B ∧
      ∀j,Euler.Simple.pick D 0 j=Euler.Simple.pick (drift ξ r B) 1 j := by
  have hb₀ (j : ℕ) : Euler.Simple.pick (drift ξ r B) 0 j=0 := by
    by_cases hj : j<m
    · exact (origin_coeffs ht).2.1 j hj
    exact pick_above 0 j ((drift_degree ..).trans_lt (by omega))
  obtain ⟨D,hD,hN,hdeg,hp⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.den.2) hb₀
  refine ⟨?_,D,hD,hN,(hdeg 1).trans (drift_degree ..),hp 0⟩
  by_contra! hzero
  obtain ⟨E,hE,_⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.num.2) hzero
  exact together h.reduced ⟨E,hE⟩ ⟨D,hD⟩

theorem layer_four (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 5) (hB:degreeOf 1 B ≤ 3)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) :
    let a := Euler.Simple.pick (drift ξ r A) 0 3
    let b := Euler.Simple.pick (drift ξ r A) 0 4
    let c := Euler.Simple.pick (drift ξ r A) 0 5
    let e := Euler.Simple.pick (drift ξ r B) 1 3
    (a≠0 ∨ b≠0 ∨ c≠0) ∧
    (∀j,Euler.Simple.pick (drift ξ r A) 0 j=(if j=3 then a else 0)+(if j=4 then b else 0)+(if j=5 then c else 0)) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D ≤ 3 ∧
      ∀j,Euler.Simple.pick D 0 j=(if j=2 then a else 0)+(if j=3 then e else 0) := by
  obtain ⟨⟨j,hj⟩,D,hD,hd,hdeg,hp⟩ := divide_face h (by omega) ht
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hn : degreeOf 1 (drift ξ r A) ≤ 5 := (drift_degree ..).trans hA
  have hv : degreeOf 1 (drift ξ r B) ≤ 3 := (drift_degree ..).trans hB
  refine ⟨?_,?_,D,hD,hd,hdeg.trans hB,?_⟩
  · have h1 : 3 ≤ j := by by_contra! hx;exact hj (ha _ (by omega))
    have h2 : j ≤ 5 := by by_contra! hx;exact hj (pick_above 0 j (by omega))
    interval_cases j <;> tauto
  · intro i
    by_cases hm : i<3
    · rw [ha _ (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    by_cases hi : 5 < i
    · rw [pick_above 0 i (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    have : i ≤ 5 := by omega
    have : 3 ≤ i := by omega
    interval_cases i <;> simp
  · intro i
    rw [hp]
    by_cases hi : 3 < i
    · rw [pick_above 1 i (by omega)]
      simp [show i≠2 by omega,show i≠3 by omega]
    by_cases hl : i<2
    · rw [he i (by omega),ha _ (by omega)]
      simp [show i≠2 by omega,show i≠3 by omega]
    have : i ≤ 3 := by omega
    have : 2 ≤ i := by omega
    interval_cases i <;> simp [he 2 Dp]
end Pent

end
section
namespace Pent

theorem layer_five (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 5) (hB:degreeOf 1 B ≤ 3)
    (ht : mc («X»-C ξ)^5 ∣ tube ξ r (law A B)) :
    let a := Euler.Simple.pick (drift ξ r A) 0 4
    let b := Euler.Simple.pick (drift ξ r A) 0 5
    (a≠0 ∨ b≠0) ∧
    (∀j,Euler.Simple.pick (drift ξ r A) 0 j=(if j=4 then a else 0)+(if j=5 then b else 0)) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D ≤ 3 ∧
      ∀j,Euler.Simple.pick D 0 j=(if j=3 then a else 0) := by
  obtain ⟨⟨j,hj⟩,D,hD,hd,hdeg,hp⟩ := divide_face h (by omega) ht
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hn : degreeOf 1 (drift ξ r A) ≤ 5 := (drift_degree ..).trans hA
  have hv : degreeOf 1 (drift ξ r B) ≤ 3 := (drift_degree ..).trans hB
  refine ⟨?_,?_,D,hD,hd,hdeg.trans hB,?_⟩
  · have h1 : 4 ≤ j := by by_contra! hx;exact hj (ha _ (by omega))
    have h2 : j ≤ 5 := by by_contra! hx;exact hj (pick_above 0 j (by omega))
    interval_cases j <;> tauto
  · intro i
    by_cases hm : i<4
    · rw [ha _ (by omega)]
      simp [show i≠4 by omega,show i≠5 by omega]
    by_cases hi : 5 < i
    · rw [pick_above 0 i (by omega)]
      simp [show i≠4 by omega,show i≠5 by omega]
    rcases (by omega : i=4 ∨ i=5) with rfl | rfl <;> simp
  · intro i
    rw [hp]
    by_cases hi : 3 < i
    · rw [pick_above 1 i (by omega)]
      simp [show i≠3 by omega]
    by_cases hl : i<3
    · rw [he i (by omega),ha _ (by omega)]
      simp [show i≠3 by omega]
    rw [show i=3 by omega,he 3 Dp,if_pos rfl]

theorem quad_width {a b c e:PairPoly k}
    (ha:∀i,degreeOf i a ≤ 1) (hb:∀i,degreeOf i b ≤ 1)
    (hc:∀i,degreeOf i c ≤ 1) (he:∀i,degreeOf i e ≤ 1) (j:ℕ) :
    ∀i,degreeOf i (quadRes a b c e j) ≤ 2 := by
  intro i
  have hl : degreeOf i (mc (j:k)*e+b) ≤ 1 := (MvPolynomial.degreeOf_add_le ..).trans (max_le
    ((MvPolynomial.degreeOf_C_mul_le ..).trans (he i)) (hb i))
  unfold quadRes
  refine (MvPolynomial.degreeOf_add_le ..).trans (max_le
    ((MvPolynomial.degreeOf_sub_le ..).trans (max_le ?_ ?_)) ?_)
  · exact (MvPolynomial.degreeOf_pow_le ..).trans (by omega)
  · exact (MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_C_mul_le ..).trans (hb i)) hl)
  · rw [←map_pow]
    exact (MvPolynomial.degreeOf_mul_le ..).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_C_mul_le ..).trans (ha i)) (hc i))

theorem vertical (h : Firm Γ g S T I site value A B)
    (hD : drift ξ r B=mx 0*D) (z:k) (hz:z∈Γ) :
    let f := taylor ξ (g z)-C r
    «X»^132187 ∣ applyTo f (S z) (T z) D * Euler.theta f - applyTo f (S z) (T z) (drift ξ r A) := by
  dsimp only
  rw [drift_flow h hD z hz,sub_self]
  exact dvd_zero _

def Test (A B:Form k) (ξ r:k) :=
  let a := Euler.Simple.pick (drift ξ r A) 0 3
  let b := Euler.Simple.pick (drift ξ r A) 0 4
  let c := Euler.Simple.pick (drift ξ r A) 0 5
  let e := Euler.Simple.pick (drift ξ r B) 1 3
  (a≠0 ∨ b≠0) ∧ (∀j:ℕ,1 ≤ j → j ≤ 132162 → quadRes a b c e j ≠ 0)
end Pent

end
end
section
open Pent
variable [Infinite k] [CharP k 2130706433]
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Firm.miss_five (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 5) (hB:degreeOf 1 B ≤ 3)
    (ht : mc («X»-C ξ)^5 ∣ tube ξ r (law A B)) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card  ≤  2*(2*194310)^2*19 := by
  obtain ⟨hne,hN,D,hD,hd,hD',hD₀⟩ := layer_five h hA hB ht
  let a := Euler.Simple.pick (drift ξ r A) 0 4
  let b := Euler.Simple.pick (drift ξ r A) 0 5
  let M := Γ.filter fun z => (g z).eval ξ ≠ r
  have hn := narrow_drift ξ r h.num.2
  have hm : M⊆Γ := filter_subset ..
  have h0 (z:k) (hz:z∈M) : (taylor ξ (g z)-C r).coeff 0 ≠ 0 := by
    rw [coeff_sub,taylor_coeff_zero,coeff_C_zero]
    exact sub_ne_zero.mpr (mem_filter.mp hz).2
  have hN' : degreeOf 1 (drift ξ r A) ≤ 5 := (drift_degree ..).trans hA
  by_cases ha:a=0
  · have hb : b≠0 := hne.resolve_left (not_not.mpr ha)
    refine (label_width h (by decide : 1 ≤ 5) hA (by omega) hm hb (pick_bound hn 0 5) ?_).trans Dp
    intro z hz
    have hh := (Cubic.Grid.EulerFive.edge_five 0 hD' hN' (h0 z hz)
      (vertical h hD z (hm hz)) hD₀ hN).1
    change ev _ (Cubic.Grid.EulerFive.affine a b)=0 at hh
    simp only [Cubic.Grid.EulerFive.affine,ha,map_zero,zero_add,map_mul,
      Cubic.Grid.EulerFive.tag_eval,MvPolynomial.eval_X,Matrix.cons_val_two] at hh
    exact (mul_eq_zero.mp hh).resolve_right (h0 z hz)
  let pos := fun z => ev ![S z,T z] a ≠ 0
  let U := M.filter pos
  have hu : U⊆M := filter_subset ..
  have he := label_width h (by decide : 1 ≤ 5) hA (by omega) (Δ:=M.filter fun z=>¬pos z)
    (Subset.trans (filter_subset ..) hm) ha (pick_bound hn 0 4)
    (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have hf := (graph_chart h ξ r (Subset.trans hu hm)).euler_five S T D (drift ξ r A) hd hn hD' hN'
    a b (pick_bound hn 0 4) (pick_bound hn 0 5) (fun z hz=>h0 z (hu hz))
    (fun z hz=>vertical h hD z (hm (hu hz))) hD₀ hN (fun _ hz=>(mem_filter.mp hz).2)
  have hh : U.card + (M.filter fun z=>¬pos z).card = M.card :=
    card_filter_add_card_filter_not pos
  change M.card  ≤  _
  omega

theorem Firm.miss_four (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 5) (hB:degreeOf 1 B ≤ 3)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hT:Test A B ξ r) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card  ≤  2*(2*194310)^2*450 := by
  obtain ⟨_,hN,D,hD,hd,hD',hD₀⟩ := layer_four h hA hB ht
  let a := Euler.Simple.pick (drift ξ r A) 0 3
  let b := Euler.Simple.pick (drift ξ r A) 0 4
  let c := Euler.Simple.pick (drift ξ r A) 0 5
  let e := Euler.Simple.pick (drift ξ r B) 1 3
  let P := if a=0 then b else a
  let R := quadRes a b c e 1
  obtain ⟨ht',hR⟩ := hT
  have hp : P≠0 := by
    unfold P
    split
    · next hh => exact ht'.resolve_left (not_not.mpr hh)
    assumption
  have hn := narrow_drift ξ r h.num.2
  have he := narrow_drift ξ r h.den.2
  have ha := pick_bound hn 0 3
  have hb := pick_bound hn 0 4
  have hc := pick_bound hn 0 5
  have hw := pick_bound he 1 3
  have hP : ∀i,degreeOf i P  ≤  1 := by
    unfold P
    split
    · exact hb
    · exact ha
  let M := Γ.filter fun z => (g z).eval ξ ≠ r
  have hm : M⊆Γ := filter_subset ..
  let keep := fun z => ev ![S z,T z] P ≠ 0
  let good := fun z => ev ![S z,T z] R ≠ 0
  let U := M.filter keep
  let V := U.filter good
  have hu : U⊆M := filter_subset ..
  have hv : V⊆U := filter_subset ..
  have hm' := Subset.trans hu hm
  have hm'' := Subset.trans hv hm'
  have he₁ := label_width h (by decide : 1 ≤ 5) hA (by omega) (Δ:=M.filter fun z=>¬keep z)
    (Subset.trans (filter_subset ..) hm) hp hP (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have he₂ := label_width h (by decide : 1 ≤ 5) hA (by omega) (Δ:=U.filter fun z=>¬good z)
    (Subset.trans (filter_subset ..) hm') (hR 1 le_rfl Dp)
    (quad_width ha hb hc hw 1) (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have hf := (graph_chart h ξ r hm'').euler_quad S T D (drift ξ r A) hd hn hD'
    ((drift_degree ..).trans hA) a b c e ha hb hc hw (fun z hz=>by
      rw [coeff_sub,taylor_coeff_zero,coeff_C_zero]
      exact sub_ne_zero.mpr (mem_filter.mp (hu (hv hz))).2)
    (fun z hz=>vertical h hD z (hm'' hz)) hD₀ hN hR
    (fun _ hz=>(mem_filter.mp hz).2) (fun _ hz=>(mem_filter.mp (hv hz)).2)
  have hu' : U.card + (M.filter fun z=>¬keep z).card = M.card :=
    card_filter_add_card_filter_not keep
  have hv' : V.card + (U.filter fun z=>¬good z).card = U.card :=
    card_filter_add_card_filter_not good
  change M.card  ≤  _
  omega


end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1000000
def box (D B L : ℕ) : Finset Index :=
  (((range (D+1)) ×ˢ (range (B+1))).filter fun p => p.1+2*p.2≤D) ×ˢ
    (range (L+1) ×ˢ range (L+1))
abbrev Col (D B L : ℕ) := ↥(box D B L)
def wt (D B : ℕ) (u : Index) := u.1.1 + min u.1.1 (min (B-u.1.2) (D-u.1.1-2*u.1.2))
def pack {D B L : ℕ} (f : Col D B L→Polynomial k) :=
  ∑ e, C (f e) * mon e.val
theorem mem_box {D B L : ℕ} {u : Index} :
    u ∈ box D B L ↔ u.1.1 + 2*u.1.2 ≤ D ∧ u.1.2 ≤ B ∧ u.2.1 ≤ L ∧ u.2.2 ≤ L := by
  simp only [box,mem_product,mem_filter,mem_range]
  omega


def cells (D B L:ℕ) := Fintype.card (Col D B L)
def degrees (D B L:ℕ) := ∑e:Col D B L,(e.val.1.1+e.val.1.2)
def toll (D B L n:ℕ) := ∑e:Col D B L,(n-wt D B e.val)

end
section
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
def size (D B L : ℕ) := (L+1)^2 * ((B+1)*(D+1-B))
def weight (D B L : ℕ) := D * size D B L / 2
def base (D B L a : ℕ) :=
  a * size D B L + Cramer.toll (D+2*B) B L (D-a)
def fee (δ D B L a u : ℕ) :=
  (base D B L a + weight (D-δ) (B-1) (L-1)) -
  (base (D-δ) (B-1) (L-1) (a-u) + weight D B L)

def Window {κ : Type} (I : Finset κ) (μ n : κ → ℕ) (H δ D B L a : ℕ) : Prop :=
  H*size (D-δ) (B-1) (L-1) + 132162*weight (D-δ) (B-1) (L-1) +
    a*(size D B L - size (D-δ) (B-1) (L-1)) ≤
    132162*weight D B L + ∑i∈I, fee δ D B L (n i) (μ i)

end
section
theorem size_eq (hd : 2*B≤D) (L : ℕ) : cells D B L = size D B L := by
  have hb : (∑_e:Col D B L,(1:ℕ)) =
      (L+1)^2 * ∑ j∈range (B+1), (D-2*j+1) := by
    change (∑ _e∈(box D B L).attach, (1:ℕ)) = _
    rw [sum_attach (f:=fun _ : Index => (1:ℕ))]
    rw [box,sum_product]
    simp only [sum_const (s:=range (L+1) ×ˢ range (L+1)),card_product,card_range,
      smul_eq_mul,←pow_two,←mul_sum]
    rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [←sum_filter]
    have he : (range (D+1)).filter (fun i => i+2*j≤D) = range (D-2*j+1) := by
      ext i
      simp only [mem_filter,mem_range] at hj ⊢
      omega
    rw [he]
    simp
  have hc : (∑ j∈range (B+1),(D-2*j+1)) + 2*tri B = (B+1)*(D+1) := by
    rw [←sum_tri,mul_sum,←sum_add_distrib]
    calc
      _ = ∑ _∈range (B+1),(D+1) := by
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        omega
      _ = _ := by simp
  rw [tri_two,mul_comm B] at hc
  have hh : ∑ j∈range (B+1),(D-2*j+1) = (B+1)*(D+1-B) := by
    rw [Nat.mul_sub]
    omega
  rw [hh] at hb
  simpa only [size,cells,sum_const,smul_eq_mul,mul_one,card_univ] using hb

end
end
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
section
set_option maxHeartbeats 1000000
section
def indexOf (u : Fin 4 →₀ ℕ) : Index := ((u 0,u 1),u 2,u 3)
def key (e : Col D B L) := idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2

theorem indexOf_key (e : Col D B L) : indexOf (key e) = e.val := by
  simp [key,idx,indexOf,Finsupp.single_apply]

theorem key_indexOf (u : Fin 4 →₀ ℕ) (hu : indexOf u ∈ box D B L) :
    key (⟨indexOf u,hu⟩ : Col D B L) = u := by
  ext i
  fin_cases i <;> simp [key,idx,indexOf,Finsupp.single_apply]

theorem pack_coeff (f : Col D B L→Polynomial k) (e : Col D B L) :
    (pack f).coeff (key e) = f e := by
  simp only [pack,mon,idx_mon]
  apply idx_coeff (key (D:=D) (B:=B) (L:=L))
  intro a b h
  apply Subtype.ext
  simpa only [indexOf_key] using congrArg indexOf h

theorem pack_inj : Function.Injective (pack (k:=k) (D:=D) (B:=B) (L:=L)) := by
  intro f g h
  funext e
  rw [← pack_coeff f e,← pack_coeff g e,h]

theorem pack_add (f g : Col D B L→Polynomial k) : pack (f+g) = pack f + pack g := by
  simp [pack,add_mul,Finset.sum_add_distrib]

theorem pack_smul (a : Polynomial k) (f : Col D B L→Polynomial k) :
    pack (a • f) = C a * pack f := by
  simp [pack,mul_assoc,Finset.mul_sum]

theorem pack_support (f : Col D B L→Polynomial k) :
    ∀ u∈(pack f).support, u 0+2*u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L := by
  intro u hu
  change (indexOf u).1.1 + 2*(indexOf u).1.2 ≤ D ∧ (indexOf u).1.2 ≤ B ∧
    (indexOf u).2.1 ≤ L ∧ (indexOf u).2.2 ≤ L
  rw [← mem_box]
  by_contra h
  apply mem_support_iff.mp hu
  rw [pack,coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have he : key e ≠ u := by
    rintro rfl
    apply h
    rw [indexOf_key]
    exact e.property
  unfold key at he
  simp only [mon,idx_mon,coeff_C_mul,coeff_monomial,if_neg he,mul_zero]

theorem unpack_eq (G : Poly k)
    (hw : ∀ u∈G.support, u 0+2*u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    pack (fun e : Col D B L => G.coeff (key e)) = G := by
  apply MvPolynomial.ext
  intro u
  by_cases hu : indexOf u ∈ box D B L
  · simpa only [key_indexOf] using pack_coeff (fun e : Col D B L => G.coeff (key e))
      (⟨indexOf u,hu⟩ : Col D B L)
  · have h (P : Poly k) (hp : ∀ w∈P.support, w 0+2*w 1≤D ∧ w 1≤B ∧ w 2≤L ∧ w 3≤L) :
        P.coeff u = 0 := by
      by_contra hn
      exact hu (mem_box.mpr (hp u (mem_support_iff.mpr hn)))
    exact (h _ (pack_support _)).trans (h _ hw).symm


end
section
abbrev slope : Fin 4 → ℕ := ![1,2,0,0]

theorem slope_eq (u : Fin 4 →₀ ℕ) : Finsupp.weight slope u = u 0+2*u 1 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by intro i; simp)]
  simp [slope,Fin.sum_univ_succ,Nat.mul_comm]

theorem size_iff (F : Poly k) (D B L : ℕ) :
    (∀ u∈F.support,u 0+2*u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) ↔
    weightedTotalDegree slope F ≤ D ∧ degreeOf 1 F ≤ B ∧ degreeOf 2 F ≤ L ∧ degreeOf 3 F ≤ L := by
  simp only [weightedTotalDegree,degreeOf_eq_sup,Finset.sup_le_iff,slope_eq]
  constructor
  · exact fun h => ⟨fun u hu => (h u hu).1,fun u hu => (h u hu).2.1,
      fun u hu => (h u hu).2.2.1,fun u hu => (h u hu).2.2.2⟩
  · exact fun h u hu => ⟨h.1 u hu,h.2.1 u hu,h.2.2.1 u hu,h.2.2.2 u hu⟩

theorem altitude_pack (f : Col D B L → Polynomial k) (N R : ℕ) (hr : N*D ≤ R) :
    altitude N (pack f) ≤ R ↔ ∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R := by
  rw [altitude,Finset.sup_le_iff]
  constructor
  · intro h e
    by_cases he : f e = 0
    · rw [he,Polynomial.natDegree_zero,zero_add]
      exact le_trans (Nat.mul_le_mul_left N (by have := (mem_box.mp e.property).1; omega : e.val.1.1+e.val.1.2≤D)) hr
    have hm : key e ∈ (pack f).support := mem_support_iff.mpr (by rwa [pack_coeff])
    have he' := h (key e) hm
    rw [pack_coeff] at he'
    change (f e).natDegree + N*((indexOf (key e)).1.1+(indexOf (key e)).1.2) ≤ R at he'
    rwa [indexOf_key] at he'
  · intro h u hu
    have ht : indexOf u ∈ box D B L := mem_box.mpr (pack_support f u hu)
    have he := h ⟨indexOf u,ht⟩
    rw [← pack_coeff f,key_indexOf] at he
    exact he

end
end
section
set_option maxHeartbeats 1800000
def adapted (D B : ℕ) (r t : Polynomial k) (u : Index) : Poly k :=
  let m := min u.1.1 (min (B-u.1.2) (D-u.1.1-2*u.1.2))
  («X» 0-C r)^(u.1.1-m) * («X» 0-C r-C t*«X» 1)^m * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2

theorem adapted_zero (D B : ℕ) (r : Polynomial k) (u : Index) :
    adapted D B r 0 u = («X» 0-C r)^u.1.1 * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2 := by
  simp only [adapted,map_zero,zero_mul,sub_zero,←pow_add,Nat.sub_add_cancel (min_le_left ..)]

def space (D B L : ℕ) (r t : Polynomial k) : Submodule (Polynomial k) (Poly k) :=
  Submodule.span _ (Set.range fun e : Col D B L => adapted D B r t e.val)

private theorem member (r t : Polynomial k) (u : Index) (h : u ∈ box D B L) :
    adapted D B r t u ∈ space D B L r t :=
  Submodule.subset_span ⟨⟨u,h⟩,rfl⟩

private theorem tilt_le (D B L : ℕ) (r t t' : Polynomial k) :
    space D B L r t ≤ space D B L r t' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨i,j⟩,a,b⟩,hu⟩,rfl⟩
  simp only [mem_box] at hu
  let m := min i (min (B-j) (D-i-2*j))
  have h : («X» 0-C r-C t*«X» 1 : Poly k) = C (t'-t)*«X» 1 + («X» 0-C r-C t'*«X» 1) := by
    rw [map_sub]; ring
  simp only [adapted,h,add_pow,Finset.mul_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro l hl
  have hl' : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
  have hv : ((i-l,j+l),a,b) ∈ box D B L := by
    rw [mem_box]
    simp only
    unfold m at hl'
    omega
  have hp := (space D B L r t').smul_mem ((t'-t)^l*(m.choose l : Polynomial k))
    (member r t' _ hv)
  rw [smul_eq_C_mul,map_mul,map_pow,map_natCast] at hp
  have he : min (i-l) (min (B-(j+l)) (D-(i-l)-2*(j+l))) = m-l := by unfold m;omega
  have he' : i-l-(m-l)=i-m := by omega
  simp only [adapted,he,he',pow_add] at hp
  convert hp using 1
  simp only [m,mul_pow]
  ring

private theorem shift_le (D B L : ℕ) (r r' : Polynomial k) :
    space D B L r 0 ≤ space D B L r' 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨i,j⟩,a,b⟩,hu⟩,rfl⟩
  simp only [mem_box] at hu
  have h : («X» 0-C r : Poly k) = C (r'-r) + («X» 0-C r') := by rw [map_sub];ring
  simp only [adapted_zero,h,add_pow,Finset.sum_mul]
  apply Submodule.sum_mem
  intro l hl
  have hv : ((i-l,j),a,b) ∈ box D B L := by
    rw [mem_box]
    simp only
    omega
  have hp := (space D B L r' 0).smul_mem ((r'-r)^l*(i.choose l : Polynomial k))
    (member r' 0 _ hv)
  rw [smul_eq_C_mul,map_mul,map_pow,map_natCast,adapted_zero] at hp
  convert hp using 1
  simp only
  ring

theorem space_eq (D B L : ℕ) (r t : Polynomial k) :
    space D B L r t = space D B L 0 0 :=
  le_antisymm ((tilt_le _ _ _ r t 0).trans (shift_le _ _ _ r 0))
    ((shift_le _ _ _ 0 r).trans (tilt_le _ _ _ r 0 t))

end
section
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 3000000
def symbol (D B : ℕ) (u : Index) : Fin 4 →₀ ℕ :=
  let m := min u.1.1 (min (B-u.1.2) (D-u.1.1-2*u.1.2))
  idx m (u.1.1-m+u.1.2) u.2.1 u.2.2

def norm (D B : ℕ) (t : Polynomial k) (u : Index) : Poly k :=
  let m := min u.1.1 (min (B-u.1.2) (D-u.1.1-2*u.1.2))
  («X» 1 + C t * «X» 0)^(u.1.1-m) * «X» 0^m * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2

theorem symbol_inj (D B L : ℕ) :
    Function.Injective fun u : Col D B L => symbol D B u.val := by
  rintro ⟨⟨⟨i,j⟩,a,b⟩,hu⟩ ⟨⟨⟨i',j'⟩,a',b'⟩,hv⟩ h
  simp only [mem_box] at hu hv
  simp only [symbol] at h
  obtain ⟨h₀,h₁,rfl,rfl⟩ := idx_eq h
  have hi : i=i' := by omega
  have hj : j=j' := by omega
  subst i' j'
  rfl

theorem norm_at (α : k) (D B : ℕ) (u : Index) :
    MvPolynomial.map (Polynomial.evalRingHom α) (norm D B (px-pc α) u) =
      monomial (symbol D B u) 1 := by
  simp only [norm,symbol,map_mul,map_add,map_pow,map_X,map_C,Polynomial.coe_evalRingHom,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,map_zero,
    zero_mul,add_zero,← idx_mon,pow_add]
  ring

theorem tube_adapted (α r : k) (D B : ℕ) (u : Index) :
    tube α r (adapted D B (pc r) (px-pc α) u) =
      C (px-pc α)^wt D B u * norm D B (px-pc α) u := by
  let t : Poly k := C (px-pc α)
  have h₀ : tube α r («X» 0 - C (pc r)) = t * («X» 1 + t * «X» 0) := by
    simp [tube,t]; ring
  have h₁ : tube α r («X» 0 - C (pc r) - C (px-pc α) * «X» 1) = t^2 * «X» 0 := by
    rw [map_sub,h₀]; simp [tube,t]; ring
  have hx (i : Fin 4) (hi : i≠0) : tube α r («X» i) = «X» i := by
    fin_cases i <;> simp_all [tube]
  let m := min u.1.1 (min (B-u.1.2) (D-u.1.1-2*u.1.2))
  have hw : wt D B u = (u.1.1-m) + 2*m := by unfold wt m; omega
  unfold adapted
  dsimp only
  rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,h₀,h₁,
    hx 1 Dp,hx 2 Dp,hx 3 Dp]
  simp only [norm,hw,t,m,mul_pow,pow_add,pow_mul]
  ring

private theorem cancel (t : Polynomial k) (ht : t ≠ 0) (n w : ℕ) (f : Polynomial k) :
    t^n ∣ t^w*f ↔ t^(n-w) ∣ f := by
  rcases le_total n w with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,iff_true_intro (dvd_mul_of_dvd_left (pow_dvd_pow t h) f),
      iff_true_intro (one_dvd _)]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le h,pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ ht)

def draw (α r : k) (f : Col D B L → Polynomial k) :=
  ∑ e, C (f e) * adapted D B (pc r) (px-pc α) e.val

theorem tube_draw (α r : k) (f : Col D B L → Polynomial k) (n : ℕ) :
    C (px-pc α)^n ∣ tube α r (draw α r f) ↔
    ∀ e, (px-pc α)^(n-wt D B e.val) ∣ f e := by
  let t := px-pc α
  have he : tube α r (draw α r f) =
      ∑ e, C (t^wt D B e.val * f e) * norm D B t e.val := by
    rw [draw,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul,tube_adapted,show tube α r (C (f e))=C (f e) by simp [tube],map_mul,map_pow]
    dsimp [t]
    ring
  rw [he,lift_dvd α _ (symbol_inj D B L) _ (fun e => norm_at α D B e.val)]
  exact forall_congr' fun e => cancel _ (Polynomial.X_sub_C_ne_zero _) _ _ _

end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 130000
private def rep (D B L : ℕ) (r t : Polynomial k) :
    (Col D B L → Polynomial k) →ₗ[Polynomial k] Poly k :=
  Fintype.linearCombination (Polynomial k) (fun e => adapted D B r t e.val)

private theorem rep_draw (α r : k) (f : Col D B L → Polynomial k) :
    rep D B L (pc r) (px-pc α) f = draw α r f := by
  simp only [rep,Fintype.linearCombination_apply,draw,smul_eq_C_mul]

private theorem rep_pack (f : Col D B L → Polynomial k) : rep D B L 0 0 f = pack f := by
  simp only [rep,Fintype.linearCombination_apply,pack,smul_eq_C_mul,mon,adapted_zero,
    map_zero,sub_zero]

private theorem rep_inj (D B L : ℕ) (α r : k) :
    Function.Injective (rep D B L (pc r) (px-pc α)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  rw [rep_draw] at h
  funext e
  by_contra he
  let n := (f e).natDegree + 1 + wt D B e.val
  have hn := (tube_draw α r f n).mp (by rw [h,map_zero]; exact dvd_zero _) e
  have hd := Polynomial.natDegree_le_of_dvd hn he
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hd
  unfold n at hd
  omega

private theorem init_inj (k : Type) [Field k] (D B L : ℕ) :
    Function.Injective (rep D B L (0 : Polynomial k) 0) := by
  let m : Col D B L → Fin 4 →₀ ℕ := fun e =>
    idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2
  have hi : Function.Injective m := by
    rintro ⟨⟨⟨i,j⟩,a,b⟩,hu⟩ ⟨⟨⟨i',j'⟩,a',b'⟩,hv⟩ h
    simp only [m] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := idx_eq h
    rfl
  intro f g h
  rw [rep_pack,rep_pack] at h
  simp only [pack,mon,idx_mon] at h
  funext e
  exact (idx_coeff m hi f e).symm.trans
    ((congrArg (fun p : Poly k => p.coeff (m e)) h).trans (idx_coeff m hi g e))

private theorem move {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] {A B : U →ₗ[R] V}
    (ha : Function.Injective A) (hb : Function.Injective B)
    (he : LinearMap.range A = LinearMap.range B) :
    ∃ T : U ≃ₗ[R] U, ∀ f, B (T f) = A f := by
  refine ⟨((LinearEquiv.ofInjective A ha).trans (LinearEquiv.ofEq _ _ he)).trans
    (LinearEquiv.ofInjective B hb).symm,fun f => ?_⟩
  simp only [LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply,LinearEquiv.ofInjective_apply]

/-- A polynomial change of columns records contact order in the row weights. -/
theorem change (D B L : ℕ) (α r : k) :
    ∃ T : ((Col D B L → Polynomial k) ≃ₗ[Polynomial k] (Col D B L → Polynomial k)),
    ∀ f n, C (px-pc α)^n ∣ tube α r (pack f) ↔
      ∀ e, (px-pc α)^(n-wt D B e.val) ∣ T f e := by
  have he : LinearMap.range (rep D B L (0:Polynomial k) 0) =
      LinearMap.range (rep D B L (pc r) (px-pc α)) := by
    simp only [rep,Fintype.range_linearCombination]
    exact (space_eq D B L (pc r) (px-pc α)).symm
  obtain ⟨T,hT⟩ := move (init_inj k D B L) (rep_inj D B L α r) he
  refine ⟨T,fun f n => ?_⟩
  rw [← rep_pack,← hT,rep_draw,tube_draw]

end
section
open MvPolynomial Finset
open scoped Classical
section
variable {k : Type} [Field k] {D B L : ℕ}
open Module
variable {κ : Type}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1000000
theorem sections (I : Finset κ) (site value : κ → k) (hs : Set.InjOn site ↑I)
    (D B L N n R : ℕ) (q : κ → ℕ) (hq : ∀ i∈I, q i ≤ n)
    (hr : N*D + I.card*n ≤ R) :
    ∃ U : Submodule k (Col D B L → Polynomial k), Module.Finite k U ∧
      (∀ f, f ∈ U ↔ (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
        ∀ i∈I, C (px-pc (site i))^(q i) ∣ tube (site i) (value i) (pack f)) ∧
      finrank k U + N * (∑ e:Col D B L,(e.val.1.1 + e.val.1.2)) +
      (∑ i∈I, ∑ e:Col D B L,(q i - wt D B e.val)) = Fintype.card (Col D B L) * (R+1) := by
  choose T hT using fun i : κ => change D B L (site i) (value i)
  obtain ⟨U,hfin,hmem,hcard⟩ := dim_crt I site hs
    (fun e : Col D B L => N*(e.val.1.1+e.val.1.2))
    (fun i e => q i - wt D B e.val) T n R
    (fun i hi e => le_trans (Nat.sub_le _ _) (hq i hi))
    (fun e => le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left N (by have := (mem_box.mp e.property).1; omega : e.val.1.1+e.val.1.2≤D)) _) hr)
  refine ⟨U,hfin,?_,?_⟩
  · intro f
    simp only [hmem,hT]
  · simpa only [Finset.mul_sum] using hcard


end
section
variable {k : Type} [Field k] {D B L N R : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 500000
def read (g : Polynomial k) (s t : k) (f : Col D B L → Polynomial k) :=
  eval ![g,g.derivative,pc s,pc t] (pack f)

theorem read_degree (s t : k) (g : Polynomial k) (f : Col D B L → Polynomial k)
    (hg : g.natDegree ≤ N)
    (hf : ∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) :
    (read g s t f).natDegree ≤ R := by
  rw [read,pack,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
  simp only [mon,map_mul,map_pow,eval_X,eval_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  refine (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left ?_ _).trans (hf e))
  refine (Polynomial.natDegree_mul_le ..).trans
    ((Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl).trans
    ((Nat.add_le_add (Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl) le_rfl).trans ?_))
  have hg' := (Polynomial.natDegree_derivative_le g).trans ((Nat.sub_le _ _).trans hg)
  change ((g^e.val.1.1).natDegree + (g.derivative ^e.val.1.2).natDegree + (pc s^e.val.2.1).natDegree) + (pc t^e.val.2.2).natDegree ≤ N*(e.val.1.1+e.val.1.2)
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,
    Nat.mul_add,Nat.mul_comm N,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg')

theorem read_add (s t : k) (g : Polynomial k) (f f' : Col D B L → Polynomial k) :
    read g s t (f + f') = read g s t f + read g s t f' := by
  simp [read,pack,add_mul,Finset.sum_add_distrib]

theorem read_smul (s t : k) (g : Polynomial k) (c : k) (f : Col D B L → Polynomial k) :
    read g s t (c • f) = c • read g s t f := by
  simp only [read,pack,map_sum,map_mul,Pi.smul_apply,eval_C,
    Polynomial.smul_eq_C_mul,mul_assoc,Finset.mul_sum]

end
end
end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem sieve_pack (F:Poly k) (δ D B L:ℕ)
    (hd:δ≤D) (hb:e≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+2*u 1≤δ ∧ u 1≤e ∧ u 2≤1 ∧ u 3≤1) :
    ∃ H : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k),
         Function.Injective H ∧ ∀ f, pack (H f) = F * pack f := by
  let H (f : Col (D-δ) (B-e) (L-1)→Polynomial k) (e : Col D B L) :=
    (F * pack f).coeff (key e)
  have E (f : Col (D-δ) (B-e) (L-1)→Polynomial k) : pack (H f) = F * pack f := by
    apply unpack_eq
    intro u hu
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := hw a ha
    have h₂ := pack_support f b hb'
    simp only [Finsupp.add_apply]
    omega
  let A : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k) :=
    { toFun := H
      map_add' := by
        intro f g
        apply pack_inj
        rw [pack_add,E,E,E,pack_add,mul_add]
      map_smul' := by
        intro a f
        change H (a • f) = a • H f
        apply pack_inj
        rw [pack_smul,E,E,pack_smul,mul_left_comm] }
  refine ⟨A,?_,E⟩
  intro f g h
  apply pack_inj
  apply mul_left_cancel₀ hf
  change H f = H g at h
  rw [← E,← E,h]
private theorem minimal_pick {R ι I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    (Γ : Finset ι) (e : ι → (I → R) →ₗ[R] R)
    (M : (J → R) →ₗ[R] (I → R)) (hm : Function.Injective M)
    (hk : ∀ z∈Γ,∀ f,e z (M f)=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card J ≤ Fintype.card I ∧
    ∀ f : I → R, (∀ z∈Δ,e z f=0) → ∀ z∈Γ,e z f=0 := by
  let ok (s : Finset ι) := ∀ f : I → R, (∀ z∈s,e z f=0) → ∀ z∈Γ,e z f=0
  let W := Γ.powerset.filter ok
  have hw : Γ∈W := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ h => h⟩
  obtain ⟨Δ,hΔ,hmin⟩ := exists_min_image W Finset.card ⟨_,hw⟩
  obtain ⟨hd,ha⟩ := mem_filter.mp hΔ
  have hs := mem_powerset.mp hd
  refine ⟨Δ,hs,?_,ha⟩
  have sep (i : Δ) : ∃ x : I → R, e i x ≠ 0 ∧ ∀ j : Δ, j≠i → e j x = 0 := by
    have he : ¬ok (Δ.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok at he
    push Not at he
    obtain ⟨x,hx,z,hz,hn⟩ := he
    refine ⟨x,?_,fun j hj => hx j (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)⟩
    intro hi
    refine hn (ha x ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (mem_erase.mpr ⟨h,hb⟩)
  choose x hx he using sep
  let B := Pi.basisFun R J
  let v : (↥Δ ⊕ J) → I → R := Sum.elim x (fun j => M (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : Δ, d (.inl i) • x i) + (∑ j : J, d (.inr j) • M (B j)) = 0 at h
    have hl (i : Δ) : d (.inl i) = 0 := by
      have ho := congrArg (e i) h
      simp only [map_add,map_zero,map_sum,map_smul,hk _ (hs i.property),smul_zero,
        sum_const_zero,add_zero] at ho
      rw [Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * e i (x i) = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,← map_smul,← map_sum] at h
    have hz : (∑ j : J,d (.inr j) • B j) = 0 := hm (h.trans (map_zero M).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  simpa only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] using hli.fintype_card_le_finrank

theorem sieve_pick {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ)
    (hpack : ∃ H : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k]
        (Col D B L→Polynomial k), Function.Injective H ∧ ∀ f, pack (H f) = F * pack f)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-e) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 := by
  obtain ⟨M,hm,hp⟩ := hpack
  let v (z : ι) := ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)]
  let e (z : ι) : (Col D B L → Polynomial k) →ₗ[Polynomial k] Polynomial k :=
    { toFun := fun f => eval (v z) (pack f)
      map_add' := by
        intro f h
        simp only [pack,Pi.add_apply,map_add,add_mul,sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [pack,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum,eval_C,
          RingHom.id_apply] }
  refine minimal_pick Γ e M hm ?_
  intro z hz f
  change eval (v z) (pack (M f))=0
  rw [hp,map_mul,show eval (v z) F=0 from hv z hz,zero_mul]
theorem sieve_divide {F G : Poly k} {δ : ℕ} (hf : F ≠ 0)
    (hδ : weightedTotalDegree slope F=δ)
    (hV : degreeOf 1 F=e) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hp : ∀ u∈(F*G).support,u 0+2*u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    ∀ u∈G.support,u 0+2*u 1≤D-δ ∧ u 1≤B-e ∧ u 2≤L-1 ∧ u 3≤L-1 := by
  by_cases hg : G = 0
  · simp [hg]
  rw [size_iff] at hp ⊢
  rw [weight_mul _ hf hg,degreeOf_mul_eq hf hg,degreeOf_mul_eq hf hg,
    degreeOf_mul_eq hf hg,hδ,hV,hS,hT] at hp
  omega
private theorem sieve_via {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup V] [Module k M] [Module k M'] [Module k V]
    {U : Submodule k M} {U' : Submodule k M'} [Module.Finite k U']
    (E : U →ₗ[k] V) (J : M' →ₗ[k] M)
    (h : ∀ f:U, E f = 0 → ∃ g∈U', J g = f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  let W := J.comp U'.subtype
  let T := U.subtype.comp (LinearMap.ker E).subtype
  have hi : Function.Injective T := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range T ≤ LinearMap.range W := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,e⟩ := h f.val (LinearMap.mem_ker.mp f.property)
    exact ⟨⟨g,hg⟩,e⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans
    ((Submodule.finrank_mono he).trans (LinearMap.finrank_range_le W))

theorem sieve_kernel {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R : ℕ} {n : κ → ℕ} {F : Poly k}
    (hd:δ≤D) (hb:e≤B) (hl:1≤L) (hf:F≠0)
    (hδ : weightedTotalDegree slope F=δ)
    (hV : degreeOf 1 F=e) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-e) (L-1)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n i-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ e 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := sieve_pack F δ D B L hd hb hl hf hw
  apply sieve_via E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (sieve_divide hf hδ hV hS hT hs)
  refine ⟨fun e => G.coeff (key e),?_,?_⟩
  · have hh := hu f.val f.property
    apply (hu' _).mpr
    constructor
    · have hx := (altitude_pack f.val N R (by omega)).mpr hh.1
      rw [hg] at hx
      rw [← altitude_pack,eq]
      · exact divide_height _ _ hf hx
      · exact (Nat.mul_le_mul_left N (Nat.sub_le _ _)).trans (by omega)
    · intro i hi
      rw [eq]
      apply divide_tube _ _ _ _ (hμ i hi)
      rw [← hg]
      exact hh.2 i hi
  · apply pack_inj
    change pack (H _) = pack f.val
    rw [hH,eq,hg]

end Aster71.Plane.Cramer.Lens.Sieve
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

def see (g : ι → Polynomial k) (S T : ι → k) (G : Poly k) (z : ι) :=
  eval ![g z,(g z).derivative,pc (S z),pc (T z)] G

def limited (D B L : ℕ) (G : Poly k) : Prop :=
  ∀ u∈G.support, u 0+2*u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L

def Cuts (Γ : Finset ι) (g : ι → Polynomial k) (S T : ι → k)
    (F : Poly k) (D B L : ℕ) :=
  ∀ G : Poly k, limited D B L G → (∀ z∈Γ,see g S T G z=0) → F ∣ G

structure Data (Γ : Finset ι) (g : ι → Polynomial k) (S T : ι → k)
    (I : Finset κ) (site value : κ → k) (F : Poly k) (δ e N : ℕ) (μ : κ → ℕ) : Prop where
  ne : F≠0
  weight : weightedTotalDegree slope F=δ
  velocity : degreeOf 1 F=e
  fst : degreeOf 2 F=1
  snd : degreeOf 3 F=1
  lower : ∀ i∈I, C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F
  upper : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F
  inj : Set.InjOn site ↑I
  height : ∀ z∈Γ,(g z).natDegree≤N
  zero : ∀ z∈Γ,see g S T F z=0

theorem Data.size (h : Data Γ g S T I site value F δ e N μ) : limited δ e 1 F :=
  (size_iff F δ e 1).mpr ⟨h.weight.le,h.velocity.le,h.fst.le,h.snd.le⟩

structure Room (δ e D B L : ℕ) : Prop where
  d : δ≤D
  b : e≤B
  l : 1≤L
  inner : B-e≤D-δ
  outer : B≤D

theorem Room.up (h : Room δ e D B L) (p : ℕ) : Room δ e (D+p) B L :=
  ⟨h.d.trans (Nat.le_add_right ..),h.b,h.l,h.inner.trans
    (Nat.sub_le_sub_right (Nat.le_add_right ..) _),h.outer.trans (Nat.le_add_right ..)⟩

theorem Cuts.down (h : Cuts Γ g S T F (D+p) B L) : Cuts Γ g S T F D B L := by
  intro G hG
  exact h G (fun u hu => ⟨(hG u hu).1.trans (Nat.le_add_right ..),(hG u hu).2⟩)

def Fits (I : Finset κ) (site value : κ → k) (N R D B L : ℕ) (n : κ → ℕ) (G : Poly k) :=
  limited D B L G ∧ altitude N G≤R ∧
  ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) G

abbrev Space (Γ : Finset ι) (k : Type) [Field k] := Submodule k (↥Γ → Polynomial k)

def Represents (g : ι → Polynomial k) (S T : ι → k)
    (I : Finset κ) (site value : κ → k) (N R D B L : ℕ) (n : κ → ℕ) (U : Space Γ k) :=
  ∀ f, f∈U ↔ ∃ G : Poly k, Fits I site value N R D B L n G ∧
    ∀ z:↥Γ,f z=see g S T G z.val

def gap (δ e D B L : ℕ) := cells D B L - cells (D-δ) (B-e) (L-1)

theorem Data.picked (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L) :
    ∃ Δ ⊆ Γ, Δ.card ≤ gap δ e D B L ∧ cells (D-δ) (B-e) (L-1) ≤ cells D B L ∧
      ∀ G : Poly k, limited D B L G → (∀ z∈Δ,see g S T G z=0) → ∀ z∈Γ,see g S T G z=0 := by
  obtain ⟨Δ,hΔ,hc,hv⟩ := sieve_pick Γ g S T F δ D B L
    (sieve_pack F δ D B L w.d w.b w.l h.ne h.size) h.zero
  change Δ.card + cells (D-δ) (B-e) (L-1) ≤ cells D B L at hc
  refine ⟨Δ,hΔ,by unfold gap;omega,by omega,?_⟩
  intro G hG hg
  specialize hv (fun z => G.coeff (key z))
  rw [unpack_eq G hG] at hv
  exact hv hg

theorem altitude_product {G H : Poly k} (hg : altitude N G≤R) (hh : altitude N H≤r) :
    altitude N (G*H) ≤ R+r := by
  by_cases h₁ : G=0
  · simp [h₁,altitude]
  by_cases h₂ : H=0
  · simp [h₂,altitude]
  rw [altitude_mul h₁ h₂]
  exact Nat.add_le_add hg hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

def pivot (f : Polynomial k) : Poly k := «X» 0 - C f

def mesh (I : Finset κ) (site : κ → k) (q : ℕ) :=
  ∏ i ∈ I, (px-pc (site i))^q

theorem mesh_degree (I : Finset κ) (site : κ → k) (q : ℕ) :
    (mesh I site q).natDegree = q*I.card := by
  unfold mesh
  rw [Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp [Polynomial.natDegree_pow,mul_comm]

theorem mesh_ne (I : Finset κ) (site : κ → k) (q : ℕ) : mesh I site q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

theorem mesh_div {i : κ} (hi : i ∈ I) (q : ℕ) :
    (px-pc (site i))^q ∣ mesh I site q :=
  Finset.dvd_prod_of_mem (fun i => (px-pc (site i))^q) hi

theorem pivot_size (f : Polynomial k) (p : ℕ) : limited p 0 0 (pivot f^p) := by
  show ∀ u∈_,_
  induction p with
  | zero =>
    intro u hu
    rw [pow_zero,support_one,Finset.mem_singleton] at hu
    simp [hu]
  | succ p ih =>
    intro u hu
    rw [pow_succ] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have hz : b=Finsupp.single (0 : Fin 4) 1 ∨ b=0 := by
      have h := support_sub _ («X» 0 : Poly k) (C f) hb
      rcases Finset.mem_union.mp h with h | h
      · exact .inl (Finset.mem_singleton.mp (by simpa only [support_X] using h))
      · right
        by_contra hn
        exact (mem_support_iff.mp h) (by simp [coeff_C,Ne.symm hn])
    have := ih a ha
    rcases hz with rfl|rfl
    · simp [Finsupp.single_apply]
      omega
    · simp only [add_zero]
      omega

theorem Fits.raise {G : Poly k} {f : Polynomial k} (p : ℕ)
    (h : Fits I site value N R D B L n G) (hf : ∀ i∈I, f.eval (site i)=value i)
    (ht : R+altitude N (pivot f^p)≤r) :
    Fits I site value N r (D+p) B L (fun i => n i+p) (G * pivot f^p) := by
  refine ⟨?_,(altitude_product h.2.1 le_rfl).trans ht,?_⟩
  · intro u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := h.1 _ ha
    have h₂ := pivot_size f p _ hb
    simp only [Finsupp.add_apply]
    omega
  intro i hi
  have hv : C (px-pc (site i)) ∣ tube (site i) (value i) (pivot f) := by
    have he : px-pc (site i) ∣ pc (value i)-f := by
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,
        hf i hi,sub_self]
    have hz : C (px-pc (site i)) ∣ (C (pc (value i)-f) : Poly k) := map_dvd _ he
    simp only [map_sub] at hz
    simp only [tube,pivot,map_sub,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero]
    rw [add_assoc,add_sub_right_comm]
    exact dvd_add hz (dvd_add (dvd_mul_right ..)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _))
  rw [map_mul,map_pow,pow_add]
  exact mul_dvd_mul (h.2.2 i hi) (pow_dvd_pow_of_dvd hv p)

theorem Fits.shift {G : Poly k} (q : ℕ) (h : Fits I site value N R D B L n G)
    (hr : R+q*I.card≤r) (hR : N*D≤R) :
    Fits I site value N r D B L (fun i => n i+q) (C (mesh I site q) * G) := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hg : pack (mesh I site q • a) = C (mesh I site q) * G := by rw [pack_smul,he]
  refine ⟨hg ▸ pack_support _,?_,?_⟩
  · rw [← hg]
    refine (altitude_pack _ _ _ (by omega)).mpr ?_
    have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
    intro z
    rw [Pi.smul_apply,smul_eq_mul]
    have ht := @Polynomial.natDegree_mul_le _ _ (mesh I site q) (a z)
    rw [mesh_degree] at ht
    have := hm z
    omega
  intro i hi
  dsimp only
  rw [map_mul,show tube (site i) (value i) (C (mesh I site q)) = C (mesh I site q) by
    simp [tube],add_comm (n i) q,pow_add]
  exact mul_dvd_mul (by simpa only [map_pow] using
    (map_dvd (C (σ:=Fin 4)) (mesh_div (site:=site) hi q))) (h.2.2 i hi)


end Sieve
end
end
section
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
private def flip (D B : ℕ) (u : Index) : Index :=
  let i := u.1.1
  let j := u.1.2
  let m := min i (min (B-j) (D-i-2*j))
  ((D-i-j-m,m),u.2)

private theorem flip_mem {u : Index} (hu : u∈box D B L) : flip D B u∈box D B L := by
  simp only [flip,mem_box] at *
  omega

private theorem flip_twice {u : Index} (hu : u∈box D B L) : flip D B (flip D B u) = u := by
  rcases u with ⟨⟨i,j⟩,s,t⟩
  simp only [flip,mem_box,Prod.mk.injEq] at *
  have he : min (D-i-j-min i (min (B-j) (D-i-2*j)))
      (min (B-min i (min (B-j) (D-i-2*j)))
        (D-(D-i-j-min i (min (B-j) (D-i-2*j)))-2*min i (min (B-j) (D-i-2*j)))) = j := by
    omega
  rw [he]
  simp
  omega

def invert (u : Col D B L) : Col D B L := ⟨flip D B u.val,flip_mem u.property⟩
private theorem inv_twice (u : Col D B L) : invert (invert u) = u :=
  Subtype.ext (flip_twice u.property)

theorem permute (f : Col D B L → ℕ) : ∑e,f (invert e) = ∑e,f e := by
  apply sum_bij (fun e _ => invert e)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => (Function.Involutive.injective inv_twice) h
  · exact fun e _ => ⟨invert e,mem_univ _,inv_twice _⟩
  · exact fun _ _ => rfl

theorem inv_wt (e : Col D B L) : wt D B (invert e).val + wt D B e.val = D := by
  have h := mem_box.mp e.property
  have hh := congrArg (fun x : Col D B L => x.val.1.2) (inv_twice e)
  simp only [wt,invert,flip] at hh ⊢
  rw [hh]
  omega

theorem inv_main (e : Col D B L) :
    (invert e).val.1.1+(invert e).val.1.2 + (e.val.1.1 + e.val.1.2) = D := by
  have h := mem_box.mp e.property
  simp only [invert,flip]
  omega

theorem sum_mirror (f : Col D B L → ℕ) (h : ∀e,f (invert e)+f e=D) :
    2*∑e,f e = D*cells D B L := by
  rw [two_mul]
  conv_lhs => lhs; rw [←permute f]
  rw [←sum_add_distrib]
  simp only [h,sum_const,card_univ,smul_eq_mul,cells,mul_comm]

theorem double_deg (D B L : ℕ) : 2*degrees D B L = D*cells D B L :=
  sum_mirror (fun e:Col D B L => e.val.1.1+e.val.1.2) inv_main

theorem same_total (D B L : ℕ) : (∑e:Col D B L,wt D B e.val) = degrees D B L := by
  have h := sum_mirror (fun e : Col D B L => wt D B e.val) inv_wt
  have h' := double_deg D B L
  omega

theorem toll_reflect (D B L n : ℕ) :
    toll D B L n + degrees D B L = n*cells D B L + toll D B L (D-n) := by
  rw [←same_total]
  have h := permute (fun e:Col D B L => D-n-wt D B e.val)
  have hc : n*cells D B L = ∑ _e:Col D B L,n := by
    rw [sum_const,smul_eq_mul,card_univ,mul_comm]
    rfl
  unfold toll
  rw [hc,←h,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have := inv_wt e
  omega

end
section
theorem weight_eq (hd : 2*B≤D) (L : ℕ) : degrees D B L = weight D B L := by
  unfold weight
  rw [←size_eq hd,←double_deg,Nat.mul_div_cancel_left _ (by decide : 2>0)]

theorem low_toll (hd : 2*B≤p) (ht : t≤D) (L : ℕ) :
    toll (D+p) B L t = Cramer.toll (D+2*B) B L t := by
  have hb : B≤D+2*B := by omega
  unfold Cramer.toll
  rw [←price_formula _ _ _ _ hb]
  let f := fun e : Index => t-Cramer.wt B e
  let R := box (D+2*B) B L
  trans ∑ e∈R,f e
  · change (∑e∈(box (D+p) B L).attach,(t-wt (D+p) B e.val)) = _
    rw [sum_attach (f:=fun e:Index => t-wt (D+p) B e)]
    trans ∑ e∈box (D+p) B L,f e
    · apply sum_congr rfl
      intro e he
      rw [mem_box] at he
      unfold wt f Cramer.wt
      omega
    · symm
      apply sum_subset
      · intro e he
        simp only [R,mem_box] at *
        omega
      intro e he hx
      simp only [R,mem_box] at he hx
      unfold f Cramer.wt
      omega
  · change _ = ∑ e∈(Cramer.box (D+2*B) B L).attach,f e.val
    rw [sum_attach (f:=f)]
    apply sum_subset
    · intro e he
      simp only [R,mem_box,Cramer.mem_box] at *
      omega
    intro e he hx
    simp only [R,mem_box,Cramer.mem_box] at he hx
    unfold f Cramer.wt
    omega

private theorem tall (h : D≤t) (B L : ℕ) :
    toll D B L t + degrees D B L = t*cells D B L := by
  rw [toll_reflect, Nat.sub_eq_zero_of_le h]
  simp [toll]

theorem net (hd : 2*B≤D) (hp : D≤p) (L n : ℕ) :
    toll D B L (n+p) + toll (D+p) B L (n+p) + p*cells (D+p) B L + weight D B L =
    base D B L n + toll (D+p) B L (n+p+p) + p*cells D B L := by
  have h := tall (by omega : D≤n+p) B L
  have h' := tall (by omega : D+p≤n+p+p) B L
  have hc := toll_reflect (D+p) B L (n+p)
  rw [show D+p-(n+p)=D-n by omega,low_toll (by omega) (Nat.sub_le D n)] at hc
  unfold base
  rw [←weight_eq hd,←size_eq hd]
  rw [Nat.add_mul] at h h'
  omega

end
end
section
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

theorem Fits.read_le {G : Poly k} (h : Fits I site value N R D B L n G)
    (hR : N*D≤R) (s t : k) (u : Polynomial k) (hu : u.natDegree≤N) :
    (eval ![u,u.derivative,pc s,pc t] G).natDegree≤R := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
  rw [←he]
  exact read_degree s t u a hu hm

theorem product_bound {q : κ → ℕ} {P : Polynomial k} (hs : Set.InjOn site ↑I)
    (hP : P ≠ 0) (h : ∀ i∈I, (px-pc (site i))^(q i) ∣ P) :
    (∑ i∈I, q i) ≤ P.natDegree := by
  have hv : (∏ i∈I, (px-pc (site i))^(q i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow] using hh

theorem Fits.read_ge {G : Poly k} {k₀ : ℕ} (h : Fits I site value N R D B L (fun i => n i+k₀) G)
    (hs : Set.InjOn site ↑I) (s t : k) (u f : Polynomial k)
    (hf : ∀ i∈I, f.eval (site i)=value i)
    (hit : A ≤ ∑ i∈I.filter (fun i => u.eval (site i)=value i),n i)
    (p : ℕ) {P : Polynomial k}
    (hp : P=eval ![u,u.derivative,pc s,pc t] G)
    (he : mesh I site k₀ ∣ (u-f)^p * P) (hn : P≠0) :
    k₀*I.card+A ≤ P.natDegree := by
  let m := fun i => k₀ + (if u.eval (site i)=value i then n i else 0)
  have hsum : k₀*I.card+A ≤ ∑ i∈I, m i := by
    unfold m
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      smul_eq_mul,mul_comm k₀]
    exact Nat.add_le_add_left hit _
  refine hsum.trans (product_bound hs hn ?_)
  intro i hi
  unfold m
  split
  · rename_i h₁
    rw [add_comm,hp]
    exact tube_eval s t h₁ (h.2.2 i hi)
  · rename_i h₁
    rw [add_zero]
    refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left k₀ ?_ ((mesh_div (site:=site) hi k₀).trans he)
    intro h₂
    have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow h₂
    rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,hf i hi,
      sub_eq_zero] at hh
    exact h₁ hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

/-- Dimension bound for the sum of two images when a short band of
coefficients determines the first coordinate in the kernel. -/
theorem meet {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {Δ : Finset ι} (hΔ : Δ⊆Γ) (a b : ι → Polynomial k)
    (ha : ∀ u∈U,(fun z : ↥Γ => a z.val * u z)∈W)
    (hb : ∀ v∈V,(fun z : ↥Γ => b z.val * v z)∈W)
    (hn : ∀ z∈Γ,b z ≠ 0)
    (hd : ∀ u∈U,(∀ z : ↥Δ,u ⟨z.val,hΔ z.property⟩=0) → u=0)
    (hp : ∀ u∈U,∀ v∈V,(∀ z : ↥Γ,a z.val*u z=b z.val*v z) →
       ∀ z : ↥Γ, u z≠0 → n≤(u z).natDegree ∧ (u z).natDegree≤R) :
    finrank k U + finrank k V ≤ finrank k W + Δ.card*(R+1-n) := by
  let J : (U × V) →ₗ[k] W :=
    { toFun := fun t => ⟨_, W.sub_mem (ha _ t.1.property) (hb _ t.2.property)⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext z
        change a z.val * (s.1.val z + t.1.val z) - b z.val * (s.2.val z + t.2.val z) =
          (a z.val*s.1.val z-b z.val*s.2.val z)+(a z.val*t.1.val z-b z.val*t.2.val z)
        ring
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext z
        change a z.val * (c • t.1.val z) - b z.val * (c • t.2.val z) =
          c • (a z.val*t.1.val z-b z.val*t.2.val z)
        rw [smul_sub,mul_smul_comm,mul_smul_comm] }
  let T : LinearMap.ker J →ₗ[k] ((↥Δ × Fin (R+1-n)) → k) :=
    { toFun := fun f i => (f.val.1.val ⟨i.1.val,hΔ i.1.property⟩).coeff (n+i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have he (z : ↥Γ) : a z.val*f.val.1.val z=b z.val*f.val.2.val z :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp f.property)) z)
    have hu : f.val.1.val = 0 := by
      apply hd _ f.val.1.property
      intro z
      let z' : ↥Γ := ⟨z.val,hΔ z.property⟩
      change f.val.1.val z' = 0
      by_contra hn₀
      obtain ⟨hl,hr⟩ := hp _ f.val.1.property _ f.val.2.property he z' hn₀
      let i : Fin (R+1-n) := ⟨(f.val.1.val z').natDegree-n,by omega⟩
      have h := congrFun hf (z,i)
      change (f.val.1.val z').coeff (n+((f.val.1.val z').natDegree-n)) = 0 at h
      rw [Nat.add_sub_of_le hl] at h
      exact Polynomial.leadingCoeff_ne_zero.mpr hn₀ h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hu) (Subtype.ext ?_)
    funext z
    apply mul_left_cancel₀ (hn z.val z.property)
    rw [← he,hu,Pi.zero_apply]
    simp
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] at hh
  rw [← Module.finrank_prod,← J.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_le _) hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

theorem Data.compare (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hit : ∀ z∈Γ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {k₀ t : ℕ} (hR : N*D≤R) (hv₀ : N*(D+p)≤r)
    {f : Polynomial k} (hf : ∀ i∈I,f.eval (site i)=value i)
    (hq : R+altitude N (pivot f^p) ≤ t)
    (hq' : r+k₀*I.card≤t)
    (hu : Represents g S T I site value N R D B L (fun i => n i+k₀) U)
    (hv : Represents g S T I site value N r (D+p) B L (fun i => n i+p) V)
    (hw : Represents g S T I site value N t (D+p) B L (fun i => n i+k₀+p) W) :
    finrank k U + finrank k V ≤ finrank k W + gap δ e D B L*(R+1-(k₀*I.card+A)) := by
  obtain ⟨Δ,hΔ,hd,_,hh⟩ := h.picked w
  refine le_trans (meet (U:=U) (V:=V) (W:=W) (R:=R) (n:=k₀*I.card+A) hΔ
    (fun z => (g z-f)^p) (fun _ => mesh I site k₀) ?_ ?_ (fun _ _ => mesh_ne I site k₀) ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  · intro u hU
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot f^p,hG.raise p hf hq,?_⟩
    intro z
    rw [he]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,he⟩ := (hv _).mp hV
    have ht := hG.shift k₀ hq' hv₀
    simp only [add_right_comm _ p k₀] at ht
    refine (hw _).mpr ⟨C (mesh I site k₀)*G,ht,?_⟩
    intro z
    rw [he]
    simp [see]
  · intro u hU hx
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    have hz := hh G hG.1 (fun z hz => (he ⟨z,hΔ hz⟩).symm.trans (hx ⟨z,hz⟩))
    exact funext fun z => (he z).trans (hz _ z.property)
  intro u hU v hV he z hn
  obtain ⟨G,hG,eq⟩ := (hu _).mp hU
  constructor
  · exact hG.read_ge h.inj (S z.val) (T z.val) (g z.val) f hf (hit _ z.property) p
      (eq z) ⟨v z,he z⟩ hn
  rw [eq z]
  exact hG.read_le hR _ _ _ (h.height _ z.property)


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

theorem Data.compute (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F D B L)
    (n : κ → ℕ) (M R : ℕ) (hn : ∀i∈I,n i≤M) (hr : N*D+altitude N F+I.card*M ≤ R) :
    ∃ U : Space Γ k, Module.Finite k U ∧ Represents g S T I site value N R D B L n U ∧
       finrank k U + N*degrees D B L + (∑i∈I,toll D B L (n i)) =
        gap δ e D B L*(R+1) + altitude N F*cells (D-δ) (B-e) (L-1) +
        N*degrees (D-δ) (B-e) (L-1) + (∑ i∈I,toll (D-δ) (B-e) (L-1) (n i-μ i)) := by
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  obtain ⟨V,hV,hv,dv⟩ := sections I site value h.inj D B L N M R n hn (by omega)
  obtain ⟨W,hW,hw,dw⟩ := sections I site value h.inj (D-δ) (B-e) (L-1) N M
    (R-altitude N F) (fun i => n i-μ i) (fun i hi => (Nat.sub_le _ _).trans (hn i hi)) (by omega)
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  let J : V →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by intro f g;funext z;exact read_add _ _ _ _ _
      map_smul' := by intro c f;funext z;exact read_smul _ _ _ c _ }
  have je (f : V) (z : ↥Γ) : J f z = see g S T (pack f.val) z.val := rfl
  have op (f : V) : Fits I site value N R D B L n (pack f.val) := by
    obtain ⟨h₁,h₂⟩ := (hv _).mp f.property
    exact ⟨pack_support _,(altitude_pack _ _ _ (by omega)).mpr h₁,h₂⟩
  refine ⟨LinearMap.range J,inferInstance,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨pack u.val,op u,je u⟩
    rintro ⟨G,⟨hG,h₀,h₁⟩,he⟩
    let a := fun z : Col D B L => G.coeff (key z)
    have hga : pack a=G := unpack_eq G hG
    have ha : a∈V := by
      apply (hv a).mpr
      rw [← altitude_pack _ N R (by omega),hga]
      exact ⟨h₀,h₁⟩
    refine ⟨⟨a,ha⟩,?_⟩
    funext z
    rw [je,he]
    exact congrArg (fun m => see g S T m z.val) hga
  have hj : finrank k (LinearMap.ker J) ≤ finrank k W := by
    refine sieve_kernel w.d w.b w.l h.ne h.weight h.velocity h.fst h.snd h.upper
      (show N*D+altitude N F≤R by omega) (fun f => (hv f).mp) hw J ?_
    intro f he
    exact hc _ (pack_support _) (fun z hz => (je f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  have hm : finrank k W ≤ finrank k (LinearMap.ker J) := by
    obtain ⟨L₀,inj,prod⟩ := sieve_pack F δ D B L w.d w.b w.l h.ne h.size
    have lin (f : W) : L₀ f.val ∈ V := by
      obtain ⟨h₁,h₂⟩ := (hw _).mp f.property
      apply (hv _).mpr
      rw [← altitude_pack _ N R (by omega),prod]
      constructor
      · have hh := (altitude_pack f.val N (R-altitude N F) (by omega)).mpr h₁
        exact (altitude_product (le_refl (altitude N F)) hh).trans (by omega)
      intro i hi
      rw [map_mul]
      exact dvd_trans (pow_dvd_pow _ (show n i≤μ i+(n i-μ i) by omega))
        (by rw [pow_add];exact mul_dvd_mul (h.lower i hi) (h₂ i hi))
    let J₀ : W →ₗ[k] V := ((L₀.restrictScalars k).comp W.subtype).codRestrict V lin
    have lk (f : W) : J₀ f∈LinearMap.ker J := by
      apply LinearMap.mem_ker.mpr
      funext z
      rw [je]
      change see g S T (pack (L₀ f.val)) z.val=0
      rw [prod]
      have he := h.zero z.val z.property
      unfold see at *
      rw [map_mul,he,zero_mul]
    have hi : Function.Injective (J₀.codRestrict _ lk) :=
      fun _ _ he => Subtype.ext (inj (congrArg Subtype.val (congrArg Subtype.val he)))
    exact LinearMap.finrank_le_finrank_of_injective hi
  change finrank k V + N*degrees D B L + (∑i∈I,toll D B L (n i)) = cells D B L*(R+1) at dv
  change finrank k W + N*degrees (D-δ) (B-e) (L-1) +
    (∑i∈I,toll (D-δ) (B-e) (L-1) (n i-μ i)) =
    cells (D-δ) (B-e) (L-1)*(R-altitude N F+1) at dw
  have hh := LinearMap.finrank_range_add_finrank_ker J
  rw [le_antisymm hj hm] at hh
  have gg := (h.picked w).choose_spec.2.2.1
  have hp := Nat.sub_add_cancel gg
  have cq := congrArg (fun a => a*(R+1)) hp
  have cw := congrArg (fun a => cells (D-δ) (B-e) (L-1)*a)
    (show R-altitude N F+1+altitude N F=R+1 by omega)
  unfold gap
  rw [add_mul] at cq
  rw [mul_add _ _ (altitude N F),mul_comm _ (altitude N F)] at cw
  omega


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A p r : ℕ} {n : κ → ℕ}

private theorem sieve_numbers {x y z g f R r m b p₀ a c d e t i j h u s : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (ht : x+y ≤ z+g*(R+1-(m+b))) :
    c+d+(m+b)*g+s+(j+h) ≤ a+i+m*f+e+p₀ := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

theorem Data.sieve (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (M k₀ : ℕ) (hm : ∀i∈I,n i≤M) :
    altitude N F*cells (D-δ) (B-e) (L-1) + N*degrees (D-δ) (B-e) (L-1) +
    (k₀*I.card+A)*gap δ e D B L +
    (∑i∈I,toll (D+p) B L (n i+k₀+p)) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-1) (n i+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-1) (n i+p-μ i))) ≤
    N*degrees D B L + (∑i∈I,toll D B L (n i+k₀)) +
    k₀*I.card*gap δ e (D+p) B L +
    (∑i∈I,toll (D+p) B L (n i+p)) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n i+k₀+p-μ i)) := by
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*D+altitude N F+I.card*(M+k₀)+(k₀*I.card+A)
  let r := R+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(M+p)
  have hr : N*D+altitude N F+I.card*(M+k₀) ≤ R := by unfold R;omega
  have ht : N*(D+p)+altitude N F+I.card*(M+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(M+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm M k₀,Nat.mul_add I.card (M+p),mul_comm k₀]
    omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down (fun i => n i+k₀) _ _ (fun i hi => Nat.add_le_add_right (hm i hi) _) hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc (fun i => n i+p) _ _ (fun i hi => Nat.add_le_add_right (hm i hi) _) ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc (fun i => n i+k₀+p) _ _ (fun i hi => Nat.add_le_add_right (Nat.add_le_add_right (hm i hi) _) _) hu
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  have gg := h.compare w hit (by omega : N*D≤R) (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl u v z
  rw [Finset.sum_add_distrib]
  rw [add_assoc (gap _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  exact sieve_numbers (by unfold R;omega : k₀*I.card+A≤R) du dv dw gg


end Sieve
end
end
end Aster71.Plane.Cramer.Lens
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
section
open Module
set_option maxRecDepth 14000
namespace Sieve
variable {k ι κ : Type} [Field k]
    {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
    {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
    {A e N : ℕ} {v : κ → ℕ}

theorem Data.gap_plus (h : Data Γ g S T I site value F δ 1 N μ)
    (w : Room δ 1 D B L) (p : ℕ) :
    p*gap δ 1 D B L+p*cells (D-δ) (B-1) (L-1)=p*cells D B L := by
  unfold gap
  rw [←mul_add,Nat.sub_add_cancel (h.picked w).choose_spec.2.2.1]

theorem Data.rebate (h : Data Γ g S T I site value F δ 1 N μ)
    (w : Room δ 1 D B L) (ho : 2*B≤D) (hi : 2*(B-1)≤D-δ)
    (hp : D≤p) (a u : ℕ) (hu : u≤a) :
    toll D B L (a+p) + p*gap δ 1 (D+p) B L +
      toll (D+p) B L (a+p)+toll (D+p-δ) (B-1) (L-1) (a+p+p-u) ≤
    p*gap δ 1 D B L + toll (D+p) B L (a+p+p) +
      (toll (D-δ) (B-1) (L-1) (a+p-u)+toll (D+p-δ) (B-1) (L-1) (a+p-u)) +
      fee δ D B L a u := by
  have h₁ := net ho hp L a
  have h₂ := net hi (by omega : D-δ≤p) (L-1) (a-u)
  have h₃ := h.gap_plus w p
  have h₄ := h.gap_plus (w.up p) p
  rw [show D+p-δ = D-δ+p by have := w.d;omega] at h₄ ⊢
  rw [show a+p+p-u = a-u+p+p by omega,show a+p-u=a-u+p by omega]
  unfold fee
  omega

theorem Data.window (h : Data Γ g S T I site value F δ 1 132162 μ)
    (w : Room δ 1 D B L) (ho : 2*B≤D) (hi : 2*(B-1)≤D-δ)
    (hc : Cuts Γ g S T F (D+D) B L)
    (hit : ∀z∈Γ,A≤∑i∈I.filter (fun i => (g z).eval (site i)=value i),v i)
    (hμ : ∀i∈I,μ i≤v i) :
    Window I μ v (altitude 132162 F) δ D B L A := by
  have hh := h.sieve w hc hit (I.sup v) D (fun i h => le_sup h)
  have hr := Finset.sum_le_sum (s:=I) (fun i h' => h.rebate w ho hi le_rfl (v i) (μ i) (hμ i h'))
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr hh
  rw [add_mul,mul_comm D I.card] at hh
  simp only [←mul_assoc] at hr
  unfold Window
  rw [←size_eq hi,←size_eq ho,←weight_eq hi,←weight_eq ho]
  unfold gap at *
  omega
end Sieve

end
section
open MvPolynomial QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {A B : Four k}
set_option maxRecDepth 14000
theorem law_slope (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hB : B≠0)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hh : degreeOf 1 B+2≤δ) : weightedTotalDegree slope (law A B)=δ := by
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    rw [slope_eq]
    rw [law_eq] at hu
    rcases mem_union.mp (support_sub _ _ _ hu) with hv|hv
    · have h (i:Fin 4) := (monomial_le_degreeOf i hv).trans
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degree_embed B i) (le_refl _)))
      have hx := h 0
      have hv' := h 1
      simp [degreeOf_X] at hx hv'
      omega
    · have h (i : Fin 4) := (monomial_le_degreeOf i hv).trans (degree_embed A i)
      have hx : u 0≤degreeOf 1 A := h 0
      have hv' : u 1≤0 := h 1
      omega
  · rw [hδ,←law_weight ha hb hB]
    apply Finset.sup_le
    intro u hu
    refine le_trans ?_ (le_weightedTotalDegree slope hu)
    change Finsupp.weight total u ≤ _
    rw [total_eq,slope_eq]
    omega

end
end Aster71.Plane.Cramer.Lens
end
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
theorem Firm.lens_window [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (he : degreeOf 1 B+2≤δ)
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B))
    (Δ : Finset k) (hΔ : Δ⊆Γ)
    (D b L a : ℕ) (n : α→ℕ)
    (hd : δ≤D) (hb : 1≤b) (hl : 1≤L) (ho : 2*b≤D) (hi : 2*(b-1)≤D-δ)
    (hcap : 2*(2*194310)^2*(D+D+3*b*δ+2*δ*L)<Δ.card)
    (hn : ∀i∈I, μ i≤n i)
    (hv : ∀z∈Δ, a≤∑i∈I.filter (fun i => (g z).eval (site i)=value i),n i) :
    Lens.Window I μ n (altitude 132162 (law A B)) δ D b L a := by
  obtain ⟨q,_⟩ := h.sieve_data hδ hμ
  have hw : Lens.Sieve.Data Δ g S T I site value (law A B) δ 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hδ he,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,fun z hz => h.degrees z (hΔ hz),fun z hz => q.zero z (hΔ hz)⟩
  refine hw.window ⟨hd,hb,hl,by omega,by omega⟩ ho hi ?_ hv hn
  intro G hG hg
  refine mixed_force h.size (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hΔ hz)))
    h.sites (h.inj.mono fun _ hz => hΔ hz) (fun z hz => h.degrees z (hΔ hz))
    S T A B δ h.num.2 h.den.2 (by omega) (by omega) (fun z hz => h.equation z (hΔ hz))
    (fun z hz => h.reg z (hΔ hz)) h.live h.reduced (D+D) b L ?_ G ?_ hg
  · rw [show D+D+b*δ+2*δ*(L+b)=D+D+3*b*δ+2*δ*L by ring]
    exact hcap
  intro u hu
  have := hG u hu
  omega

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
