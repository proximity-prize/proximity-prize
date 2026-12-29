import ProximityPrize.SubmissionLower.Linear107
import ProximityPrize.SubmissionLower.Quad107

set_option Elab.async false
-- Source module Switch107
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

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


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

inductive Ready14 (b u r t g i j : ℕ) : Prop where
  | fixed (h : Aster71.Step14.Covered ⟨b,u,r,t,0,0⟩ g i j)
  | pair (h₁ : Aster71.Step14.Covered ⟨b,u,r,t,1,0⟩ g i j) (h₂ : Aster71.Step14.Covered ⟨b,u,r,t,2,0⟩ g i j)
  | both (ht : t=1) (hb : b≤13) (h₁ : Aster71.Step14.Covered ⟨b,u,r,t,1,1⟩ g i j) (h₂ : Aster71.Step14.Covered ⟨b,u,r,t,1,2⟩ g i j)
    (h₃ : Aster71.Step14.Covered ⟨b,u,r,t,2,1⟩ g i j) (h₄ : Aster71.Step14.Covered ⟨b,u,r,t,2,2⟩ g i j)

theorem Ready14.get (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (h : Ready14 H.totalDegree (Raw.index H) r t v i j) :
    ∃ gap parity : ℕ, Means ρ fam E H (data14 H r t gap parity) ∧
      (parity=1 → H.totalDegree≤13 ∧ summit H%2=0) ∧
      (parity=2 → H.totalDegree≤13 ∧ summit H%2=1) ∧
      (t=2 → parity=0) ∧
      Aster71.Step14.Covered (data14 H r t gap parity) v i j := by
  have hsplit : ∃ gap : ℕ, (gap=1 ∨ gap=2) ∧ ∀ p, Means ρ fam E H (data14 H r t gap p) := by
    by_cases hg : twoSpare14 ρ fam E H
    · exact ⟨1,Or.inl rfl,fun _ => ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hh.large,fun _ => hg⟩⟩
    have hv : 250219999999999998 < (hits fam jets H).card := by
      have hs := card_filter_add_card_filter_not (s:=fam.labels)
        (fun z => eval (jets z) (toE H) = 0)
      rw [←g.seed.count] at hs
      unfold twoSpare14 at hg
      unfold hits locus
      clear * - hg hs
      omega
    exact ⟨2,Or.inr rfl,fun _ => ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h => by cases h⟩⟩
  obtain ⟨gap,hg,hm⟩ := hsplit
  cases h with
  | fixed h => exact ⟨0,0,Means.standard hh rfl,by omega,by omega,by omega,h⟩
  | pair h₁ h₂ =>
    refine ⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₂
  | both ht hb h₁ h₂ h₃ h₄ =>
    by_cases he : summit H%2=0
    · refine ⟨gap,1,hm 1,fun _ => ⟨hb,he⟩,by omega,by omega,?_⟩
      rcases hg with rfl|rfl
      · exact h₁
      exact h₃
    refine ⟨gap,2,hm 2,by omega,fun _ => ⟨hb,by omega⟩,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₂
    exact h₄

theorem pairDegree14 (H : Form k) : Bevel.topPair H≤H.totalDegree := by
  refine Finset.sup_le fun x hx => ?_
  refine le_trans ?_ (show x.degree≤H.totalDegree from le_totalDegree hx)
  rw [DoubleCut.tag_eq,deg_eq]
  omega

theorem pairHigh14 (hi : Raw.index H≤7) : Bevel.topPair H≤3 := by
  refine Finset.sup_le fun x hx => ?_
  have h : ord x≤Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw [ord_eq] at h
  rw [DoubleCut.tag_eq]
  omega

theorem noMixed14 {F : MvPolynomial Coord E} (hu : idx F=7) (ht : Clipped.endWeight F≤1)
    (hm : pderiv 2 (pderiv 3 F)=0) : Banner.width F≤6 := by
  refine Finset.sup_le fun x hx => ?_
  have h : ord x≤7 := (Koala73.Loom.highest Fin.val F _ hx).trans hu.le
  have h' : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag F _ hx).trans ht
  rw [Clipped.tag_eq] at h'
  rw [ord_eq] at h
  change Banner.tail x≤6
  rw [Banner.tail_eq]
  by_contra! hhigh
  have he : x 3=1 ∧ x 2=2 := by omega
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp [Finsupp.single_apply] at he
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
  have hz : z 3=0 ∧ z 2=1 := by
    simp [Finsupp.single_apply] at he
    omega
  have hzero := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hm
  have hunit : (1:E)+1 ≠ 0 := by
    rw [one_add_one_eq_two]
    exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide : (3:Coord)≠2),
    hz.1,hz.2,add_zero,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
end Aster71.Swell
end
end

-- Source module Structural107
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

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


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

theorem priceSeven14 (hb : 9≤b) (ht : b≤13) :
    566000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7 : ℚ) := by
  have h : 566000000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
      720*income b 7+566000000000000*180*(3*5^3) := by
    interval_cases b <;> decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh

theorem smallSeven14 (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hu : Raw.index H=7) (hb : 9≤H.totalDegree) (ht : H.totalDegree≤13)
    (he : Clipped.endWeight H≤1) (hd : pderiv 2 (pderiv 3 (toE H))=0) : False := by
  obtain ⟨table⟩ := g.table
  have he' : Clipped.endWeight (toE H)≤1 := (Clipped.base_top _).le.trans he
  have hf := hh.full.graph_countC_five table (hh.toAtom.short g.seed)
    (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
    (by decide) (by decide) he' hd (by omega) (by omega)
    (show firstCost (↑(H.totalDegree-1:ℕ)) 5 ≤ firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
  rw [hu] at hf
  apply hh.large.not_ge
  rw [hu]
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSeven14 hb ht))

theorem priceGate14 (h : (u=5 ∧ b=15) ∨ (u=6 ∧ 2≤b ∧ b≤17) ∨ (u=7 ∧ 9≤b ∧ b≤17)) :
    floorCash u≤cash b u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
  · decide +kernel
  · interval_cases b <;> decide +kernel
  interval_cases b <;> decide +kernel

theorem Trace.routeQuad14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hd : 620<D.natDegree)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H≤7) (ht : Clipped.endWeight H=2)
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j) : False := by
  obtain ⟨gap,p,hm,_,_,hp,hc⟩ := hc.get g hh
  obtain rfl := hp rfl
  obtain ⟨sheet,x,h₁,h₂,hc⟩ := hc _ hl hr
  exact τ.quad14 g hh hd hgate hu ht rfl (pairHigh14 hu) hs hm hc h₁ h₂

theorem Trace.routeLin14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hd : 620<D.natDegree)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 v i j) : False := by
  obtain ⟨gap,p,hm,hE,hO,_,hc⟩ := hc.get g hh
  obtain ⟨sheet,x,h₁,h₂,hc⟩ := hc _ hl hr
  exact τ.lin14 g hh hd hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂

inductive PlainReady14 (b u g i j : ℕ) : Prop where
  | fixed (h : Aster71.Step14.Covered ⟨b,u,3,0,0,0⟩ g i j)
  | pair (h₁ : Aster71.Step14.Covered ⟨b,u,3,0,1,0⟩ g i j)
      (h₂ : Aster71.Step14.Covered ⟨b,u,3,0,2,0⟩ g i j)
  | crest (h : ∀ d, b+g ≤ d+u → d≤b → Aster71.Step14.Covered ⟨b,u,3,0,0,d⟩ g i j)

theorem Trace.routePlain14 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hd : 620<D.natDegree)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hcase : (Raw.index H=5 ∧ H.totalDegree=15) ∨ (Raw.index H=7 ∧ 14≤H.totalDegree ∧ H.totalDegree≤17))
    (ht : Clipped.endWeight H≤1)
    (hw : 3≤Banner.width (toE H) ∧ Banner.width (toE H)≤6)
    (hs : topSlope H=H.totalDegree+v)
    (hl : i≤ altitude (131071+D.natDegree) H) (hr : altitude (131071+D.natDegree) H<j)
    (hc : PlainReady14 H.totalDegree (Raw.index H) v i j) : False := by
  have finish (gap p : ℕ) (hm : Means ρ fam E H (data14 H 3 0 gap p))
      (hp : p=0 ∨ 3≤p)
      (hcre : 3≤p → ∃ y∈H.support, Finsupp.weight slope y=topSlope H ∧ y.degree=p)
      (cv : Aster71.Step14.Covered (data14 H 3 0 gap p) v i j) : False := by
    obtain ⟨sheet,x,h₁,h₂,hc⟩ := cv _ hl hr
    exact τ.plain14 g hh hd hgate hcase ht hw hs hm hp hcre hc h₁ h₂
  cases hc with
  | fixed cv => exact finish 0 0 (Means.standard hh rfl) (Or.inl rfl) (by omega) cv
  | pair h₁ h₂ =>
    by_cases hg : twoSpare14 ρ fam E H
    · refine finish 1 0 ⟨?_,fun _ => hg⟩ (Or.inl rfl) (by omega) h₁
      simpa [data14,Info.lane,Affine.lane,Affine.budget] using hh.large
    have hv : 250219999999999998 < (hits fam jets H).card := by
      have hs := card_filter_add_card_filter_not (s:=fam.labels)
        (fun z => eval (jets z) (toE H) = 0)
      rw [←g.seed.count] at hs
      unfold twoSpare14 at hg
      unfold hits locus
      clear * - hg hs
      omega
    refine finish 2 0 ⟨?_,fun h => by cases h⟩ (Or.inl rfl) (by omega) h₂
    simpa [data14,Info.lane,Affine.lane,Affine.budget] using hv
  | crest cv =>
    obtain ⟨y,hy,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
      (fun z => Finsupp.weight slope z)
    have ht' : Finsupp.weight slope y=topSlope H := he.symm
    have hd' : y.degree ≤ H.totalDegree := le_totalDegree hy
    have hw' : Contact.ord y ≤ Raw.index H := Finset.le_sup (f:=fun z : Shape => Contact.ord z) hy
    have hmin : H.totalDegree+v≤y.degree+Raw.index H := by
      clear * - ht' hw' hs
      rw [slope_eq] at ht'
      rw [Contact.ord_eq] at hw'
      omega
    have hn : 3≤y.degree := by clear * - hmin hcase; omega
    exact finish 0 y.degree (Means.standard hh rfl) (Or.inr hn) (fun _ => ⟨y,hy,ht',rfl⟩)
      (cv y.degree hmin hd')
end Aster71.Swell
end
end
