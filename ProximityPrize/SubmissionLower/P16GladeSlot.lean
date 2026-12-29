import ProximityPrize.SubmissionLower.P16GladeYield
import ProximityPrize.SubmissionLower.P16LilyNotesS2
import ProximityPrize.SubmissionLower.P16SeventhPlane
import ProximityPrize.SubmissionLower.P16LinearMotion107
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16GlenRapid
import ProximityPrize.SubmissionLower.P16BeechNotesS2

set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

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

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem three_size (ha : Station H v) (hw : wt=7 ∨ wt=6 ∧ endWeight H=1) :
    3≤v ∧ v≤wt := by
  obtain ⟨⟨a,b,c⟩,hl,rfl,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  have hc : Finsupp.weight Clipped.tag x ≤ endWeight H := Finset.le_sup hx
  rw [Clipped.tag_eq] at hc
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl ⊢
  omega

theorem two_peak (hn : H≠0) (hu : wt=6) (hr : endWeight H=2) : Station H 2 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Clipped.tag)
  change endWeight H = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Clipped.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inl ?_)⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem three_peak (hn : H≠0) (hu : wt=6) (hf : tp=3) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [DoubleCut.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inr ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem seven_peak (hn : toE H≠0) (hu : wt=7) (hq : bw=7) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Banner.scale)
  change bw = Banner.tail x at he
  rw [Raw.base_support] at hx
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Banner.tail_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inl ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem lone_seven (ha : Station H 7) (hu : wt=7) (hc : Ceiling H wt 7) :
    Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1 := by
  constructor
  · intro x hx
    rw [Raw.base_support] at hx
    have ht : ord x ≤ wt := Finset.le_sup hx
    rcases le_or_gt (ord x) 6 with ht'|ht'
    · exact .inl ht'
    right
    have hh := hc (triplet x) (by rw [triplet_load];omega) (pencil_ne hx)
    simp only [triplet,Slot.size] at hh
    rw [ord_eq] at ht
    omega
  obtain ⟨⟨a,b,c⟩,hl,hs,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  refine le_trans ?_ (MvPolynomial.le_degreeOf_of_mem_support 1 (s:=x) (by rw [Raw.base_support]; exact hx))
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl hs
  omega

end Pine71.Swell
end
end
