-- PairContact
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
variable {p q : ℕ}

theorem Precision.times (h : Precision α β H i) (g : Precision α β G j) :
    Precision α β (H*G) (i+j) := by
  constructor
  · rw [map_mul,pow_add]
    exact mul_dvd_mul h.divides g.divides
  · rw [h.cancel,show i+j+1-i=j+1 by omega]
    exact g.next

theorem Meter.pick_exact {μ : I → ℕ} {δ : ℕ}
    (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : ∀ i, μ i ≤ H.totalDegree+Raw.index H)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    ∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬H ∣ F ∧ congruent (grid ρ) (word ρ fam) (fun i => m-e*μ i) H F := by
  apply quotient_pick (δ:=δ) (r₀:=fun i => m-e*μ i)
  · intro i
    obtain ⟨t,ht,hb⟩ := hm.high
    have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.size hm.width (hμ i) hb (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d (limitAt d (altitude d H) m e)) phys_le
    have hl := hm.localFee (μ i) (hu i)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    exact Nat.le_of_add_le_add_right (hh.trans hl)
  · rw [IRSProfile.card_index]
    exact hg

def pairDepth (d B m e : Nat) :=
  limitAt d (d*B) m e / 178324 + 1

theorem pairDepth_of_altitude {d B L m e x : Nat} (hL : d*B ≤ L)
    (hx : x < limitAt d L m e) : x < pairDepth d B m e * 178324 := by
  have h : x < limitAt d (d*B) m e := Nat.lt_of_lt_of_le hx (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left e (Nat.sub_le_sub_right (Nat.add_le_add_right hL 178324) d)) _)
  unfold pairDepth
  omega

def PairBudget (d b u n c v a w m : ℕ) :=
  Below b u (a+c+b) (w+v+u) n ∨ Tight d b u n (a+c) (w+v) (m+(c+v))

instance : Decidable (PairBudget d b u n c v a w m) := by
  unfold PairBudget
  infer_instance

theorem component_forced (h : Rich fam jets R H n) (g : Concrete k fam jets)
    (hr : Seed fam jets R)
    (hc : IsRelPrime H G) (hb : F ∈ box k a w w)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (ht : altitude d F < m*178324)
    (hu : altitude d G < (G.totalDegree+Raw.index G)*178324)
    (hs : PairBudget d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) a w m)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) (H*G) = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G)) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) : H ∣ F := by
  by_contra hn
  have hg : G ∈ box k G.totalDegree (Raw.index G) (Raw.index G) :=
    full_box.mpr ⟨le_rfl,le_rfl⟩
  have hn' : ¬ H ∣ F*G := fun hd => hn (hc.dvd_of_dvd_mul_right hd)
  have hz' : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) (F*G) = 0 := by
    intro z h1 h2 h3
    rw [map_mul,mul_eq_zero]
    by_cases h4 : eval (state ((fam.g z).map ρ)) G = 0
    · exact Or.inr h4
    left
    apply hz _ h1
    · rw [map_mul,h2,zero_mul]
    · rw [pderiv_mul,map_add,map_mul,map_mul,h2,zero_mul]
      simpa using mul_ne_zero h3 h4
  rcases hs with hs|hs
  · exact hs.sound.not_ge (regular_section h g.toSetup (mul_box hb hg) hn' hz').le
  have hm : altitude d (F*G) < (m+(G.totalDegree+Raw.index G))*178324 := by
    rw [altitude_mul hF hG, add_mul]
    exact Nat.add_lt_add ht hu
  exact tight_section h g hr (mul_box hb hg) hn' hz' hm hs

structure JointCertificate (d b u n c v p : ℕ) : Prop where
  left : Below b u (251+b) (109+u) n
  right : Below c v (251+c) (109+v) p
  supply : ∀ L : ℕ,d*(b+c) ≤ L → L ≤ (b+c+(u+v))*178324 →
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      PairBudget d b u n c v a w (pairDepth d (b+c) m e) ∧ PairBudget d c v p b u a w (pairDepth d (b+c) m e)

theorem joint_reject (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (hs : JointCertificate d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
    (hd : d ≤ 132078) (hf : Fits fam d) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178324 ≤ altitude d H
  · exact hs.left.sound.not_ge (tall_cost h src ht hd hf).le
  by_cases hv : (G.totalDegree+Raw.index G)*178324 ≤ altitude d G
  · exact hs.right.sound.not_ge (tall_cost g src hv hd hf).le
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  have he := altitude_mul h0 g0 d
  have hge := altitude_degree d (mul_ne_zero h0 g0)
  rw [hdg] at hge
  obtain ⟨a,w,m,e,δ,hm,hg,hs₁,hs₂⟩ := hs.supply _ hge (by omega)
  rw [←hdg,←hix] at hm hg
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose ν₀ hν using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  have hu (i : I) : μ i+ν₀ i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hν i).divides
    omega
  obtain ⟨F,hF,hn,hr⟩ := hm.pick_exact (μ:=fun i => μ i+ν₀ i)
    (fun i => (hμ i).times (hν i)) hu hg
  have h0' : F ≠ 0 := fun he => hn (he ▸ dvd_zero (H*G))
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0'
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  have hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) (H*G) = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G)) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0 := by
    intro z hz h₁ h₂
    obtain ⟨s,hs,ht⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hf z hz))
      ht hs (fun i => (hμ i).times (hν i)) hr h₁ h₂ hh
  have hc' : IsRelPrime H G := by
    apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
    exact fun he => (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ he)
  obtain ⟨q⟩ := src.table
  have hF := pairDepth_of_altitude hge hh
  have ha := component_forced h q src.seed hc' hb h0' g0 hF (lt_of_not_ge hv) hs₁ hz
  have ht := component_forced g q src.seed hc'.symm hb h0' h0 hF (lt_of_not_ge ht) hs₂ (by rw [mul_comm G];exact hz)
  exact hn (hc'.mul_dvd ha ht)
end Aster71.Contact
end
