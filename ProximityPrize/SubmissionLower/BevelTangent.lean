import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc033

set_option linter.all false
set_option Elab.async false

section UnitBevelTangent
-- PairContact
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

theorem component_forced (h : Rich fam jets R H n) (g : Setup fam jets)
    (hc : IsRelPrime H G) (hb : F ∈ box k a w w)
    (hs : Below H.totalDegree (Raw.index H)
      (a+G.totalDegree+H.totalDegree) (w+Raw.index G+Raw.index H) n)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) (H*G) = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G)) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) : H ∣ F := by
  by_contra hn
  have hg : G ∈ box k G.totalDegree (Raw.index G) (Raw.index G) :=
    full_box.mpr ⟨le_rfl,le_rfl⟩
  have hn' : ¬ H ∣ F*G := fun hd => hn (hc.dvd_of_dvd_mul_right hd)
  refine hs.sound.not_ge (regular_section h g (mul_box hb hg) hn' ?_).le
  intro z h1 h2 h3
  rw [map_mul,mul_eq_zero]
  by_cases h4 : eval (state ((fam.g z).map ρ)) G = 0
  · exact Or.inr h4
  left
  apply hz _ h1
  · rw [map_mul,h2,zero_mul]
  · rw [pderiv_mul,map_add,map_mul,map_mul,h2,zero_mul]
    simpa using mul_ne_zero h3 h4

structure JointCertificate (d b u n c v p : ℕ) : Prop where
  left : Below b u (247+b) (106+u) n
  right : Below c v (247+c) (106+v) p
  supply : ∀ L : ℕ,d*(b+c) ≤ L → L ≤ (b+c+(u+v))*178344 →
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      Below b u (a+c+b) (w+v+u) n ∧ Below c v (a+b+c) (w+u+v) p

theorem joint_reject (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (hs : JointCertificate d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
    (hd : d ≤ 132078) (hf : Fits fam d) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H
  · exact hs.left.sound.not_ge (tall_cost h src ht hd hf).le
  by_cases hv : (G.totalDegree+Raw.index G)*178344 ≤ altitude d G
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
  have ha := component_forced h q.toSetup hc' hb hs₁ hz
  have ht := component_forced g q.toSetup hc'.symm hb hs₂ (by rw [mul_comm G];exact hz)
  exact hn (hc'.mul_dvd ha ht)
end Aster71.Contact
end
end UnitBevelTangent

section UnitBevelRows
-- PairArchive
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Banner
open Finset Module MvPolynomial Raw
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}

variable {π : Labels k →ₗ[k] Labels k}

variable {j : ℕ} {α β : k}
theorem local_bound [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : j ≤ H.totalDegree+Raw.index H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w w d n).map
      (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    h.size h.width hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w w d n) phys_le
  have hl := h.localFee j hH
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)

variable [Fintype ι]
theorem pair_reserve [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : ∀ i,μ i ≤ H.totalDegree+Raw.index H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w w d n ≤ 262144*δ+finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => local_bound h (hH i) (hp i) d n

theorem pair_archive (hh : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserve pin msg μ H a w d n)+
        finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
      finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
    (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
  have h₄ := h₃ (fun P hP => stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
  have h₅ := h₄ hh
  rw [←palette_dim]
  exact h₅

variable [CharP k 2130706433]
theorem pair_surplus (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := pair_reserve hM hh hf hc (131071+h) (n+h*a)
  have h₆ := pair_archive hcan hD hM.size hM.width hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem pair_witness (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : Raw.altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ 0 <
      credit l a w H.totalDegree (Raw.index H) n (Raw.altitude (131071+D.natDegree) H) D.natDegree) :
    ∃ P ∈ archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
      (n+D.natDegree*a), ¬LC H ∣ P := by
  let V := archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree) (n+D.natDegree*a)
  have h := pair_surplus hh hcan hD ha hw hl hp hf hc hM hn hg
  rw [Nat.mul_zero,zero_add] at h
  by_contra! hp
  have hs := layer_stop (V:=V) (H:=H) (r:=0) archive_le (fun P hP => hp P hP.1)
  rw [layer_start archive_le] at hs
  exact h.not_ge hs

theorem cancel_pair_pole (hH : Raw.Atom R H) (hG : Raw.Atom R G) (hD : D ≠ 0) (P : Labels k) :
    LC (H*G) * P ∈ atPole D a ↔ P ∈ atPole D a := by
  rw [map_mul,mul_assoc,pole_cancel hH hD,pole_cancel hG hD]

theorem archive_factor (hh : H ≠ 0) (hg : G ≠ 0)
    (ha : H.totalDegree+G.totalDegree≤a) (hw : Raw.index H+Raw.index G≤w)
    (hP : P ∈ archive pin msg μ (H*G) D π l a w d n) :
    P ∈ archive pin msg μ H D π l a w d n := by
  obtain ⟨hb,Q,hq,he⟩ := in_archive.mp hP
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hb,LC G*Q,?_,?_⟩
  · intro F hF
    obtain ⟨h₁,h₂⟩ := in_reserve.mp hF
    refine in_reserve.mpr ⟨h₁,fun i => ?_⟩
    obtain ⟨W,hW⟩ := h₂ i
    exact ⟨G*W,by rw [←mul_assoc];exact hW⟩
  · rw [totalDegree_mul_of_isDomain hh hg,Raw.index_mul hh hg,←Nat.sub_sub,←Nat.sub_sub] at hq
    exact stretch (H:=G) (full_box.mpr ⟨le_rfl,le_rfl⟩) (by omega) (by omega) hq
  · rwa [←mul_assoc,←map_mul]
end Aster71.Banner
end
end UnitBevelRows

section UnitBevelTotals
-- PairLayer
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

variable {η : ι → ℕ} {t : ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem stair_cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hhp z i he
  have hg := label_grid hp z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*(μ j+η j)) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  let ϑ := δ+(t-∑ i ∈ J,η i)
  have hx₀ : (∑ i ∈ J,(μ i+η i))+ϑ=altitude d H+t+γ := by
    have hh := ctx.mass
    rw [sum_add_distrib]
    unfold ϑ
    omega
  have hh := Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
  have hv' := Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
  exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
    (sum_shortfall J (fun i => μ i+η i) e m)
    (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem stair_here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem stair_triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    project k φ T ∈ touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  rw [touch_iff,label_coeff,germ_iff]
  exact ctx.stair_here hz hφ hh he hd hz' hs hc hr hp hhp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end
end UnitBevelTotals

section UnitHingeBalance
-- PairMotion
set_option autoImplicit false

section PairMotion
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

variable {η : ι → ℕ} {t : ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem joint_cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have hs₁ : T ∈ retain H l a w d b r := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add]
    exact in_ceiling.mpr ⟨T,archive_le hp,by rw [sub_self];exact dvd_zero _⟩
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hs₁ z i he
  have hg := label_grid hp z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*(μ j+η j)) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  let ϑ := δ+(t-∑ i ∈ J,η i)
  have hx₀ : (∑ i ∈ J,(μ i+η i))+ϑ=altitude d H+t+γ := by
    have hh := ctx.mass
    rw [sum_add_distrib]
    unfold ϑ
    omega
  have hh := Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
  have hv' := Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
  exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
    (sum_shortfall J (fun i => μ i+η i) e m)
    (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem joint_here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.joint_cancel hl hd hz' hs hc hr hp hm hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem joint_triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    project k φ T ∈ touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  rw [touch_iff,label_coeff,germ_iff]
  exact ctx.joint_here hz hφ hh he hd hz' hs hc hr hp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end
end PairMotion

section PairStair
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {μ bdr : ℕ → ℕ}

theorem stair [Module.Finite k V] (hz : faithful H E z) (hv : V≤physically k l a w d n)
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
    (hV : ∀ P ∈ V,z P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),μ t*bdr t ≤ c)
    (hx : ∀ t≤w,∀ y ∈ fleet E z (layer V H l a w d n (bdr t)),y ∈ cap (t+1) → y=0) :
    finrank k V ≤ (l+1)*c+finrank k (layer V H l a w d n (bdr w)) ∧
      ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P := by
  have hr : ∀ t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*μ t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have ht := layer_bill (V:=V) hz (fun r (_ : r < bdr w) => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv] at ht
  exact ⟨ht.trans (Nat.add_le_add_right hh _),hs⟩

theorem product_stop [Module.Finite k V] {U W : Submodule k (Labels k)}
    (hv : V≤physically k l a w d n) (hu : U≤V) (hw : W≤U)
    (ht : IsRelPrime H G)
    (hx : finrank k V ≤ (l+1)*c+finrank k U ∧ ∀ P ∈ U,LC H ∣ P)
    (hy : finrank k U ≤ (l+1)*e+finrank k W ∧ ∀ P ∈ W,LC G ∣ P) :
    finrank k V ≤ (l+1)*(c+e)+(l+1)*columns (a-(H*G).totalDegree) (w-Raw.index (H*G))
      (w-Raw.index (H*G)) d (n-Raw.altitude d (H*G)) := by
  have hz : ∀ P ∈ layer W (H*G) l a w d n 0,LC (H*G) ∣ P := by
    intro P hP
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    exact fun i => ht.mul_dvd ((Polynomial.C_dvd_iff_dvd_coeff H P).mp (hx.2 P (hw hP.1)) i)
      ((Polynomial.C_dvd_iff_dvd_coeff G P).mp (hy.2 P hP.1) i)
  have he := hw.trans (hu.trans hv)
  have hb := layer_stop he hz
  rw [layer_start he] at hb
  rw [Nat.mul_add,add_assoc]
  exact hx.1.trans (Nat.add_le_add_left (hy.1.trans (Nat.add_le_add_left hb _)) _)
end Aster71.Banner
end
end PairStair
end UnitHingeBalance

section UnitHingeFast
-- PairTrace
set_option autoImplicit false

section PairTrace
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

def visible (H G : MvPolynomial Coord E) (J : K → Coord → E) (Z₀ : Finset K) :=
  (clearSet H J Z₀).filter fun z => eval (J z) G ≠ 0

theorem Trace.stair (τ : Trace ρ fam D S) (hu : Raw.index H ≤ 8)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b)
    (hy : y ∈ fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
    (hz : z ∈ visible (toE H) (toE G) jets (hits fam jets H))
    (h₁ : 47273*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz₀,hg⟩ := mem_filter.mp hz
  obtain ⟨hz',hr⟩ := mem_filter.mp hz₀
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hm : (∑ i ∈ J, η i) ≤ altitude (131071+D.natDegree) G := by
    refine (roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
      (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
    exact fun i hi => read_order (ctx.hits i hi) (hη i).divides
  have he : b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
      (178344-(131071+D.natDegree))) = m*J.card+D.natDegree*a := by
    rw [hb,hc,←Nat.add_sub_assoc ha.1]
    unfold limitAt
    have := ha.fee
    omega
  apply (show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
    Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  exact ctx.stair_triangle hne hzero hu hε τ.nonzero (dvd_mul_left ..)
    (fun i _ => τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂

end Aster71.Swell
end
end PairTrace

section PairSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {G : MvPolynomial Coord E}

def Allows (b u c v n p : ℕ) :=
  720*(1000000*(p+4))+Tests.fee b u b u+Tests.fee b u c v≤720*n

instance : Decidable (Allows b u₁ c a n p) := by unfold Allows;infer_instance

theorem visible_price (hh : Full family J H b u₁ I₀) (g : Setup family J)
    (hf : G ∈ flat.frame E c a) (hn : ¬ H ∣ G)
    (ha : Allows b u₁ c a n p) (hi : n<I₀.card) :
    1000000*((p:ℚ)+4)<(visible H G J I₀).card := by
  have hs := hh.singular g
  let T := (clearSet H J I₀).filter fun z => eval (J z) G=0
  have ht : (T.card:ℚ) ≤ slice b u₁ c a := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      exact slice_pos hh.low hh.small c a
    have sub : T ⊆ I₀ := (filter_subset _ _).trans (filter_subset _ _)
    exact (hh.restrict sub h).intersection g hf hn (fun z hz => (mem_filter.mp hz).2)
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have hd : (T.card:ℚ)+(visible H G J I₀).card=(clearSet H J I₀).card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=clearSet H J I₀)
      (fun z => eval (J z) G=0)
  have hq : 720*(1000000*((p:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)+
      Tests.fee b u₁ c a≤720*(n:ℚ) := by unfold Allows at ha; exact_mod_cast ha
  rw [fee_eq,fee_eq] at hq
  unfold Layers.discard at hs
  linarith only [hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi : (n:ℚ)<I₀.card)]

def plainHorizontal (b u : ℕ) := if u=5 then max 4 (b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def admitted (_b u : ℕ) := 3≤u ∧ u≤8

instance : Decidable (admitted b u₁) := by unfold admitted;infer_instance

theorem admitted.bounds (hp : admitted b u₁) :
    3≤u₁ ∧ 0<vertical u₁ ∧ vertical u₁<plainHorizontal b u₁ ∧
    b-1≤plainHorizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧
      (u₁≠5 → 2*(b-1)≤plainHorizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁) := by
  unfold admitted at hp
  unfold plainHorizontal vertical
  split <;> omega

def plainPrice (b u a w : ℕ) : ℚ :=
  117445^2 * Census.mixed (plainHorizontal b u) (vertical u) b u a w

theorem Tile.plain_eq (hx : Tile B₁ (plainHorizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ (117445^2) a w = plainPrice b u₁ a w := by
  unfold ticket Aster71.Layers.charge plainPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem ordinary_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : admitted b u₁) (hx : Tile B₁ (plainHorizontal b u₁) (vertical u₁))
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117445:ℚ)^2/6^2) (117445/6) := by
  obtain ⟨_,_,_,hs,_,hg⟩ := hp.bounds
  have hm := h.model hx.toRoom
  by_cases hu : u₁=5
  · subst u₁
    obtain ⟨ha,hb⟩ := simple_surface hm g hx hs h.inside h.vanishes he
    refine ⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
    · simpa using card_pos.mpr h.nonempty
  obtain ⟨h₃,h₄⟩ := hg hu
  have hB : Band B₁ H b u₁ (plainHorizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  exact hB.unit g.rates (by decide) hj h.vanishes h.nonempty

theorem plain_select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : 1000000*((p:ℚ)+4)<I₀.card) (hp : admitted b u₁)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*1*(k+1))
    (hslant : ∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((p:ℚ)+4) < shared l k μ τ (plainPrice b u₁ a w)
      (plainPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨hu₀,hv₀,hs,_,_,_⟩ := hp.bounds
  obtain ⟨B,hB⟩ := tile hv₀ hs
  have hT := ordinary_rates hh g hp hB he
  obtain ⟨v,hSet⟩ := has_setting (A₀:=((117445:ℚ)^2)) (l₀:=6) hφ hf
    (hh.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  have hv := Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside he))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.plain_eq,hB.plain_eq] at hsum
  exact lt_of_lt_of_le hn hsum

end Aster71.Swell
end
end PairSample
end UnitHingeFast

section UnitHingeBase
-- PairPrefix
set_option autoImplicit false

section PairPrefix
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}

theorem volume_twice (ha : w≤a) (t : ℕ) :
    2 * vol a w t = (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
  rw [←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),
    ←mul_sum,ascending,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]

theorem volume_prefix (ha : w≤a) (j : ℕ) :
    (strip a w j).card = ∑ t ∈ range j,vol a w t := by
  induction j with
  | zero => simp [strip]
  | succ j ih =>
    have h := row_split a w 0 j
    rw [slices,ite_eq_left (Nat.zero_le j),Nat.sub_zero,volume ha] at h
    rw [sum_range_succ,←ih]
    exact h

theorem strip_all (ha : w≤a) : (strip a w (w+1)).card=massFast a w := by
  rw [←mass_fast ha,sizeBox]
  refine congrArg Finset.card (filter_true_of_mem ?_)
  intro x hx
  rw [tail_eq]
  rw [entry,ord_eq] at hx
  omega

/-- Four times the total volume in q complete groups of six rows.
The remaining width is u and x is twice the total degree plus one minus the width. -/
def periodTotal (q u x : ℕ) :=
  (Nat.mul q (Nat.add (Nat.add (Nat.add (Nat.mul x (Nat.add (Nat.add (Nat.mul q (Nat.add (Nat.add (Nat.mul 12 q) (Nat.mul 6 u)) 21)) (Nat.mul 4 u)) 9)) (Nat.mul q (Nat.add (Nat.add (Nat.mul q (Nat.add (Nat.add (Nat.mul 6 q) (Nat.mul 4 u)) 20)) (Nat.mul 7 u)) 21))) (Nat.mul 3 u)) 7))

def periodTail (q u x r : ℕ) :=
  let y := (Nat.mul (Nat.mul (Nat.add u 1) (Nat.add q 1)) (Nat.add x (Nat.add q 1)))
  let y1 := (Nat.add y (Nat.mul (Nat.mul u q) (Nat.add (Nat.add x 1) q)))
  let y2 := (Nat.add y1 (Nat.mul (Nat.mul (Nat.sub u 1) (Nat.add q 1)) (Nat.add x (Nat.add q 1))))
  let y3 := (Nat.add y2 (Nat.mul (Nat.mul (Nat.sub u 2) (Nat.add q 1)) (Nat.add (Nat.add x 1) (Nat.add q 1))))
  let y4 := (Nat.add y3 (Nat.mul (Nat.mul (Nat.sub u 3) (Nat.add q 1)) (Nat.add x (Nat.add q 1))))
  match r with
  | 0 => y
  | 1 => y1
  | 2 => y2
  | 3 => y3
  | 4 => y4
  | _ => (Nat.add y4 (Nat.mul (Nat.mul (Nat.sub u 4) (Nat.add q 1)) (Nat.add (Nat.add x 1) (Nat.add q 1))))

def prefixMass (a w j : ℕ) :=
  let q := (Nat.div j 6)
  let u := (Nat.sub w (Nat.mul 6 q))
  let x := (Nat.sub (Nat.add (Nat.mul 2 a) 1) w)
  Nat.div (Nat.add (periodTotal q u x) (Nat.mul 2 (periodTail q u x (Nat.mod j 6)))) 4

private theorem use_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem use_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem use_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem use_div (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem use_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

private def rowTerm (q u x r : ℕ) :=
  let k := if r=1 then q else q+1
  (u+1-r)*k*(x+r%2+k)
private theorem period_row (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    2*vol a w (6*q+r) = rowTerm q (w-6*q) (2*a+1-w) r := by
  have hn : num (6*q+r) = (if r=1 then q else q+1) := by
    unfold num
    split <;> omega
  rw [volume_twice ha, hn, show w+1-(6*q+r) = w-6*q+1-r by omega,
    show (6*q+r)%2=r%2 by omega,
    show 2*a+1+r%2+(if r=1 then q else q+1)-w =
      2*a+1-w+r%2+(if r=1 then q else q+1) by omega]
  rfl

private def periodSum (a w j : ℕ) := 4 * ∑ t ∈ range j, vol a w t

private theorem period_step (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    periodSum a w (6*q+(r+1)) = periodSum a w (6*q+r) +
      2*rowTerm q (w-6*q) (2*a+1-w) r := by
  rw [← Nat.add_assoc, periodSum, periodSum, sum_range_succ, Nat.mul_add,
    ←period_row ha hq hr, ←Nat.mul_assoc]
private theorem period_end (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    periodSum a w (6*q+(r+1)) = periodSum a w (6*q) +
      2*periodTail q (w-6*q) (2*a+1-w) r := by
  induction r with
  | zero => exact period_step ha hq hr
  | succ r ih =>
    rw [period_step ha hq hr, ih (by omega), Nat.add_assoc, ←Nat.mul_add]
    have hr' : r<5 := by omega
    interval_cases r <;> rfl
private theorem period_full (ha : w≤a) (hq : 6*q≤w) :
    periodSum a w (6*q) = periodTotal q (w-6*q) (2*a+1-w) := by
  induction q with
  | zero => simp [periodSum, periodTotal]
  | succ q ih =>
    have hb : 6*q≤w := by omega
    rw [show 6*(q+1) = 6*q+(5+1) by omega,period_end ha hb (by decide : 5<6),ih hb]
    generalize he : w-(6*q+(5+1)) = u
    rw [show w-6*q=u+6 by omega]
    generalize 2*a+1-w=x
    simp only [periodTotal, periodTail, use_add, use_sub, use_mul, use_div, use_mod]
    rw [show u+6-1=u+5 by omega, show u+6-2=u+4 by omega,
      show u+6-3=u+3 by omega, show u+6-4=u+2 by omega]
    ring

theorem prefix_eq (ha : w≤a) (hj : j≤w) (hp : 0<j) :
    (strip a w (j+1)).card=prefixMass a w j := by
  have hb : 6*(j/6)≤w := by omega
  have he := period_end ha hb (Nat.mod_lt j (by decide : 0<6))
  rw [period_full ha hb,show 6*(j/6)+(j%6+1)=j+1 by omega] at he
  rw [volume_prefix ha, prefixMass]
  simp only [use_add, use_sub, use_mul, use_div, use_mod]
  rw [←he,periodSum,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.Swell
end
end PairPrefix

section PairTiers
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


variable {z : ℕ}

theorem row_sum (a w q j : ℕ) :
    (∑ t ∈ range j,(Banner.row a w q t).card) = (strip a w (j-q)).card := by
  induction j with
  | zero => simp [strip]
  | succ j ih => rw [sum_range_succ,ih,row_split]

theorem inc_sum (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card) (j : ℕ) :
    (∑ t ∈ range j,increment a w b u q t) =
      (strip a w j).card - (strip (a-b) (w-u) (j-q)).card := by
  have he := sum_congr (s₁:=range j) rfl (fun t _ =>
    show increment a w b u q t+(Banner.row (a-b) (w-u) q t).card=(Banner.row a w 0 t).card from
      Nat.sub_add_cancel (hf t))
  rw [sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
  omega

theorem strip_mono (a w : ℕ) (h : i≤ j) :
    (strip a w i).card ≤ (strip a w j).card :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
    (mem_filter.mp hx).2 h⟩)

theorem inc_full (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hq : q≤u) (hu : u≤w) :
    (∑ t ∈ range (w+1),increment a w b u q t) ≤ massFast a w-massFast (a-b) (w-u) := by
  rw [inc_sum hf,strip_all ha,←strip_all hr]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

def partialMass (a w b u j : ℕ) :=
  prefixMass a w j - prefixMass (a-b) (w-u) (j-3)

theorem inc_part (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (ht : 4≤ j) (hj : j+u≤w) (hq : 3≤q) :
    partialMass a w b u j ≤ (∑ t ∈ range (j+1),increment a w b u q t) := by
  rw [inc_sum hf,partialMass,←prefix_eq ha (by omega) (by omega),←prefix_eq hr (by omega) (by omega)]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

theorem piece_sum (f : ℕ → ℕ) (hi : i≤w) (c : ℕ) :
    (∑ t ∈ range (w+1),f t*(if t≤ i then c else 0)) =
      (∑ t ∈ range (i+1),f t)*c := by
  have he : (range (w+1)).filter (fun t => t≤ i)=range (i+1) := by
    ext t; simp only [mem_filter,mem_range];omega
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,he,sum_mul]

structure Tiers where
  cap : ℕ
  z : ℕ
  levels : List (ℕ × ℕ)

namespace Tiers
def cost (h : Tiers) (_a _w _b _u _i _j : ℕ) := h.cap
def stop (w u q k : ℕ) := min (w-u) ((6*k+5)/q)
def first (z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::_ => p.2
def feeAt (w u z q t : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::ps => if t ≤ stop w u q p.1 then p.2 else feeAt w u z q t ps
def rowFee (h : Tiers) (w u q t : ℕ) := feeAt w u h.z q t h.levels
def rebate (a w b u z q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let s := stop w u q p.1
    (if q<s then (prefixMass a w s - prefixMass (a-b) (w-u) (s-q))*(first z ps-p.2)
      else 0) + rebate a w b u z q ps

def valid (z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p::ps => decide (p.2 ≤ first z ps) && valid z ps
theorem lowFee {ps : List (ℕ × ℕ)} (hv : valid z ps) :
    first z ps ≤ feeAt w u z q t ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [feeAt,first]
    split
    · exact le_rfl
    exact hv.1.trans (ih hv.2)

theorem savings {ps : List (ℕ × ℕ)}
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hq : 3≤q) (hu : q≤u) (huw : u≤w)
    (hv : valid z ps) :
    (∑ t ∈ range (w+1),increment a w b u q t*feeAt w u z q t ps) +
      rebate a w b u z q ps ≤ (massFast a w - massFast (a-b) (w-u))*z := by
  induction ps with
  | nil =>
    simp only [rebate,feeAt,add_zero,←sum_mul]
    exact Nat.mul_le_mul_right _ (inc_full hf ha hr hu huw)
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    let s := stop w u q p.1
    have hs : s≤w-u := min_le_left .. 
    let g := first z ps-p.2
    let f := increment a w b u q
    have h₁ := sum_le_sum (s:=range (w+1)) (fun t _ =>
      show f t*feeAt w u z q t (p::ps) + f t*(if t≤s then g else 0) ≤
        f t*feeAt w u z q t ps by
        rw [←mul_add,feeAt]
        have ht := lowFee (w:=w) (u:=u) (t:=t) (q:=q) hv.2
        change f t*((if t≤s then p.2 else _) + _) ≤ _
        apply Nat.mul_le_mul_left
        unfold g
        split <;> omega)
    rw [sum_add_distrib,piece_sum f (by omega : s≤w)] at h₁
    have h₂ := ih hv.2
    rw [rebate]
    unfold f g s at h₁
    split
    · rename_i h
      have he : prefixMass a w s - prefixMass (a-b) (w-u) (s-q) =
          ∑ t ∈ range (s+1),increment a w b u q t := by
        change q<s at h
        rw [inc_sum hf,←prefix_eq ha (by omega) (by omega),
          ←prefix_eq hr (by omega) (by omega),show s+1-q=s-q+1 by omega]
      unfold s at he
      rw [he]
      omega
    · omega
end Tiers
end Aster71.Swell
end
end PairTiers

section PairBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def plainGross (b u a w : ℕ) : ℕ :=
  let s := plainHorizontal b u
  let t := vertical u
  117445 ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def plainBill (b u a w : ℕ) : ℕ := (plainGross b u a w + 35999999)/36000000

def plainBillRate (b u : ℕ) := plainBill b u (b-1) (u-2)

theorem plainGross_identity (ht : vertical u₁≤plainHorizontal b u₁) (a w : ℕ) :
    (plainGross b u₁ a w:ℚ) = 36 * plainPrice b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*plainHorizontal b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold plainGross plainPrice
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem plainPrice_le (hp : admitted b u₁) (a w : ℕ) :
    plainPrice b u₁ a w ≤ 1000000*(plainBill b u₁ a w:ℚ) := by
  have he := plainGross_identity hp.bounds.2.2.1.le a w
  have hh : (plainGross b u₁ a w:ℚ) ≤ 36000000*(plainBill b u₁ a w:ℚ) := by
    exact_mod_cast (show plainGross b u₁ a w ≤ 36000000*plainBill b u₁ a w by unfold plainBill;omega)
  linarith only [he,hh]


variable {u : ℕ}
def plainBoth (b u a w l : ℕ) := 2*l*plainBill b u a w
def plainDrift (b u l : ℕ) := l*plainBillRate b u

structure plainOffer (b u a w l e p : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1007*k<y
  cap : y≤1007*l
  gain : Cut p (1007*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (1007*plainBoth b u a w l*47273) y (y-1007*k) y (y/1007)
  bend : Cut p (1007*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (1007*plainBoth b u a w l*hazard u) y (y-1007*k) e (y/1007)
def plainNodeTest (b u a w l e p k y : ℕ) :=
  let m := plainBoth b u a w l
  let n := plainDrift b u l
  decide (1007*k<y ∧ y≤1007*l) &&
    oldCutTest p (1007*(m+n)) n (1007*m*47273) y (y-1007*k) y y &&
    oldCutTest p (1007*(m+n)) n (1007*m*hazard u) y (y-1007*k) e y

theorem plainNode_sound (he : 0<e) (h : plainNodeTest b u a w l e p k j=true) :
    plainOffer b u a w l e p k j := by
  simp only [plainNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := oldCut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := oldCut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem plainOffer.slope {y : ℚ} (he : 0<e) (h : plainOffer b u a w l e p k y) :
    ∃ κ μ τ : ℚ,47273≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1007=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47273 ((hazard u:ℚ)*y/e)
  have hk : 47273≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1007/κ,y/1007,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,oldSlash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]
theorem Slash.plainToll (hp : admitted b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ) :
    Deck.shared l k μ τ (plainPrice b u a w) (plainPrice b u (b-1) (u-2)) ≤
      1000000*((p:ℚ)+4) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*plainPrice b u a w ≤ 1000000*(plainBoth b u a w l:ℚ) := by
    unfold plainBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*plainPrice b u (b-1) (u-2) ≤ 1000000*x*(plainDrift b u l:ℚ) := by
    unfold plainDrift plainBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (plainDrift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(plainBoth b u a w l:ℚ)+1000000*(τ+1)*(plainDrift b u l:ℚ))/(τ*τ) =
      1000000*(((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ+(plainBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]


end Aster71.Swell
end
end PairBill
end UnitHingeBase

section UnitHingeEdges
-- PairReject
set_option autoImplicit false

section PairReject
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {u : ℕ}

def Tiers.test (h : Tiers) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i ∧ i≤ j ∧ j+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ Tiers.valid h.z h.levels=true ∧
    Tests.check (fun q => decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*h.z ≤
      h.cap+Tiers.rebate a w b u h.z (q+3) h.levels)) (u-2)=true) &&
  plainNodeTest b u a w l e p (u*w/6) h.z &&
  h.levels.all (fun t => plainNodeTest b u a w l e p t.1 t.2)

theorem Tiers.node {o : Tiers} (hp : o.test b u a w l e p i j=true)
    (hq : q≤u) (hq' : 3≤q) (hn : n≤w) :
    ∃ k : ℕ, q*n<6*1*(k+1) ∧ plainOffer b u a w l e p k (o.rowFee w u q n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨_,he,_⟩,hz⟩,ht⟩ := hp
  unfold rowFee
  generalize o.levels = xs at ht ⊢
  induction xs with
  | nil =>
    exact ⟨_,by have := Nat.mul_le_mul hq hn; omega,plainNode_sound he hz⟩
  | cons t xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ht
    rw [feeAt]
    split
    · rename_i h
      have hx : n≤(6*t.1+5)/q := le_trans h (min_le_right ..)
      have hy := (Nat.le_div_iff_mul_le (by omega : 0<q)).mp hx
      rw [Nat.mul_comm n] at hy
      exact ⟨t.1,by omega,plainNode_sound he ht.1⟩
    exact ih ht.2

theorem Tiers.reject {o : Tiers} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1007) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47273*j'+d*i'≤o.rowFee w u (Banner.width H) n → hazard u*j'≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨k,hu,ho⟩ := node hp ((Banner.width_bound H).trans hh.index.le) (Plane.partial_width hh.derivative) hn'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩ := hp
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hpos
  refine (hcost.plainToll had hbound hμ hk).not_gt
    (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk hτ hu ?_)
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<o.rowFee w u (Banner.width H) n+1 := hb.trans_lt (by linarith)
  have h₄ : hazard u*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr hm)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Aster71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o : Tiers}

theorem Trace.step [Module.Finite k V] (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Concrete k fam jets)
    (hn : ¬ toE H ∣ toE G)
    (hm : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hc : Allows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p i j=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b) :
    ∃ U : Submodule k (Labels k), U≤V ∧ (finrank k V ≤
      (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
      ∀ P ∈ U,Polynomial.C H ∣ P) := by
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩ := ht'
  have h8 : Raw.index H≤8 := by unfold admitted at had;omega
  have hf : toE G ∈ flat.frame E G.totalDegree (Raw.index G) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hv := visible_price h.full g.toSetup hf hn hc h.large
  let I₀ := visible (toE H) (toE G) jets (hits fam jets H)
  have hh : I₀.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℚ)<I₀.card from lt_trans (by positivity) hv)
  have hs : I₀⊆hits fam jets H := (filter_subset _ _).trans (filter_subset _ _)
  have hh' := h.full.restrict hs hh
  have hr : ∀z ∈ I₀,eval (jets z) (pderiv 3 (toE H)) ≠0 :=
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨L,hL,hEL,ψ,hψ,hf⟩ := field h.full.prime
  have h₁ : (toE H).totalDegree ≤ a := (base_degree _).le.trans hm
  have h₂ : idx (toE H) ≤ w := (base_index _).le.trans hw
  have h₃ (t : ℕ) := roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
  have h₄ (t : ℕ) := (view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
  simp_rw [base_degree,base_index] at h₃ h₄
  have hq := Plane.partial_width h.full.derivative
  have hQ := (width_bound (toE H)).trans h.full.index.le
  have h₅ : (∑ t ∈ range (w+1),increment a w H.totalDegree (Raw.index H) (width (toE H)) t *
      o.rowFee w (Raw.index H) (width (toE H)) t) ≤ o.cost a w H.totalDegree (Raw.index H) i j := by
    have hr := Tiers.savings h₄ hA hR hq hQ hw hx
    have hy' := of_decide_eq_true (Tests.checked hy
      (show width (toE H)-3 < Raw.index H-2 by omega))
    rw [Nat.sub_add_cancel hq] at hy'
    exact Nat.le_of_add_le_add_right (hr.trans hy')
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Tiers.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.wide le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Aster71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o o' : Tiers}

structure Twins (b u n c v p L h : ℕ) : Prop where
  exists_data : ∃ (a w l m e δ i j x y : ℕ) (o o' : Tiers),
    Allows b u c v n x ∧ Allows c v b u p y ∧
    o.test b u a w l e x i j=true ∧ o'.test c v a w l e y i j=true ∧
    Biv.allowed (131071+h) L m e ∧ Funding (b+c) (u+v) L h l a w m e δ
      (o.cost a w b u i j+o'.cost a w c v i j)

theorem Trace.joint (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (q : Concrete k fam jets)
    (hs : Twins H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree) :
    False := by
  obtain ⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩ := hs.exists_data
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  let d := 131071+D.natDegree
  have he := altitude_mul h0 g0 d
  let L := altitude d H+altitude d G
  let b := limitAt d L m e+D.natDegree*a
  have hb := hM.meter.size
  have hw := hM.meter.width
  have hc' : IsRelPrime H G :=
    h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h' =>
      (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose η hη using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
  have hV : V ≤ physically k l a w d b := archive_le
  have hH : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w d b := fun _ hP => archive_factor h0 g0 hb hw hP
  have hG : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
      (S.swap l) l a w d b := by
    simp_rw [add_comm (η _) (μ _)]
    exact fun _ hP => archive_factor g0 h0 (by omega) (by omega) (by rw [mul_comm G];exact hP)
  obtain ⟨U,hU,hx'⟩ := τ.step h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w) hx ht hμ hη ha rfl hH
  let _ : Module.Finite k U := Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
  obtain ⟨W,hW,hy'⟩ := τ.step g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
    (by omega : G.totalDegree ≤ a) (by omega : Raw.index G ≤ w) hy hu hη hμ
    (by rw [add_comm (altitude _ G)];exact ha)
    (by rw [add_comm (altitude _ G)]) (hU.trans hG)
  have hz := product_stop hV hU hW hc' hx' hy'
  have hh (i : I) : μ i+η i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hη i).divides
    omega
  change Funding _ _ L _ _ _ _ _ _ _ _ at hM
  unfold L at hM
  rw [←hdg,←hix,←he] at hM
  unfold V b L at hz
  rw [←he] at hz
  exact hz.not_gt (pair_surplus hh (cancel_pair_pole h.toAtom g.toAtom τ.nonzero)
    τ.positive hM.large hM.small hM.labels S.stable (fun i => (hμ i).times (hη i))
    IRSProfile.card_index hM.meter hM.whole hM.extra)

end Aster71.Swell
end
end PairJoint

section PairPlan
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


open Tests
variable {h L δ : ℕ}

theorem coupon {z : Block} (ht : a≤l) (hx : z.passes b u a w l 0 c i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤z.top)
    (hd : (131071+h)*b≤L) :
    allowed (131071+h) L z.depth z.scale ∧
    Funding b u L h l a w z.depth z.scale z.charge c := by
  rcases z with ⟨m,e,j,δ⟩
  simp only [Block.passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
    unfold limitAt
    omega
  have hV := hm
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
  obtain ⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩ := hV
  exact ⟨allowed_down ha hr hh,meter_sound hm,hA,hR,ht,hw,
    Good.trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
      (corner_sound hA hR h₂) (corner_sound hA hR h₃) hh hl hr hd⟩

theorem cheaper (hf : Funding b u L h l a w m e δ p) (hx : n≤p) :
    Funding b u L h l a w m e δ n := by
  refine { hf with extra := lt_of_le_of_lt ?_ hf.extra }
  unfold debit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _

structure Coupon where
  a : ℕ
  w : ℕ
  l : ℕ
  c : ℕ
  block : Block
  fst : Tiers
  snd : Tiers

def ready (b u : ℕ) : ℕ → List Coupon → Bool
  | i,[] => decide ((b+u)*178344 ≤ i)
  | i,z::zs => decide (z.a≤z.l) && z.block.passes b u z.a z.w z.l 0 z.c i &&
      ready b u z.block.top zs

def fitsOne (b u c v x y : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  z.fst.test b u z.a z.w z.l z.block.scale x i j &&
    z.snd.test c v z.a z.w z.l z.block.scale y i j &&
    decide (z.fst.cost z.a z.w b u i j + z.snd.cost z.a z.w c v i j ≤ z.c)

theorem available {zs : List Coupon} (hr : ready (b+c) (u+v) i zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true) (hx : Allows b u c v n x) (hy : Allows c v b u p y)
    (hh : h≤1007) (hl : i≤L) (ht : L<(b+c+(u+v))*178344) (hd : (131071+h)*(b+c)≤L) :
    Twins b u n c v p L h := by
  induction zs generalizing i with
  | nil => rw [ready,decide_eq_true_eq] at hr;omega
  | cons z zs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [List.all_cons,Bool.and_eq_true] at hf
    by_cases he : L≤z.block.top
    · have ⟨ha,hb⟩ := coupon hr.1.1 hr.1.2 hh hl he hd
      obtain ⟨hz,_⟩ := hf
      simp only [fitsOne,Bool.and_eq_true,decide_eq_true_eq] at hz
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,cheaper hb hz.2⟩
    exact ih hr.2 hf.2 (by omega)

def JointPlan (b u n c v p : ℕ) :=
  Below b u (247+b) (106+u) n ∧ Below c v (247+c) (106+v) p ∧
    ∀ L h : ℕ,h≤1007 → (131071+h)*(b+c)≤L → L<(b+c+(u+v))*178344 →
      Twins b u n c v p L h

theorem planned {zs : List Coupon} (hr : ready (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (247+b) (106+u) n ∧ Below c v (247+c) (106+v) p) :
    JointPlan b u n c v p := by
  refine ⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht => available hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end PairPlan
end UnitHingeEdges

section UnitSlateord9_4
-- TwinMeter
set_option autoImplicit false

section TwinMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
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


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

def shortCost (a w m : ℕ) := cost a w w m

def leftRank (H : Form k) (a w d n m : ℕ) (α β : k) :=
  finrank k ((physical k a w w d n).map
    (modTest H α β (a-H.totalDegree) (w-Raw.index H) m))

theorem split_pick (h₂ : (∑ i,leftRank H a w d n (r₀ i) (pin i) (msg i))+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      d (n-altitude d H) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ ∀ i,∃ G,lineX (pin i)^(r₀ i) ∣
      tube (pin i) (msg i) (F-H*G) := by
  by_contra! h
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  have he : ∀ F ∈ physical k a w w d n,(∀ i,f i F=0) → F ∈ multiple H a w d n := by
    intro F hF hh
    apply factor_physical hF
    by_contra hn
    obtain ⟨i,hi⟩ := h F hF hn
    obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
    exact hi G hg
  let T (i : ι) := Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
    (P:=T) f he
  rw [physical_dim] at ht
  apply h₂.not_ge
  exact ht.trans (Nat.add_le_add le_rfl (multiple_dim ..))

theorem split_right (hs : (∑ i,shortCost a w (r₀ i)) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(r₀ i) ∣ tube (pin i) (msg i) F := by
  by_contra! hx
  have ht := simultaneous (P:=fun i => Image (pin i) (r₀ i)) (V:=physical k a w w d n)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (r₀ i))
    (by
      intro F hF he
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := hx F hF hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
  rw [physical_dim,finrank_bot,add_zero] at ht
  apply hs.not_ge
  refine ht.trans (sum_le_sum fun i _ => ?_)
  exact (Submodule.finrank_mono (show _ ≤ rangeAt (pin i) (msg i) a w w (r₀ i)
    from Submodule.map_mono phys_le)).trans (upper_dim ..)

structure TwinMeter (b u a w m e A U M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*shortCost A U (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def TwinGain (d L b u a w m e A U M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L)
    < p*columns a w w d n + q*columns A U U d (M*178344-r*L)

theorem TwinMeter.cover {μ : ι → ℕ}
    (h : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178344-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := h.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      h.degree h.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := h.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  by_cases he : (∑ i,rightCost i) < columns A U U d (M*178344-r*altitude d H)
  · exact Or.inr (split_right (r₀:=fun i => M-r*μ i) he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ht := Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
  rw [mul_add,add_right_comm] at ht
  exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))

end Aster71.Contact
end
end TwinMeter

section TwinSeed
set_option autoImplicit false
set_option maxHeartbeats 2100000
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


variable {A U M L : ℕ}

def TwinUsable (L b u n A U : ℕ) :=
  ∃ a w m e M r p q δ, 0<r ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    TwinGain 132078 L b u a w m e A U M r p q δ ∧
    Below b u (a+b) (w+u) n ∧ M≤183

structure TwinPlan (b u n A U : ℕ) : Prop where
  reduced : A+b≤247 ∧ U+u≤106
  tall : Below b u (247+b) (106+u) n
  care : ∀ L,132078*b≤L → L≤(b+u)*178344 → TwinUsable L b u n A U

theorem TwinPlan.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132078) (s : TwinPlan H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178344 ≤ altitude 132078 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  obtain ⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩ :=
    s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  rcases hm.cover h.toAtom hμ IRSProfile.card_index hg with
    ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
  · exfalso
    obtain ⟨table⟩ := src.table
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
    refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs hc hμ he h₁ h₂ hh
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132078 (H^j*F) = j*altitude 132078 H + altitude 132078 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132078 (H^r*F) < M*178344 := by
    rw [hx]
    omega
  have hk : altitude 132078 (H*F) < M*178344 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132078 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46266) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

theorem return_factor {S : Form k} (hr : Seed fam jets R) (g : Setup fam jets)
    (h : Rich fam jets S H n) (hb : Below H.totalDegree (Raw.index H)
      (247+H.totalDegree) (106+Raw.index H) n) : H ∣ R := by
  by_contra hn
  refine hb.sound.not_ge (regular_section h g (full_box.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
  intro z hz _ _
  exact read_zero.mp (hr.vanishes z hz)

end Aster71.Contact
end
end TwinSeed
end UnitSlateord9_4

section UnitSlateord9_5
-- TwinProof
set_option autoImplicit false

section TwinProof
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Finset Contact
variable {a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁ : ℕ}

theorem BelowLine.mul (h : BelowLine p q a b c) (v : ℕ) :
    BelowLine p q (v*a) (v*b) (v*c) := by
  unfold BelowLine at *
  rw [mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
  exact Nat.mul_le_mul_left v h

def twinLeft (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*degBox A U)
    < p*(n*sizeBox a w)+q*((M*178344-r₁*L)*sizeBox A U)

theorem twinLeft.sound (hx : twinLeft d L b u a w m e A U M r₁ p q δ) :
    TwinGain d L b u a w m e A U M r₁ p q δ := by
  have hx' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
    (Nat.mul_le_mul_left q (linear_lower A U d (M*178344-r₁*L))))
  rw [mul_add,mul_add q] at hx'
  unfold TwinGain
  dsimp only
  omega

theorem twinInterpolation (h₁ : twinLeft d i b u a w m e A U M r₁ p q δ)
    (h₂ : twinLeft d l b u a w m e A U M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178344) (hi : i≤j) (hl : j≤l) :
    TwinGain d j b u a w m e A U M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*degBox A U))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (sizeBox A U)).scale q)
  exact twinLeft.sound (hc.strict hd hr h₁ h₂)

def twinEnd (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ U≤A ∧ d*(w-u)≤n-L ∧
    262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
      +p*(d*degFast a w)+q*(d*degFast A U)
      < p*(n*massFast a w)+q*((M*178344-r₁*L)*massFast A U))

theorem twinEnd.sound (h₀ : twinEnd d L b u a w m e A U M r₁ p q δ=true) :
    twinLeft d L b u a w m e A U M r₁ p q δ := by
  simp only [twinEnd,decide_eq_true_eq] at h₀
  obtain ⟨hd,ha,ht,hU,hw,he⟩ := h₀
  unfold twinLeft
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha,deg_fast hU,mass_fast hU]
  exact he

def twinMeterTest (b u a w m e A U M r₁ p q δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ U≤A) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (p*costFast a w (m-e*j)+q*costFast A U (M-r₁*j) ≤
      δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem twinMeterTest.sound (h : twinMeterTest b u a w m e A U M r₁ p q δ=true) :
    TwinMeter b u a w m e A U M r₁ p q δ := by
  simp only [twinMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht,hU⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  unfold shortCost
  rw [cost_fast hw,cost_fast ht,cost_fast hU]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

structure TwinStep where
  high : ℕ
  degree : ℕ
  width : ℕ
  depth : ℕ
  charge : ℕ
  cover : ℕ
  copies : ℕ
  first : ℕ
  second : ℕ
  bill : ℕ

def TwinStep.test (b u n A U i : ℕ) (x : TwinStep) :=
  let d := 132078
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  decide (e*(j+178344-d)+j ≤ m*178344 ∧ 0<r₁ ∧ r₁*j≤M*178344 ∧ M≤183 ∧
    Tests.Below b u (a+b) (w+u) n) &&
    twinEnd d i b u a w m e A U M r₁ p q δ &&
    twinEnd d j b u a w m e A U M r₁ p q δ && twinMeterTest b u a w m e A U M r₁ p q δ

theorem TwinStep.sound {x : TwinStep} (h : x.test b u n A U i=true)
    (hi : i≤L) (hl : L≤x.high) : TwinUsable L b u n A U := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,twinMeterTest.sound hc,
    twinInterpolation (twinEnd.sound h₁) (twinEnd.sound h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩

def twinSchedule (b u n A U : ℕ) : ℕ → List TwinStep → Bool
  | i,[] => decide ((b+u)*178344 < i)
  | i,x::xs => x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs

theorem twinSchedule.sound {xs : List TwinStep} (h : twinSchedule b u n A U i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178344) : TwinUsable L b u n A U := by
  induction xs generalizing i with
  | nil =>
    rw [twinSchedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [twinSchedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def twinTest (b u n A U : ℕ) (xs : List TwinStep) :=
  decide ((A+b≤247 ∧ U+u≤106) ∧ Tests.Below b u (247+b) (106+u) n) &&
    twinSchedule b u n A U (132078*b) xs

theorem twinTest.sound {xs : List TwinStep} (h : twinTest b u n A U xs=true) :
    TwinPlan b u n A U := by
  rw [twinTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun _ hi hl => twinSchedule.sound h.2 hi hl⟩

end Aster71.Biv
end
end TwinProof
end UnitSlateord9_5

section UnitSwellTwin
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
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
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}

theorem reserve_total (d n : ℕ) :
    columns a w w d n ≤ (∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
      finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  exact ht

theorem hybrid_rank (hm : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    p*(∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
    q*(∑ i,shortCost A U (M-r*μ i)) ≤ 262144*δ := by
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := hm.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := hm.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  exact hb

theorem hybrid_surplus (hh : Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hb : H.totalDegree≤a) (hu : Raw.index H≤w)
    (hr : ∑ i,leftRank H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
      (pin i) (msg i) ≤ 262144*δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := (reserve_total (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
  have h₆ := archive_rank (l:=l) hh hD hb hu S.stable pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem unit_precision (α β : k) : Precision α β 1 0 := by
  constructor
  · rw [pow_zero]; exact one_dvd _
  rw [map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
  intro h
  have hh := h 0
  simp only [coeff_one,if_pos rfl] at hh
  have := Polynomial.natDegree_le_of_dvd hh (by simp)
  simp [localX] at this

theorem rise (hh : h≤1007) (H : Form k) :
    altitude 132078 H ≤ altitude (131071+h) H + 1007*H.totalDegree := by
  apply altitude_iff.mpr
  intro x hx
  have hb := Raw.ceiling (131071+h) H x hx
  have ht : x.sum (fun _ v => v) ≤ H.totalDegree := Finset.le_sup (f:=fun y : Shape => y.sum fun _ v => v) hx
  change Finsupp.degree x ≤ H.totalDegree at ht
  nlinarith only [hb,Nat.mul_le_mul_left 1007 ht,Nat.zero_le (h*Finsupp.degree x)]

variable {o : Tiers} {μ₀ : I → ℕ}
theorem hybrid_reject (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*o.cap + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨_,_,_,_,hu,_,hw,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.step (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ δ₀ x : ℕ) (o : Tiers),
    0<r ∧ M≤183 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ o.test b u a w l e x (w/3) (2*w/3)=true ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    Good b u a w l m e δ₀ o.cap L h ∧
    0<p ∧ 262144*δ+q*(132078*degBox A U) ≤
          p*(262144*δ₀)+q*((M*178344-r*(L+1007*b))*sizeBox A U)

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤247 ∧ U+u≤106
  tall : Below b u (247+b) (106+u) n
  care : ∀ L h, h≤1007 → (131071+h)*b≤L → L≤(b+u)*178344 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132078) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178344 ≤ altitude 132078 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132078 := by have := τ.wide; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hgood,hp,hsum⟩ :=
    (s.care L₀ _ τ.wide (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132078 (M*178344-r*altitude 132078 H) := by
    by_contra! hle
    have hcol := (linear_lower A U 132078 (M*178344-r*altitude 132078 H)).trans
      (Nat.add_le_add_right hle _)
    have hshift := Nat.sub_le_sub_left (Nat.mul_le_mul_left r (rise τ.wide H)) (M*178344)
    have hv := Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (sizeBox A U) hshift).trans hcol)
    rw [mul_add q] at hv
    have hb : ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i) ≤
        262144*δ₀ := by
      apply Nat.le_of_mul_le_mul_left _ hp
      unfold v at hv
      change q*((M*178344-r*(L₀+1007*H.totalDegree))*sizeBox A U) ≤ q*(∑ i,shortCost A U (M-r*μ i))+q*(132078*degBox A U) at hv
      omega
    obtain ⟨g⟩ := src.table
    have hz := hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
    exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
      hb hbound hgood)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132078 (H^j*F) = j*altitude 132078 H + altitude 132078 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132078 (H^r*F) < M*178344 := by
    rw [hx]
    omega
  have hk : altitude 132078 (H*F) < M*178344 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132078 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46266) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Bridge where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  left : ℕ
  price : ℕ
  tiers : Tiers

def Bridge.test (b u n A U i : ℕ) (y : Bridge) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩ := y
  decide (0<r ∧ M≤183 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178344-131071)+j+131071*(a-b)≤m*178344 ∧
    Allows b u 0 0 n x ∧ 0<p ∧
    262144*δ+q*(132078*degFast A U) ≤
      p*(262144*δ₀)+q*((M*178344-r*(j+1007*b))*massFast A U)) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    corner b u a w l m e δ₀ o.cap i 0 &&
    corner b u a w l m e δ₀ o.cap (max i (132078*b)) 1007 &&
    corner b u a w l m e δ₀ o.cap j 0 && corner b u a w l m e δ₀ o.cap j 1007 &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Bridge.sound {y : Bridge} (hy : y.test b u n A U i=true) (hh : h≤1007)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hy
  change L≤j at hr
  have had : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178344-(131071+h)≤j+178344-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,o,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,ho,
    allowed_down had hr hh,hb,Good.trapezoid had hi hj (corner_sound hw hu h₀)
    (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hh hl hr hd,hp,?_⟩
  rw [deg_fast hU,mass_fast hU]
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_right _
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left r (Nat.add_le_add_right hr _)) _))) _)

def bridges (b u n A U j : ℕ) : ℕ → List Bridge → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound {ys : List Bridge} (hy : bridges b u n A U j i ys=true) (hh : h≤1007)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [bridges,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [bridges,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1007 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandOf (ys : List Bridge) (hy : bridges b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => bridges.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤247 ∧ U+u≤106) ∧ Tests.Below b u (247+b) (106+u) n ∧ (b+u)*178344<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

end Aster71.Contact
end
end UnitSwellTwin

section UnitSlateord9_14
-- TrimFocus
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
variable {A U : ℕ}
theorem Seed.search_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu₀ : index R ≤ U+index D)
    (hl : 247 + W.price U < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  have hi := hu₀
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ U by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

theorem Seed.retry_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu : index R ≤ U+index D)
    (hl : (hits f y D).card + 247 + W.price U < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search_cap g hd hu
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Excess.focus_trim (h : Excess f y R D H W) (g : Concrete k f y) (hr : Seed f y R) (hw : Trimmed W A U)
    (hA : R.totalDegree ≤ limitA W A+D.totalDegree)
    (hU : index R ≤ limitU W U+index D)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have h₁ := (degree_factor hr.ne h.joint).trans hA
  have h₂ := (index_factor hr.ne h.joint).trans hU
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
  rw [index_mul hn h.prime.ne_zero] at h₂
  obtain ⟨hf,ha,_⟩ := hw.globalCheck.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤247;omega) (by change index H+W.t≤106;omega)
    (h.toAtom.box hr) (by decide) h.large.le (by omega)
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.globalCheck.positive h.positive
    exact h.large.not_ge (hf.afford g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

theorem Excess.return_to {k' : K →+* k} (h : Excess f (Contact.fieldJet E k' f) S D H W)
    (hr : Seed f (Contact.fieldJet E k' f) R) (hd : D ∣ R)
    (g : Setup f (Contact.fieldJet E k' f))
    (h' : Rich f (Contact.fieldJet E k' f) S H n)
    (hb : Below H.totalDegree (index H) (247+H.totalDegree) (106+index H) n)
    [CharP k 2130706433] : Excess f (Contact.fieldJet E k' f) R D H W := by
  have ha := Contact.return_factor hr g h' hb
  refine ⟨⟨h.prime,ha,h.positive⟩,?_,h.large⟩
  have hn : ¬ H ∣ D := by
    intro hh
    obtain ⟨x,hx⟩ := h.incidence.nonempty
    have ht := site_mem.mp hx
    apply ht.1.2
    obtain ⟨T,rfl⟩ := hh
    rw [map_mul,map_mul,ht.2,zero_mul]
  obtain ⟨F,rfl⟩ := hd
  exact mul_dvd_mul_left D ((h.prime.dvd_or_dvd ha).resolve_left hn)

end Aster71.Raw
end
end UnitSlateord9_14

section UnitArc115
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def goodLast (V : Trial) := V.Checked ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
structure Voucher (b u floor : ℕ) where
  degree : ℕ
  weight : ℕ
  amount : ℕ
  proof : Swell.JointPlan b u floor degree weight amount ∨
    Contact.JointCertificate 132078 b u floor degree weight amount

def listed {b u floor : ℕ} (xs : List (Voucher b u floor)) (e v p : ℕ) :=
  xs.any fun x => decide (x.degree=e ∧ x.weight=v ∧ x.amount≤p)

def secondI (W V : Trial) (b u n floor e v : ℕ) :=
  let burden := n+247+V.price (106-u-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤27 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       (v=6 ∧ 2≤e ∧ e≤5 ∧ income e v≤m))))

def passesI (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Trial)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+247+W.price (if U=0 then 106-u else U) < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (A=0 ∨ Below e v (247+e) (106+v) (W.price v))) &&
        (listed xs e v (W.price v) || secondI W (next e v) b u n floor e v))

def Support (b u floor A U : ℕ) :=
  (A=0 ∧ U=0) ∨ (0<A ∧ 0<U ∧ ∃ s, s≤floor ∧ Contact.TwinPlan b u s A U)

structure Bill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Trial),
    Support b u floor A U ∧ Trimmed W A U ∧ (∀ e v, goodLast (next e v)) ∧
      passesI W A U next b u n floor xs=true

end Aster71.Tests
end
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}


theorem voucher_reject (τ : Trace ρ fam D S) (src : Source ρ fam R E)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    {xs : List (Voucher H.totalDegree (Raw.index H) n)}
    (he : listed xs G.totalDegree (Raw.index G) p=true) : False := by
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp he
  obtain ⟨b,u,m,hp⟩ := x
  change decide (b=G.totalDegree ∧ u=Raw.index G ∧ m≤p)=true at hx
  obtain ⟨rfl,rfl,hm⟩ := of_decide_eq_true hx
  have hg : Rich fam jets R G m := ⟨g.toAtom,g.full,hm.trans_lt g.large⟩
  rcases hp with hp|hp
  · let d := 131071+D.natDegree
    have hd : d≤132078 := (Nat.add_le_add_left τ.wide 131071).trans (by decide)
    by_cases ht : (H.totalDegree+Raw.index H)*178344≤altitude d H
    · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
    by_cases ht' : (G.totalDegree+Raw.index G)*178344≤altitude d G
    · exact hp.2.1.sound.not_ge (tall_cost hg src ht' hd τ.fits).le
    obtain ⟨q⟩ := src.table
    apply τ.joint h hg hc q
    apply hp.2.2 _ _ τ.wide
    · rw [mul_add]
      exact Nat.add_le_add (altitude_degree _ h.prime.ne_zero)
        (altitude_degree _ g.prime.ne_zero)
    · have hlt := Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
      rw [←Nat.add_mul] at hlt
      rw [show H.totalDegree + G.totalDegree + (Raw.index H + Raw.index G) =
          H.totalDegree + Raw.index H + (G.totalDegree + Raw.index G) by omega]
      exact hlt
  have hf : Contact.Fits fam 132078 :=
    fun z hz => (τ.fits z hz).trans ((Nat.add_le_add_left τ.wide 131071).trans (by decide))
  exact joint_reject src h hg hc hp le_rfl hf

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


variable {W : Trial} {A U floor : ℕ}

theorem getSecond (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Support H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+247+W.price (if U=0 then 106-Raw.index H else U)<target)
    (hb : ∀ e v, possible W e v → A=0 ∨ Below e v (247+e) (106+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) := by
  obtain ⟨q⟩ := src.table
  rcases hs with ⟨rfl,rfl⟩|⟨hA,hU,s,hs,plan⟩
  · rw [ite_eq_left rfl] at h₄
    obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 247) _) h₄)
    exact ⟨G,hG,hG.focus q src.seed hw.checked (h.reserve q.toSetup h₁ h₂ h₃.sound)⟩
  rw [ite_eq_right (Nat.ne_of_gt hU)] at h₄
  have hr : Rich fam jets R H s := ⟨h.toAtom,h.full,hs.trans_lt h.large⟩
  obtain ⟨F,hF,hbF,huF⟩ := plan.seed src hr fit
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 247) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk)).resolve_left (Nat.ne_of_gt hA)
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk⟩

end Aster71.Contact
end
end UnitArc115

section UnitArc181
set_option autoImplicit false

section Arc181
set_option autoImplicit false
set_option linter.unusedSectionVars false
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




theorem Seed.start_max (hr : Seed f y R) (g : Concrete k f y)
    (hit : ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H))) :
    ∃ H,Rich f y R H (primary.price (index H)) ∧ possible broad H.totalDegree (index H) ∧
      index H ≤ 12 ∧ ShortPick f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => priority G.totalDegree (index G)
  let s := (range 16380).filter fun n => ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H)) ∧ grade H = n
  have inside {G} (h : Excess f y R 1 G primary) (hl : (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G))) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
    have := h.toAtom.degree hr
    unfold grade priority
    omega
  obtain ⟨J,hJ,hj⟩ := hit
  have hs : s.Nonempty := ⟨_,inside hJ hj⟩
  obtain ⟨A,hA,hp,ha⟩ := (mem_filter.mp (max'_mem s hs)).2
  let counts := (range (f.labels.card+1)).filter fun c =>
    ∃ G, Atom R G ∧ G.totalDegree = A.totalDegree ∧ index G = index A ∧ (hits f y G).card = c
  have belongs {G} (hG : Atom R G) (hd : G.totalDegree = A.totalDegree)
      (hu : index G = index A) : (hits f y G).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),G,hG,hd,hu,rfl⟩
    exact card_le_card (filter_subset _ _)
  have hnonempty : counts.Nonempty := ⟨_,belongs hA.toAtom rfl rfl⟩
  obtain ⟨H,hH₀,hb,hu,hm⟩ := (mem_filter.mp (max'_mem counts hnonempty)).2
  have hi : index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H) := by rwa [hu,hb]
  have hH : Excess f y R 1 H primary := by
    refine ⟨hH₀,by simpa using hH₀.divides,?_⟩
    rw [sites_one,hu,hm]
    have hh := hA.large
    rw [sites_one] at hh
    exact hh.trans_le (le_max' counts _ (belongs hA.toAtom rfl rfl))
  have hh : ShortPick f y R H := by
    constructor
    · intro G hG hgg hlt
      by_contra! h
      have hg : Excess f y R 1 G primary := ⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩
      rw [hb,hu] at hlt
      exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans ha.ge)
    · intro G hG hd hw
      rw [hm]
      exact le_max' counts _ (belongs hG (hd.trans hb) (hw.trans hu))
  obtain ⟨h₁,_⟩ := (show Excess f y R 1 H focusOnly from ⟨hH.toAtom,hH.joint,hH.large⟩).focus g hr
    PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Aster71.Raw
end
end
end Arc181

section BillAdvance
set_option autoImplicit false
set_option maxHeartbeats 2100000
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

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advance {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 30 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G=6 →
      2 ≤ G.totalDegree → G.totalDegree ≤ 5 →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : Bill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,hv,ok⟩ := bill.ready
  rw [passesI,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk⟩ := getSecond src fit h hn hs hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold secondI at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let V := next G.totalDegree (Raw.index G)
  have hm : (hits fam jets G).card ≤ target-(n+247+V.price (106-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hu' hl hh).trans hc
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+247+V.price (106-Raw.index H-Raw.index G))-1)+247+
        V.price (106-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed
    (graph_sound (of_decide_eq_true (limits_sound (hv _ _).2 (hq.possible src.seed hq'))))

end Aster71.Contact
end
end BillAdvance
end UnitArc181

section UnitTaxBoard
set_option autoImplicit false
set_option maxHeartbeats 1982000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def shadowTrial (W : Trial) (a v : ℕ) : Trial := ⟨W.c,247-a,106-v,W.z,[]⟩

structure Taxed (W : Trial) (a v : ℕ) : Prop where
  rate : 0 < W.c
  project : checkProjection (shadowTrial W a v) = true
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 247 → 2*u+W.t ≤ 106 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

def taxTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection (shadowTrial W a v) && scanHere W a v 3 M && scanI W true 3 N

theorem taxTest.sound {M N : List (List Window)} (h : taxTest W a v M N = true) :
    Taxed W a v := by
  simp only [taxTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤247 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

theorem Taxed.positive (h : Taxed W a v) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold Trial.price
  positivity

end Aster71.Tests
end

section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers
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
namespace Taxed
variable {W : Trial} {a₁ v₁ : ℕ}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : Taxed W a₁ v₁) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 247) (hw : u+W.t ≤ 106) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : Taxed W a₁ v₁) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 247) (hw : u+W.t ≤ 106)
    (ha : b ≤ a₁) (hv : u ≤ v₁)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) := by
  have hf : Full f y H b u T := by
    refine ⟨hh,?_,by omega⟩
    by_contra hn
    obtain ⟨h₁,h₂⟩ := projection_sound h.project hu
      (show u+(shadowTrial W a₁ v₁).t ≤ 106 by unfold shadowTrial; dsimp; omega)
    exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
      (show b ≤ (shadowTrial W a₁ v₁).width by unfold Trial.width shadowTrial; dsimp;omega)
      (Nat.sub_le ..) h₁))
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  exact ⟨hf,ha⟩

end Taxed
end Aster71.Tests
end
end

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
variable {A U : ℕ}
theorem Excess.focus_tax (h : Excess f y R D H W) (g : Concrete k f y) (hr : Seed f y R) (hw : Taxed W A U) (ha : 0<A) (hv : 0<U)
    (hA : R.totalDegree ≤ limitA W A+D.totalDegree)
    (hU : index R ≤ limitU W U+index D)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have h₁ := (degree_factor hr.ne h.joint).trans hA
  have h₂ := (index_factor hr.ne h.joint).trans hU
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
  rw [index_mul hn h.prime.ne_zero] at h₂
  obtain ⟨hf,ha⟩ := hw.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤247;omega) (by change index H+W.t≤106;omega)
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt ha)] at h₁;omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hv)] at h₂;omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.positive h.positive
    exact h.large.not_ge (hf.afford g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Aster71.Raw
end
end UnitTaxBoard

section UnitDebit
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
theorem ahead_extend {b u n z w : ℕ} (h : Ahead b u n z) (hz : z≤w) : Ahead b u n w := by
  unfold Ahead at h ⊢
  rw [mul_assoc (z+1)] at h
  rw [mul_assoc (w+1),show w+1 = z+1+(w-z) by omega,add_mul (z+1),add_mul (z+1)]
  have hb : fee b u b u ≤ 720*n := by
    by_contra! neg
    have := Nat.mul_le_mul_left (z+1) neg.le
    omega
  have := Nat.mul_le_mul_left (w-z) hb
  omega

structure LastTax where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  done : limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true

def lastCheck (W : Trial) (A U : ℕ) (L : LastTax) (extra b u : ℕ) :=
  let V := L.plan
  decide (graphI b u (W.price u) true ∨
    (V.r ≤ W.r+b ∧ V.t ≤ W.t+u ∧ W.z ≤ V.z ∧ Ahead b u (W.price u) V.z ∧
     0<L.degree ∧ 0<L.width ∧ A≤L.degree+b ∧ U≤L.width+u ∧
     graphI b u (V.price u + extra) true))

structure Third where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  lastTax : LastTax
  extra : ℕ
  done : limits plan (lastCheck plan degree width lastTax extra) = true

def Third.charge (C : Third) (u : ℕ) :=
  max (C.plan.price u) (C.lastTax.plan.price u + C.extra)

def thirdOK (W : Trial) (C : Third) (A U : ℕ) (b u n floor e v : ℕ) :=
  let V := C.plan
  let burden := n+247+C.charge (U-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (priority b u < priority e v ∧ primary.price v ≤ W.price v) ∨
    (e=b ∧ v=u ∧ n≤W.price v) ∨
    (v≤4 ∧ e≤40 ∧ due v ≤ W.price v) ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤40 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       ((v=6 ∧ 2≤e ∧ e≤21 ∨ v=5 ∧ 15≤e ∧ e≤19) ∧ income e v≤m))))

def paidOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Third)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+247+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (Below e v (247+e) (106+v) (W.price v))) &&
        (listed xs e v (W.price v) || thirdOK W (next e v) A U b u n floor e v))

def Compact (b u floor A U : ℕ) :=
  (0<A ∧ 0<U ∧ Contact.TwinPlan b u floor A U)

structure CompactBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Third),
    (Compact b u floor A U ∨ (0<A ∧ 0<U ∧ Contact.JointSeed b u floor A U)) ∧ Trimmed W A U ∧
      paidOK W A U next b u n floor xs=true

inductive Climb (b u : ℕ) : ℕ → Prop where
  | base : Climb b u (primary.price u)
  | step {n floor : ℕ} : Climb b u floor → CompactBill b u n floor → Climb b u n

end Aster71.Tests
end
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


variable {W : Trial} {A U floor : ℕ}

theorem compactSecondAux (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hA : 0<A) (hU : 0<U)
    (hs : ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+247+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (247+e) (106+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨F,hF,hbF,huF⟩ := hs
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 247) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

theorem compactSecond (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Compact H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+247+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (247+e) (106+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  exact compactSecondAux src fit h hn hs.1 hs.2.1 (hs.2.2.seed src h fit) hw h₁ h₂ h₃ h₄ hb

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advanceCompact {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : CompactBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [paidOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hseed : 0<A ∧ 0<U ∧ ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
    rcases hs with hs|hs
    · exact ⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩
    exact ⟨hs.1,hs.2.1,hs.2.2.seed src h fit τ⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := compactSecondAux src fit h hn hseed.1 hseed.2.1 hseed.2.2 hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold thirdOK at ht
  rcases of_decide_eq_true ht with he|⟨hp,hh⟩|⟨hdg,hi,hh⟩|⟨hl,hdeg,hh⟩|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  · exact h'.large.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans hh)
  · exact h'.large.not_ge ((pick.2 G h'.toAtom hdg hi).trans (hn.trans hh))
  · exact h'.large.not_ge ((early h' hl hdeg).trans hh)
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  have hm : (hits fam jets G).card ≤ target-(n+247+C.charge (U-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hcase,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hcase).trans hc
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+247+C.charge (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+247+C.charge (U-Raw.index G)<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  have test := limits_sound C.done (hq.possible hr hq')
  unfold lastCheck at test
  rcases of_decide_eq_true test with hstop|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
  · exact hq.reject q hr (graph_sound hstop)
  let L := C.lastTax
  let T := L.plan
  have hcard := hq.graph q hr (graph_sound bound) (fun _ => rfl)
  have hprior : Reserve fam jets R₀ (H*G*Q) T := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul,map_mul]
    have oh := (ahead_extend hf₁ hz).sound
    have og := (ahead_extend hf₂ hz).sound
    have hrel := hQ.coprime
    rw [map_mul] at hrel
    exact (((hrH.prior q.toSetup oh).two (hrG.prior q.toSetup og) hg.coprime).two
      (hq.prior q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
      (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have htR := index_factor hr.ne hQ.joint
  have hne := mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
  rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero] at htR
  have hu'' : Raw.index R₀ ≤ U-Raw.index G-Raw.index Q + Raw.index (H*G*Q) := by
    rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero]
    omega
  have hch : (hits fam jets (H*G*Q)).card+247+T.price (U-Raw.index G-Raw.index Q)<target := by
    have hle : (hits fam jets (H*G*Q)).card ≤ (hits fam jets (H*G)).card + (hits fam jets Q).card := by
      rw [hits,locus_mul]; exact card_union_le ..
    have hcost : T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q) ≤ C.charge (U-Raw.index G) := by
      rw [←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
    have hcost' : T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra) ≤ C.charge (U-Raw.index G) := by
      rw [←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_max_right ..
    change _ ≤ T.price (Raw.index Q)+C.extra at hcard
    omega
  obtain ⟨B,hB⟩ := hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
  change 0<L.degree at pa'
  change 0<L.width at pv'
  change C.degree ≤ L.degree+Q.totalDegree at ca'
  change C.width ≤ L.width+Raw.index Q at cv'
  obtain ⟨hx,hx'⟩ := hB.focus_tax q hr L.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
         index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hprior
  exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

theorem climbRich (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : Climb H.totalDegree (Raw.index H) n) :
    Rich fam jets R H n := by
  induction bill with
  | base => exact h
  | step _ ticket ih => exact advanceCompact src fit τ ih pick early six ticket

end Aster71.Contact
end
end UnitDebit

section UnitSlopeRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTest b u a w y r d (Contact.limitAt d L m e) L δ

def interval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178344 ∧ e*(l+178344-d)+l≤m*178344) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.SlopeSupply d b u n r j := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)


structure SlopeStep where
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  y : ℕ
  edge : ℕ
  fee : ℕ

def slopeList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => interval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      slopeList d b u n r (t.edge+1) hi ts

theorem slopeList_sound {ts : List SlopeStep} (h : slopeList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.SlopeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [slopeList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [slopeList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact interval_sound h.1 hi hj
    exact ih h.2 (by omega)

theorem split_grid {ts : List Step} (tall : Tests.Below b u (247+b) (106+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.SlopeSupply d b u n r j)
    (hi : schedule d b u n (l+1) ts = true) : Contact.GridCertificate d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inr (Or.inl (low r j hr hr' hj h))
  exact Or.inl (schedule_sound hi (by omega) hj')

end Aster71.Biv
end
end
end UnitSlopeRows

section UnitGrid01
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
def Step.tight_passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178344 ∧ e*(j+178344-d)+j ≤ m*178344 ∧ Contact.Tight d b u n a w m) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def tight_usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Contact.Tight d b u n a w m

variable {d b u n i L : ℕ}
theorem Step.tight_sound {x : Step} (h : x.tight_passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    tight_usable d b u n L := by
  simp only [tight_passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def tight_schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178344 < i)
  | i,x::xs => x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs

theorem tight_schedule_sound {xs : List Step} (h : tight_schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178344) : tight_usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [tight_schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [tight_schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.tight_sound h.1 hi hx
    exact ih h.2 (by omega)

def tight_gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (247+b) (106+u) n) && tight_schedule d b u n (d*b) xs

theorem tight_grid_sound {xs : List Step} (h : tight_gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [tight_gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl _ _ _ => Or.inr (Or.inr (tight_schedule_sound h.2 hi hl))⟩


theorem box3_15 : Contact.GridCertificate 132078 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1497,956,1598,40,2187421,256297935239⟩,
    ⟨473,330,523,12,2640684,3511782539⟩,
    ⟨533,370,609,12,3210192,6626416827⟩]) (by decide +kernel)

theorem box3_16 : Contact.GridCertificate 132078 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1819,1218,2016,48,2494901,691233115204⟩,
    ⟨198,133,214,4,3236797,108989114⟩,
    ⟨533,370,651,12,3388536,7823005300⟩]) (by decide +kernel)

theorem box3_17 : Contact.GridCertificate 132078 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1415,967,1588,35,2793131,287450197414⟩,
    ⟨174,111,184,3,3566880,61188418⟩]) (by decide +kernel)

theorem box3_18 : Contact.GridCertificate 132078 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨564,377,633,13,3048178,7263618603⟩,
    ⟨842,641,949,16,3745224,56849739661⟩]) (by decide +kernel)

theorem box3_19 : Contact.GridCertificate 132078 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨297,195,324,6,3299978,546574229⟩,
    ⟨716,431,776,12,3923568,17515556500⟩]) (by decide +kernel)

theorem box3_20 : Contact.GridCertificate 132078 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨214,141,233,4,3556544,155313939⟩,
    ⟨1672,1178,1691,21,4101912,795884521294⟩]) (by decide +kernel)

theorem box3_21 : Contact.GridCertificate 132078 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨276,192,304,5,3828470,516655112⟩,
    ⟨1564,841,1819,28,4280256,351182928684⟩]) (by decide +kernel)

theorem box3_22 : Contact.GridCertificate 132078 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨280,192,314,5,4055436,561706795⟩,
    ⟨1587,1200,1633,17,4458600,888627924676⟩]) (by decide +kernel)

theorem box3_23 : Contact.GridCertificate 132078 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨243,161,269,4,4294413,301735492⟩,
    ⟨1396,1266,1598,22,4636944,794186851248⟩]) (by decide +kernel)

theorem box3_24 : Contact.GridCertificate 132078 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨248,169,280,4,4584124,373249750⟩,
    ⟨1509,884,1261,6,4815288,402410633006⟩]) (by decide +kernel)

theorem box3_25 : Contact.GridCertificate 132078 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨262,185,295,4,4851323,523657930⟩,
    ⟨746,373,660,4,4993632,17174173004⟩]) (by decide +kernel)

theorem box3_26 : Contact.GridCertificate 132078 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨217,150,239,3,5100442,236628216⟩,
    ⟨1512,666,1727,21,5171976,225081136362⟩]) (by decide +kernel)

theorem box3_27 : Contact.GridCertificate 132078 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨228,154,249,3,5304685,278820470⟩,
    ⟨754,369,614,2,5350320,18048186734⟩]) (by decide +kernel)

theorem box3_28 : Contact.GridCertificate 132078 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨166,113,180,2,5522890,81467906⟩,
    ⟨1129,498,1308,15,5528664,75109463592⟩]) (by decide +kernel)

theorem box3_29 : Contact.GridCertificate 132078 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨172,116,186,2,5707008,93997154⟩]) (by decide +kernel)

theorem box3_30 : Contact.GridCertificate 132078 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨306,204,349,4,5885352,1006410244⟩]) (by decide +kernel)

theorem box3_31 : Contact.GridCertificate 132078 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨191,117,200,2,6063696,115077798⟩]) (by decide +kernel)

theorem box3_32 : Contact.GridCertificate 132078 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1364,1016,1691,20,6242040,607869009513⟩]) (by decide +kernel)

theorem box3_33 : Contact.GridCertificate 132078 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨571,400,655,7,6420384,15076748367⟩]) (by decide +kernel)

theorem box3_34 : Contact.GridCertificate 132078 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨279,180,308,3,6598728,686784145⟩]) (by decide +kernel)

theorem box3_35 : Contact.GridCertificate 132078 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨216,146,225,2,6777072,258884885⟩]) (by decide +kernel)

theorem box3_36 : Contact.GridCertificate 132078 36 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1395,1031,1669,17,6955416,699120239180⟩]) (by decide +kernel)

theorem box3_37 : Contact.GridCertificate 132078 37 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1311,1005,1582,16,7133760,607686074389⟩]) (by decide +kernel)

theorem box3_38 : Contact.GridCertificate 132078 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨201,144,233,2,7312104,276843604⟩]) (by decide +kernel)

theorem box3_39 : Contact.GridCertificate 132078 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨409,293,458,4,7490448,4668430828⟩]) (by decide +kernel)

theorem box3_40 : Contact.GridCertificate 132078 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1114,808,1323,12,7668792,296305526895⟩]) (by decide +kernel)

theorem box3_41 : Contact.GridCertificate 132078 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨357,251,377,3,7847136,2496092042⟩]) (by decide +kernel)

theorem box3_42 : Contact.GridCertificate 132078 42 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨488,354,571,5,8025480,10677164036⟩]) (by decide +kernel)

theorem box3_43 : Contact.GridCertificate 132078 43 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨355,250,384,3,8203824,2595834377⟩]) (by decide +kernel)

theorem box3_44 : Contact.GridCertificate 132078 44 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨255,169,271,2,8382168,585422971⟩]) (by decide +kernel)

theorem box3_45 : Contact.GridCertificate 132078 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨465,325,526,4,8560512,8480773636⟩]) (by decide +kernel)

theorem box4_18 : Contact.GridCertificate 132078 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1649,1024,1755,36,2657459,438413476512⟩,
    ⟨420,275,450,8,3268402,2290060461⟩,
    ⟨543,370,618,10,3923568,8340850126⟩]) (by decide +kernel)

theorem box4_19 : Contact.GridCertificate 132078 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1331,880,1448,28,2989874,232078978078⟩,
    ⟨199,131,207,3,3936098,124347459⟩,
    ⟨538,417,616,8,4101912,12722985867⟩]) (by decide +kernel)

theorem box4_20 : Contact.GridCertificate 132078 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨857,573,936,17,3253767,43029387040⟩,
    ⟨98,60,94,1,4280256,6069715⟩]) (by decide +kernel)

theorem box4_21 : Contact.GridCertificate 132078 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨736,496,817,14,3584044,25583315886⟩,
    ⟨1600,1196,1835,27,4458600,860379795424⟩]) (by decide +kernel)

theorem box4_22 : Contact.GridCertificate 132078 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨392,262,434,7,3808723,2082160095⟩,
    ⟨180,103,178,2,4636944,65734399⟩]) (by decide +kernel)

theorem box4_23 : Contact.GridCertificate 132078 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨399,274,450,7,4063129,2525741294⟩,
    ⟨832,520,936,12,4815288,45090744730⟩]) (by decide +kernel)

theorem box4_24 : Contact.GridCertificate 132078 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨414,293,471,7,4334674,3298045147⟩,
    ⟨650,377,715,9,4993632,13786566088⟩]) (by decide +kernel)

theorem box4_25 : Contact.GridCertificate 132078 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨451,303,503,7,4590665,4195220259⟩,
    ⟨1442,783,1666,21,5171976,316439611601⟩]) (by decide +kernel)

theorem box4_26 : Contact.GridCertificate 132078 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨344,229,380,5,4809862,1412882111⟩,
    ⟨700,358,744,8,5350320,14880893229⟩]) (by decide +kernel)

theorem box4_27 : Contact.GridCertificate 132078 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨394,286,456,6,5047734,3243802969⟩,
    ⟨1477,817,1466,13,5528664,369547594842⟩]) (by decide +kernel)

theorem box4_28 : Contact.GridCertificate 132078 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨365,245,409,5,5320929,1986008526⟩,
    ⟨1500,1022,1203,3,5707008,678381399375⟩]) (by decide +kernel)

theorem box4_29 : Contact.GridCertificate 132078 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨310,208,345,4,5565522,1052881171⟩,
    ⟨782,383,764,6,5885352,22897931948⟩]) (by decide +kernel)

theorem box4_30 : Contact.GridCertificate 132078 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨250,180,276,3,5803929,533498811⟩,
    ⟨727,346,728,6,6063696,16220524789⟩]) (by decide +kernel)

theorem box4_31 : Contact.GridCertificate 132078 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨189,121,202,2,6054789,130788960⟩,
    ⟨1555,684,1666,15,6242040,302079285468⟩]) (by decide +kernel)

theorem box4_32 : Contact.GridCertificate 132078 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨194,127,209,2,6336810,159183241⟩,
    ⟨171,91,166,1,6420384,64729374⟩]) (by decide +kernel)

theorem box4_33 : Contact.GridCertificate 132078 33 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨201,132,216,2,6571814,188962196⟩,
    ⟨833,358,920,8,6598728,25056201766⟩]) (by decide +kernel)

theorem box4_34 : Contact.GridCertificate 132078 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨210,138,224,2,6777072,229305024⟩]) (by decide +kernel)

theorem box4_35 : Contact.GridCertificate 132078 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨364,262,414,4,6955416,2846215643⟩]) (by decide +kernel)

theorem box4_36 : Contact.GridCertificate 132078 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨381,257,429,4,7133760,2977921188⟩]) (by decide +kernel)

theorem box4_37 : Contact.GridCertificate 132078 37 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨449,323,531,5,7312104,7302514938⟩]) (by decide +kernel)

theorem box4_38 : Contact.GridCertificate 132078 38 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨463,322,540,5,7490448,7569312705⟩]) (by decide +kernel)

theorem box4_39 : Contact.GridCertificate 132078 39 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨402,278,462,4,7668792,4316672161⟩]) (by decide +kernel)

theorem box4_40 : Contact.GridCertificate 132078 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨617,437,697,6,7847136,25326222216⟩]) (by decide +kernel)

theorem box4_41 : Contact.GridCertificate 132078 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨634,451,718,6,8025480,29395358562⟩]) (by decide +kernel)

theorem box4_42 : Contact.GridCertificate 132078 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨321,245,376,3,8203824,2401724704⟩]) (by decide +kernel)

theorem box5_21 : Contact.GridCertificate 132078 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1521,946,1619,28,3163177,381616839829⟩,
    ⟨275,180,286,4,3976206,486437284⟩,
    ⟨538,372,614,8,4636944,10211372826⟩]) (by decide +kernel)

theorem box5_22 : Contact.GridCertificate 132078 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1860,1181,2015,33,3494984,960141991529⟩,
    ⟨164,108,169,2,4597923,65820949⟩,
    ⟨543,421,628,7,4815288,15651673257⟩]) (by decide +kernel)

theorem box5_23 : Contact.GridCertificate 132078 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨892,571,970,15,3784466,53895181558⟩,
    ⟨180,118,183,2,4993632,98071108⟩]) (by decide +kernel)

theorem box5_24 : Contact.GridCertificate 132078 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨576,369,622,9,4055948,9644771633⟩,
    ⟨667,467,744,9,5171976,25508894823⟩]) (by decide +kernel)

theorem box5_25 : Contact.GridCertificate 132078 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨477,304,512,7,4296837,4596890067⟩,
    ⟨637,388,696,8,5350320,15593787927⟩]) (by decide +kernel)

theorem box5_26 : Contact.GridCertificate 132078 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨359,238,387,5,4609392,1672299669⟩,
    ⟨1222,756,1362,15,5528664,237974782249⟩]) (by decide +kernel)

theorem box5_27 : Contact.GridCertificate 132078 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨308,201,329,4,4864048,891283630⟩,
    ⟨1128,625,1264,14,5707008,135292852116⟩]) (by decide +kernel)

theorem box5_28 : Contact.GridCertificate 132078 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨621,440,708,9,5092770,19900667977⟩,
    ⟨720,368,785,8,5885352,18768909495⟩]) (by decide +kernel)

theorem box5_29 : Contact.GridCertificate 132078 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨862,611,981,12,5332420,76497242705⟩,
    ⟨727,387,718,6,6063696,20999837686⟩]) (by decide +kernel)

theorem box5_30 : Contact.GridCertificate 132078 30 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨681,481,773,9,5622337,30387817047⟩,
    ⟨1532,831,1759,18,6242040,489046166578⟩]) (by decide +kernel)

theorem box5_31 : Contact.GridCertificate 132078 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨269,174,290,3,5864998,574932677⟩,
    ⟨539,312,561,5,6420384,7910728785⟩]) (by decide +kernel)

theorem box5_32 : Contact.GridCertificate 132078 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨202,128,212,2,6105881,172076111⟩,
    ⟨572,270,599,5,6598728,6688539049⟩]) (by decide +kernel)

theorem box5_33 : Contact.GridCertificate 132078 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨280,192,307,3,6369774,830766817⟩,
    ⟨1199,764,1165,7,6777072,288214535226⟩]) (by decide +kernel)

theorem box5_34 : Contact.GridCertificate 132078 34 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨291,189,316,3,6535084,862535301⟩,
    ⟨1139,763,1012,4,6955416,269446182931⟩]) (by decide +kernel)

theorem box5_35 : Contact.GridCertificate 132078 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨296,198,326,3,6868223,1037794852⟩,
    ⟨664,397,719,6,7133760,22397236348⟩]) (by decide +kernel)

theorem box5_36 : Contact.GridCertificate 132078 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨698,521,819,8,7078472,46486354939⟩,
    ⟨765,477,617,1,7312104,47922838652⟩]) (by decide +kernel)

theorem box5_37 : Contact.GridCertificate 132078 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨230,148,245,2,7344839,345216120⟩,
    ⟨1522,1086,1207,3,7490448,972497046093⟩]) (by decide +kernel)

theorem box5_38 : Contact.GridCertificate 132078 38 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨242,157,254,2,7562252,432741012⟩,
    ⟨534,354,601,4,7668792,14848331076⟩]) (by decide +kernel)

theorem box5_39 : Contact.GridCertificate 132078 39 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨242,157,258,2,7800912,450521656⟩,
    ⟨534,354,598,4,7847136,14710191463⟩]) (by decide +kernel)

theorem box5_40 : Contact.GridCertificate 132078 40 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨421,305,481,4,8025480,6054540872⟩]) (by decide +kernel)

theorem box6_23 : Contact.GridCertificate 132078 23 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1897,1143,1957,30,3311391,932528823655⟩,
    ⟨1116,717,1192,17,3951757,142816678411⟩,
    ⟨278,184,283,3,5171976,624605129⟩]) (by decide +kernel)

theorem box6_24 : Contact.GridCertificate 132078 24 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1050,646,1101,16,3690364,97312089482⟩,
    ⟨261,166,265,3,4742577,421853732⟩,
    ⟨247,139,237,2,5350320,280412856⟩]) (by decide +kernel)

theorem box6_25 : Contact.GridCertificate 132078 25 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨822,514,870,12,4020406,39779017679⟩,
    ⟨269,180,281,3,5362530,584291024⟩,
    ⟨1127,758,1325,14,5528664,240796236011⟩]) (by decide +kernel)

theorem box6_26 : Contact.GridCertificate 132078 26 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨702,455,752,10,4300590,23941323385⟩,
    ⟨125,77,122,1,5707008,21214406⟩]) (by decide +kernel)

theorem box6_27 : Contact.GridCertificate 132078 27 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨966,641,1065,14,4567995,96812090659⟩,
    ⟨443,307,482,5,5885352,5284553575⟩]) (by decide +kernel)

theorem box6_28 : Contact.GridCertificate 132078 28 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨453,298,492,6,4837111,4613039589⟩,
    ⟨510,347,571,6,6063696,9368524657⟩]) (by decide +kernel)

theorem box6_29 : Contact.GridCertificate 132078 29 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨401,261,433,5,5111084,2827543214⟩,
    ⟨165,87,148,1,6242040,45585851⟩]) (by decide +kernel)

theorem box6_30 : Contact.GridCertificate 132078 30 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨569,395,619,7,5356638,13832498233⟩,
    ⟨162,81,149,1,6420384,39458853⟩]) (by decide +kernel)

theorem box6_31 : Contact.GridCertificate 132078 31 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨426,284,465,5,5668833,4089509031⟩,
    ⟨368,225,371,3,6598728,1964823310⟩]) (by decide +kernel)

theorem box6_32 : Contact.GridCertificate 132078 32 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨356,237,389,4,5919802,2035204876⟩,
    ⟨562,291,592,5,6777072,7943598969⟩]) (by decide +kernel)

theorem box6_33 : Contact.GridCertificate 132078 33 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨522,356,582,6,6147103,10512311553⟩,
    ⟨381,180,387,3,6955416,1316932726⟩]) (by decide +kernel)

theorem box6_34 : Contact.GridCertificate 132078 34 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨386,251,418,4,6400629,2777732644⟩,
    ⟨1000,510,1093,9,7133760,85807766920⟩]) (by decide +kernel)

theorem box6_35 : Contact.GridCertificate 132078 35 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨310,210,331,3,6600166,1262098538⟩,
    ⟨492,327,473,3,7312104,8523631562⟩]) (by decide +kernel)

theorem box6_36 : Contact.GridCertificate 132078 36 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨316,206,341,3,6920620,1303225272⟩,
    ⟨1639,772,1825,15,7490448,538873920739⟩]) (by decide +kernel)

theorem box6_37 : Contact.GridCertificate 132078 37 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨324,211,350,3,7144815,1470181573⟩,
    ⟨1430,712,1598,13,7668792,359523548017⟩]) (by decide +kernel)

theorem box6_38 : Contact.GridCertificate 132078 38 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨334,216,360,3,7369913,1665316032⟩,
    ⟨755,405,823,6,7847136,33858399638⟩]) (by decide +kernel)

theorem box7_25 : Contact.GridCertificate 132078 25 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2639,1449,2675,37,3472292,3116503422790⟩,
    ⟨1620,982,1678,22,3972911,587608664987⟩,
    ⟨209,127,205,2,5029659,162749083⟩,
    ⟨1278,779,1407,15,5707008,295062972743⟩]) (by decide +kernel)

theorem box7_26 : Contact.GridCertificate 132078 26 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1454,831,1506,20,3872541,332875034332⟩,
    ⟨422,264,439,5,4807119,3090919723⟩,
    ⟨205,133,215,2,5885352,202061306⟩]) (by decide +kernel)

theorem box7_27 : Contact.GridCertificate 132078 27 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1049,634,1101,14,4231818,106848853756⟩,
    ⟨217,137,216,2,5543152,219450688⟩,
    ⟨323,168,340,3,6063696,836425883⟩]) (by decide +kernel)

theorem box7_28 : Contact.GridCertificate 132078 28 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1287,792,1372,17,4504671,264791945831⟩,
    ⟨218,140,224,2,6082730,251926186⟩,
    ⟨118,68,85,0,6242040,14895996⟩]) (by decide +kernel)

theorem box7_29 : Contact.GridCertificate 132078 29 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨649,397,688,8,4809162,17188575974⟩,
    ⟨400,275,428,4,6420384,3681520695⟩]) (by decide +kernel)

theorem box7_30 : Contact.GridCertificate 132078 30 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨665,406,710,8,5057123,19554984410⟩,
    ⟨153,83,148,1,6598728,41632240⟩]) (by decide +kernel)

theorem box7_31 : Contact.GridCertificate 132078 31 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨919,586,996,11,5343055,82623606301⟩,
    ⟨1039,721,1177,11,6777072,198431855180⟩]) (by decide +kernel)

theorem box7_32 : Contact.GridCertificate 132078 32 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨677,452,743,8,5596064,27822155229⟩,
    ⟨1029,616,1131,10,6955416,136137126793⟩]) (by decide +kernel)

theorem box7_33 : Contact.GridCertificate 132078 33 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨468,300,501,5,5875091,5750380675⟩,
    ⟨358,212,374,3,7133760,1792143913⟩]) (by decide +kernel)

theorem box7_34 : Contact.GridCertificate 132078 34 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨716,481,793,8,6136708,37687085268⟩,
    ⟨342,191,372,3,7312104,1398090772⟩]) (by decide +kernel)

theorem box7_35 : Contact.GridCertificate 132078 35 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨323,199,337,3,6362602,1199271191⟩,
    ⟨693,412,696,5,7490448,27070352424⟩]) (by decide +kernel)

theorem box7_36 : Contact.GridCertificate 132078 36 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨334,209,348,3,6624046,1451528239⟩,
    ⟨689,369,764,6,7668792,23228930959⟩]) (by decide +kernel)

theorem box8_28 : Contact.GridCertificate 132078 28 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1017,556,1018,12,4014886,76065788315⟩,
    ⟨697,424,722,8,4796812,23157408623⟩,
    ⟨240,150,243,2,6420384,369044725⟩]) (by decide +kernel)

theorem box8_29 : Contact.GridCertificate 132078 29 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1014,576,1042,12,4428833,87048321739⟩,
    ⟨234,140,230,2,5640830,276921945⟩,
    ⟨767,416,811,7,6598728,32557255155⟩]) (by decide +kernel)

theorem box8_30 : Contact.GridCertificate 132078 30 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨795,460,819,9,4738798,35223558996⟩,
    ⟨241,149,242,2,6284854,360717067⟩,
    ⟨305,222,271,1,6777072,1621473183⟩]) (by decide +kernel)

theorem box8_31 : Contact.GridCertificate 132078 31 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨634,377,659,7,5031530,15595208254⟩,
    ⟨251,162,255,2,6868134,495068714⟩,
    ⟨705,560,643,3,6955416,59411069134⟩]) (by decide +kernel)

theorem box8_32 : Contact.GridCertificate 132078 32 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨659,391,685,7,5296166,18618567679⟩,
    ⟨362,242,377,3,7133760,2506423795⟩]) (by decide +kernel)

theorem box8_33 : Contact.GridCertificate 132078 33 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨483,302,507,5,5608553,6191051336⟩,
    ⟨357,253,378,3,7312104,2783087827⟩]) (by decide +kernel)

theorem box9_30 : Contact.GridCertificate 132078 30 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1521,831,1541,17,4391644,424825228191⟩,
    ⟨602,360,613,6,5270160,13381417310⟩,
    ⟨278,181,274,2,6955416,775761025⟩]) (by decide +kernel)

theorem box12_4 : Contact.GridCertificate 132078 4 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1176,409,947,11,1191391,44107221622⟩,
    ⟨2414,875,1975,23,1483877,876559302461⟩,
    ⟨2276,852,1891,22,1679725,758391273946⟩,
    ⟨2800,1065,2350,27,1835727,1836446293388⟩,
    ⟨2845,1078,2404,27,1968533,1985917221070⟩,
    ⟨2590,1019,2211,25,2091930,1489271998086⟩,
    ⟨2040,793,1745,19,2200373,568631509208⟩,
    ⟨2729,1074,2358,26,2302549,1901161211702⟩,
    ⟨2176,895,1895,21,2397974,845036810544⟩,
    ⟨2246,902,1958,21,2494605,930463694793⟩,
    ⟨2219,910,1950,21,2598534,936267567748⟩,
    ⟨1998,835,1768,19,2693974,646890287019⟩,
    ⟨2253,976,2015,22,2803018,1139410914467⟩,
    ⟨2819,1092,2456,23,2853504,2272124816330⟩]) (by decide +kernel)

theorem box12_5 : Contact.GridCertificate 132078 5 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2712,954,2195,26,1295050,1291145308831⟩,
    ⟨1934,689,1588,18,1556181,354729304293⟩,
    ⟨2653,942,2196,24,1736393,1285698752904⟩,
    ⟨2721,999,2278,25,1889703,1547747649671⟩,
    ⟨1718,658,1452,16,2007578,269617615689⟩,
    ⟨2507,986,2142,24,2119469,1312572135826⟩,
    ⟨2923,1116,2502,27,2228048,2336625095585⟩,
    ⟨2193,848,1885,20,2320942,767162105349⟩,
    ⟨2053,807,1779,19,2416318,616236106139⟩,
    ⟨2384,941,2076,22,2504474,1146262589727⟩,
    ⟨2237,909,1964,21,2601130,951203027291⟩,
    ⟨2660,1131,2364,26,2688039,2106574069002⟩,
    ⟨2528,1007,2232,23,2778983,1534769446947⟩,
    ⟨2660,1122,2375,25,2893804,2132322483176⟩,
    ⟨2171,951,1963,21,3017624,1034683330815⟩,
    ⟨1080,582,876,4,3031848,95766001443⟩]) (by decide +kernel)

theorem box12_6 : Contact.GridCertificate 132078 6 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1659,601,1353,16,1390759,192779393355⟩,
    ⟨2125,776,1757,20,1654307,548331246144⟩,
    ⟨2278,834,1899,21,1815146,746754968482⟩,
    ⟨2263,843,1905,21,1951409,767216370064⟩,
    ⟨1925,739,1635,18,2075210,432105013928⟩,
    ⟨2449,979,2107,24,2158989,1243056669232⟩,
    ⟨2442,957,2101,23,2262631,1200271933664⟩,
    ⟨2626,1058,2276,25,2355579,1715959982008⟩,
    ⟨1954,767,1695,18,2435491,506209410936⟩,
    ⟨2529,1030,2214,24,2521346,1545486214059⟩,
    ⟨2246,910,1972,21,2608193,962955886126⟩,
    ⟨2752,1137,2433,26,2700601,2287262818901⟩,
    ⟨2306,922,2037,21,2780275,1070055043991⟩,
    ⟨2725,1119,2422,25,2880529,2227953252873⟩,
    ⟨2063,908,1864,20,2991942,848659359598⟩,
    ⟨1997,881,1811,19,3126627,761242534517⟩,
    ⟨1721,757,1544,15,3210192,421727632632⟩]) (by decide +kernel)

theorem box12_7 : Contact.GridCertificate 132078 7 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1616,609,1332,16,1493891,189608187038⟩,
    ⟨2345,858,1948,22,1724672,826856253211⟩,
    ⟨2578,958,2162,24,1890017,1274893998515⟩,
    ⟨2289,856,1932,21,2017109,816970500420⟩,
    ⟨2703,1017,2300,25,2122643,1637271390528⟩,
    ⟨2800,1077,2399,26,2229308,1995380529983⟩,
    ⟨2800,1048,2398,25,2296549,1919484074933⟩,
    ⟨2320,936,2013,22,2377798,1051172278183⟩,
    ⟨1925,768,1675,18,2445109,492675554692⟩,
    ⟨2517,1032,2204,24,2508315,1533841912670⟩,
    ⟨2058,823,1801,19,2579028,659269531951⟩,
    ⟨2096,828,1835,19,2622291,698661758579⟩,
    ⟨2793,1111,2463,26,2671192,2256640703193⟩,
    ⟨2462,1060,2195,24,2739261,1596553801521⟩,
    ⟨2119,885,1888,20,2823929,834552171500⟩,
    ⟨2371,989,2117,22,2923770,1322838666628⟩,
    ⟨2341,953,2089,21,3005789,1214276916328⟩,
    ⟨2152,924,1944,20,3130851,975530832630⟩,
    ⟨2294,1036,2101,22,3276066,1419619100836⟩,
    ⟨1758,779,1583,15,3388536,475445305286⟩]) (by decide +kernel)

theorem box12_8 : Contact.GridCertificate 132078 8 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2271,825,1876,22,1525868,703254143480⟩,
    ⟨2343,827,1938,21,1736829,773535120563⟩,
    ⟨2548,962,2141,24,1898999,1253764505275⟩,
    ⟨2279,855,1926,21,2025219,808973843757⟩,
    ⟨2224,817,1885,20,2104144,716002165776⟩,
    ⟨1946,754,1664,18,2198480,468469948408⟩,
    ⟨2236,873,1926,21,2274138,840367790245⟩,
    ⟨1985,766,1708,18,2337804,514748939888⟩,
    ⟨2539,1018,2207,24,2413408,1500183893702⟩,
    ⟨2491,981,2167,23,2478007,1357632402619⟩,
    ⟨2589,1029,2263,24,2549047,1629226999786⟩,
    ⟨2419,1001,2131,23,2610437,1352558334865⟩,
    ⟨2145,880,1891,20,2672021,829219143792⟩,
    ⟨2385,1021,2122,23,2735789,1389412485527⟩,
    ⟨2460,1013,2187,23,2814820,1475640934330⟩,
    ⟨1922,818,1717,18,2892901,590778670183⟩,
    ⟨2183,902,1952,20,2976900,940730782366⟩,
    ⟨2021,869,1825,19,3070778,755881472712⟩,
    ⟨1723,744,1562,16,3184110,407675306725⟩,
    ⟨2207,990,2025,21,3332293,1209397936485⟩,
    ⟨1630,732,1500,15,3517860,367220281495⟩,
    ⟨1551,837,1479,16,3566880,446601697861⟩]) (by decide +kernel)

end Aster71.Biv
end
end UnitGrid01

section UnitGrid00
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box12_9 : Contact.GridCertificate 132078 9 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2261,854,1889,22,1731323,759599226586⟩,
    ⟨2657,1001,2236,25,1921393,1483291748262⟩,
    ⟨2554,978,2168,24,2055408,1332788723114⟩,
    ⟨2645,1022,2263,25,2156905,1586892976983⟩,
    ⟨2248,876,1931,21,2247613,851290757075⟩,
    ⟨2563,1014,2213,24,2325709,1499580824271⟩,
    ⟨2446,977,2123,23,2398593,1280296079496⟩,
    ⟨2562,1019,2231,24,2457617,1543998655083⟩,
    ⟨2467,995,2155,23,2525188,1375349265687⟩,
    ⟨2490,993,2181,23,2591544,1411461638174⟩,
    ⟨2512,1001,2205,23,2645633,1472721941240⟩,
    ⟨2352,973,2079,22,2713691,1225828328200⟩,
    ⟨2575,1056,2285,24,2790976,1752760905473⟩,
    ⟨2394,986,2128,22,2861194,1332550488061⟩,
    ⟨2242,949,2009,21,2948014,1092769435113⟩,
    ⟨2447,1035,2206,23,3038213,1570947302761⟩,
    ⟨2427,1062,2204,23,3154020,1647562348595⟩,
    ⟨1829,808,1667,17,3289635,548948257885⟩,
    ⟨1889,875,1745,18,3451994,701220395381⟩,
    ⟨1286,610,1196,12,3669782,160974247870⟩,
    ⟨1187,574,1107,11,3745224,122474961714⟩]) (by decide +kernel)

theorem box12_10 : Contact.GridCertificate 132078 10 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2188,823,1839,21,1828358,673332741915⟩,
    ⟨2690,1000,2273,25,1995277,1542121978496⟩,
    ⟨2676,1019,2279,25,2113039,1606351282997⟩,
    ⟨2596,997,2221,24,2210264,1466249733958⟩,
    ⟨2543,1006,2193,24,2282098,1444634626104⟩,
    ⟨2392,933,2064,22,2354693,1112190970483⟩,
    ⟨2445,977,2126,23,2421295,1284806309828⟩,
    ⟨2577,1031,2245,24,2475810,1603408312671⟩,
    ⟨2468,995,2158,23,2538081,1380149680229⟩,
    ⟨2599,1035,2278,24,2599649,1674558071189⟩,
    ⟨2496,1001,2194,23,2647163,1454564525761⟩,
    ⟨2399,968,2113,22,2700401,1263937034454⟩,
    ⟨2474,1014,2192,23,2767201,1487212722491⟩,
    ⟨2616,1063,2321,24,2824776,1845794519658⟩,
    ⟨2243,951,2004,21,2891233,1090649132760⟩,
    ⟨2425,1043,2180,23,2959737,1548474187905⟩,
    ⟨2318,995,2094,22,3036124,1302171772337⟩,
    ⟨2267,969,2049,21,3138392,1195221269323⟩,
    ⟨2265,981,2060,21,3250417,1240690053962⟩,
    ⟨2010,902,1849,19,3393000,839598585145⟩,
    ⟨1513,685,1399,14,3573575,279214584561⟩,
    ⟨1170,565,1099,11,3820301,116433862955⟩,
    ⟨1044,489,968,9,3923568,70017153629⟩]) (by decide +kernel)

theorem box12_11 : Contact.GridCertificate 132078 11 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2504,912,2098,23,1883503,1095723457881⟩,
    ⟨2318,884,1969,22,2022225,895689007776⟩,
    ⟨2459,940,2098,23,2132254,1157435169744⟩,
    ⟨2474,957,2121,23,2226843,1229182063884⟩,
    ⟨2429,959,2098,23,2291465,1200828540256⟩,
    ⟨2453,971,2123,23,2348182,1265811638681⟩,
    ⟨2410,931,2084,22,2398638,1134503202570⟩,
    ⟨2486,978,2161,23,2448917,1340705345859⟩,
    ⟨2512,993,2185,23,2490263,1418234090026⟩,
    ⟨2579,1037,2254,24,2530503,1637266354901⟩,
    ⟨2357,953,2067,22,2573080,1161597960270⟩,
    ⟨2548,1037,2244,24,2616136,1618940747567⟩,
    ⟨2493,1002,2192,23,2641618,1454110192909⟩,
    ⟨2451,1008,2164,23,2662025,1424398400340⟩,
    ⟨2280,928,2010,21,2695737,1048480756599⟩,
    ⟨2495,1013,2206,23,2749902,1508246550530⟩,
    ⟨2475,1014,2198,23,2798162,1497351187990⟩,
    ⟨2512,1035,2231,23,2848999,1616698917161⟩,
    ⟨2480,1037,2215,23,2913150,1593713689985⟩,
    ⟨2482,1034,2225,23,2978064,1602427232256⟩,
    ⟨2548,1053,2282,23,3047290,1768233377984⟩,
    ⟨2262,970,2046,21,3139304,1193331297454⟩,
    ⟨2461,1072,2241,23,3240801,1749687638292⟩,
    ⟨1898,859,1745,18,3364924,676354287234⟩,
    ⟨1603,737,1482,15,3527040,361163520875⟩,
    ⟨1382,662,1293,13,3742695,221747585788⟩,
    ⟨1186,597,1122,11,4050737,137091045264⟩,
    ⟨1094,668,1064,11,4101912,149800486489⟩]) (by decide +kernel)

theorem edge_46_3 : Contact.GridCertificate 132078 46 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨470,311,527,4,8738856,7689821449⟩]) (by decide +kernel)

theorem edge_47_3 : Contact.GridCertificate 132078 47 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨382,259,424,3,8917200,3628197112⟩]) (by decide +kernel)

theorem edge_48_3 : Contact.GridCertificate 132078 48 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨284,190,307,2,9095544,1055572043⟩]) (by decide +kernel)

theorem edge_49_3 : Contact.GridCertificate 132078 49 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨338,246,408,3,9273888,2965029221⟩]) (by decide +kernel)

theorem edge_50_3 : Contact.GridCertificate 132078 50 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨540,404,604,4,9452232,20146733235⟩]) (by decide +kernel)

theorem edge_43_4 : Contact.GridCertificate 132078 43 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨742,528,849,7,8382168,57358857091⟩]) (by decide +kernel)

theorem edge_44_4 : Contact.GridCertificate 132078 44 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨263,173,279,2,8560512,676369690⟩]) (by decide +kernel)

theorem edge_45_4 : Contact.GridCertificate 132078 45 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨274,183,292,2,8738856,864264984⟩]) (by decide +kernel)

theorem edge_46_4 : Contact.GridCertificate 132078 46 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨391,271,423,3,8917200,4077369781⟩]) (by decide +kernel)

theorem edge_47_4 : Contact.GridCertificate 132078 47 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨276,190,299,2,9095544,1003808062⟩]) (by decide +kernel)

theorem edge_48_4 : Contact.GridCertificate 132078 48 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨284,190,307,2,9273888,1072665138⟩]) (by decide +kernel)

theorem edge_41_5 : Contact.GridCertificate 132078 41 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨253,166,272,2,8203824,585419614⟩]) (by decide +kernel)

theorem edge_42_5 : Contact.GridCertificate 132078 42 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨362,245,394,3,8382168,2738138781⟩]) (by decide +kernel)

theorem edge_43_5 : Contact.GridCertificate 132078 43 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨270,176,287,2,8560512,767427014⟩]) (by decide +kernel)

theorem edge_44_5 : Contact.GridCertificate 132078 44 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨273,180,292,2,8738856,844856113⟩]) (by decide +kernel)

theorem edge_45_5 : Contact.GridCertificate 132078 45 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨280,186,296,2,8917200,943994898⟩]) (by decide +kernel)

theorem edge_46_5 : Contact.GridCertificate 132078 46 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨279,182,301,2,9095544,937108699⟩]) (by decide +kernel)

theorem edge_47_5 : Contact.GridCertificate 132078 47 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨415,307,447,3,9273888,6375365785⟩]) (by decide +kernel)

theorem edge_39_6 : Contact.GridCertificate 132078 39 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨245,156,260,2,7635969,461949442⟩,
    ⟨548,231,578,4,8025480,5141074621⟩]) (by decide +kernel)

theorem edge_40_6 : Contact.GridCertificate 132078 40 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨438,297,486,4,7832416,5973255062⟩,
    ⟨220,99,214,1,8203824,153277514⟩]) (by decide +kernel)

theorem edge_41_6 : Contact.GridCertificate 132078 41 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨359,238,389,3,8112077,2528746413⟩,
    ⟨584,365,590,4,8382168,15684818528⟩]) (by decide +kernel)

theorem edge_42_6 : Contact.GridCertificate 132078 42 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨461,314,513,4,8359275,7782333601⟩,
    ⟨395,226,272,0,8560512,2606700591⟩]) (by decide +kernel)

theorem edge_43_6 : Contact.GridCertificate 132078 43 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨269,174,287,2,8621178,761227961⟩,
    ⟨432,288,369,1,8738856,6189948439⟩]) (by decide +kernel)

theorem edge_44_6 : Contact.GridCertificate 132078 44 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨374,256,414,3,8875077,3503298559⟩,
    ⟨265,116,238,1,8917200,288522006⟩]) (by decide +kernel)

theorem edge_45_6 : Contact.GridCertificate 132078 45 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨284,184,302,2,9095544,984381476⟩]) (by decide +kernel)

theorem edge_37_7 : Contact.GridCertificate 132078 37 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨244,149,251,2,6887920,388927912⟩,
    ⟨179,80,175,1,7847136,58139214⟩]) (by decide +kernel)

theorem edge_38_7 : Contact.GridCertificate 132078 38 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨439,288,472,4,7157110,5286385121⟩,
    ⟨179,80,178,1,8025480,60583642⟩]) (by decide +kernel)

theorem edge_39_7 : Contact.GridCertificate 132078 39 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨348,224,373,3,7453251,2023130073⟩,
    ⟨1063,539,1182,9,8203824,121785731251⟩]) (by decide +kernel)

theorem edge_40_7 : Contact.GridCertificate 132078 40 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨357,240,383,3,7708716,2528308072⟩,
    ⟨908,422,935,6,8382168,52497525139⟩]) (by decide +kernel)

theorem edge_41_7 : Contact.GridCertificate 132078 41 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨349,247,385,3,7912402,2738379217⟩,
    ⟨609,276,633,4,8560512,10017718288⟩]) (by decide +kernel)

theorem edge_42_7 : Contact.GridCertificate 132078 42 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨273,173,285,2,8197277,751356676⟩,
    ⟨817,460,931,7,8738856,56356836799⟩]) (by decide +kernel)

theorem edge_34_8 : Contact.GridCertificate 132078 34 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨681,417,721,7,5843387,24416093768⟩,
    ⟨314,191,300,2,7490448,1087685004⟩]) (by decide +kernel)

theorem edge_35_8 : Contact.GridCertificate 132078 35 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨606,371,642,6,6116934,15643757405⟩,
    ⟨429,299,486,4,7668792,6278977402⟩]) (by decide +kernel)

theorem edge_36_8 : Contact.GridCertificate 132078 36 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨425,264,450,4,6413760,3953508303⟩,
    ⟨818,483,902,7,7847136,59413130777⟩]) (by decide +kernel)

theorem edge_37_8 : Contact.GridCertificate 132078 37 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨438,289,464,4,6710651,5221848194⟩,
    ⟨808,469,906,7,8025480,56235846347⟩]) (by decide +kernel)

theorem edge_38_8 : Contact.GridCertificate 132078 38 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨627,419,685,6,6948794,24161596642⟩,
    ⟨476,314,533,4,8203824,8878880362⟩]) (by decide +kernel)

theorem edge_39_8 : Contact.GridCertificate 132078 39 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨548,355,595,5,7199303,13293967774⟩,
    ⟨781,442,785,5,8382168,44060042999⟩]) (by decide +kernel)

theorem edge_40_8 : Contact.GridCertificate 132078 40 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨368,233,387,3,7435113,2480889731⟩,
    ⟨227,157,224,1,8560512,505358173⟩]) (by decide +kernel)

theorem edge_31_9 : Contact.GridCertificate 132078 31 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨760,418,765,8,4609020,26953956275⟩,
    ⟨424,263,434,4,5713307,3660627102⟩,
    ⟨182,107,171,1,7133760,109156463⟩]) (by decide +kernel)

theorem edge_32_9 : Contact.GridCertificate 132078 32 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨764,434,783,8,4965490,30984373507⟩,
    ⟨264,159,260,2,6464069,511150846⟩,
    ⟨694,357,704,5,7312104,21058527380⟩]) (by decide +kernel)

theorem edge_33_9 : Contact.GridCertificate 132078 33 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨686,398,708,7,5261058,21719113482⟩,
    ⟨268,167,270,2,7068613,625740689⟩,
    ⟨522,267,557,4,7490448,7077105886⟩]) (by decide +kernel)

theorem edge_34_9 : Contact.GridCertificate 132078 34 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨711,408,735,7,5545713,25184632328⟩,
    ⟨180,109,170,1,7634093,112120376⟩,
    ⟨104,67,88,0,7668792,16817054⟩]) (by decide +kernel)

theorem edge_35_9 : Contact.GridCertificate 132078 35 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨607,369,640,6,5847357,15788583675⟩,
    ⟨404,261,416,3,7847136,3897168413⟩]) (by decide +kernel)

theorem edge_36_9 : Contact.GridCertificate 132078 36 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨615,388,655,6,6147535,18681999703⟩,
    ⟨478,331,525,4,8025480,9792566788⟩]) (by decide +kernel)

theorem edge_37_9 : Contact.GridCertificate 132078 37 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨553,334,578,5,6391270,11064918702⟩,
    ⟨323,217,320,2,8203824,1732401505⟩]) (by decide +kernel)

theorem edge_38_9 : Contact.GridCertificate 132078 38 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨460,293,481,4,6700025,6041240627⟩,
    ⟨337,224,330,2,8382168,2016067977⟩]) (by decide +kernel)

theorem edge_5_13 : Contact.GridCertificate 132078 5 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1658,606,1355,15,1515443,211586891960⟩,
    ⟨2346,842,1936,20,1821048,855108479809⟩,
    ⟨1711,650,1437,15,2053880,276576441398⟩,
    ⟨1890,711,1599,16,2258740,416619636949⟩,
    ⟨1895,726,1620,16,2448162,447147257080⟩,
    ⟨1654,651,1429,14,2626692,279304256795⟩,
    ⟨1465,568,1271,12,2777131,170372264640⟩,
    ⟨1980,815,1745,17,2953919,654306366872⟩,
    ⟨1888,781,1677,16,3142075,559205234242⟩,
    ⟨1767,860,1618,17,3210192,598814760048⟩]) (by decide +kernel)

theorem edge_6_13 : Contact.GridCertificate 132078 6 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨2078,718,1692,18,1478699,474994660851⟩,
    ⟨1525,555,1258,13,1818703,155541842763⟩,
    ⟨2407,902,2022,21,2066370,1063267214101⟩,
    ⟨1974,758,1675,17,2274205,516161276606⟩,
    ⟨1627,640,1396,14,2461859,255312646119⟩,
    ⟨1623,652,1407,14,2633799,269488174854⟩,
    ⟨1955,799,1713,17,2803551,601761416225⟩,
    ⟨2084,861,1841,18,2976369,812186095408⟩,
    ⟨1961,832,1750,17,3155003,685438334914⟩,
    ⟨1513,656,1362,13,3349900,258540856210⟩,
    ⟨1065,529,851,3,3388536,84052500235⟩]) (by decide +kernel)

theorem edge_7_13 : Contact.GridCertificate 132078 7 13 (Raw.primary.price 13) :=
  grid_sound (xs:=[
    ⟨933,340,765,8,1635807,21308859918⟩,
    ⟨951,353,787,8,1876910,24416216536⟩,
    ⟨959,364,801,8,2060718,26957189009⟩,
    ⟨1241,456,1043,10,2236041,73503712054⟩,
    ⟨1199,464,1022,10,2411589,72171466467⟩,
    ⟨1238,470,1059,10,2541312,80736232818⟩,
    ⟨1235,471,1064,10,2644691,82002141077⟩,
    ⟨1186,485,1033,10,2752579,80546937255⟩,
    ⟨1155,488,1016,10,2838572,78173102876⟩,
    ⟨958,398,841,8,2883864,35946328676⟩,
    ⟨1089,442,958,9,2981687,58135623879⟩,
    ⟨969,401,855,8,3010409,37996826743⟩,
    ⟨1035,451,923,9,3044950,55057345011⟩,
    ⟨1100,450,975,9,3164204,62860561422⟩,
    ⟨1178,510,1058,10,3328299,94116015491⟩,
    ⟨1139,521,1038,10,3481954,93484452482⟩,
    ⟨997,434,899,8,3566880,50260773414⟩]) (by decide +kernel)

theorem edge_8_13 : Contact.GridCertificate 132078 8 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨2344,847,1936,21,1652320,855219884398⟩,
    ⟨1604,599,1341,14,1966467,204935806735⟩,
    ⟨1322,491,1112,11,2180688,95964365958⟩,
    ⟨2160,799,1836,18,2359410,701629892110⟩,
    ⟨1958,772,1689,17,2523527,544928818959⟩,
    ⟨2239,878,1942,19,2684512,944005397584⟩,
    ⟨1765,708,1545,15,2842498,387608535445⟩,
    ⟨1287,538,1137,11,2980783,120253469208⟩,
    ⟨1788,734,1587,15,3149735,443864530191⟩,
    ⟨2100,895,1888,18,3332167,931686169116⟩,
    ⟨1393,620,1267,12,3536552,200005727972⟩,
    ⟨1865,893,1734,17,3745224,767546169470⟩]) (by decide +kernel)

theorem edge_9_13 : Contact.GridCertificate 132078 9 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1717,627,1431,15,1854819,256891456811⟩,
    ⟨1890,694,1588,16,2118153,391990349363⟩,
    ⟨1530,586,1300,13,2316394,186084907120⟩,
    ⟨1755,694,1505,15,2464964,349893048717⟩,
    ⟨2238,876,1935,19,2628266,931646662556⟩,
    ⟨2169,841,1885,18,2779141,823956275406⟩,
    ⟨2030,812,1781,17,2934018,683742985486⟩,
    ⟨2037,819,1801,17,3082826,714555468786⟩,
    ⟨1853,784,1662,16,3244804,550810848898⟩,
    ⟨1416,606,1278,12,3426117,195500893387⟩,
    ⟨1058,478,965,9,3618097,68898546382⟩,
    ⟨1520,702,1403,13,3880089,318104597732⟩,
    ⟨1314,530,1128,7,3923568,137106136068⟩]) (by decide +kernel)

theorem edge_10_13 : Contact.GridCertificate 132078 10 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1808,677,1522,16,1985944,337525574642⟩,
    ⟨1797,660,1516,15,2218521,324725309443⟩,
    ⟨1827,682,1552,15,2393641,365542605409⟩,
    ⟨1998,787,1721,17,2556547,591978298014⟩,
    ⟨1785,707,1548,15,2706454,388561959121⟩,
    ⟨1536,617,1345,13,2846056,222888037647⟩,
    ⟨1982,816,1752,17,2995948,662519482750⟩,
    ⟨1909,778,1695,16,3150020,570138645219⟩,
    ⟨1899,797,1702,16,3323487,603499501118⟩,
    ⟨2020,861,1827,17,3511496,815726884137⟩,
    ⟨1833,840,1688,16,3736173,654848257145⟩,
    ⟨1196,551,1107,10,4028596,122734970056⟩,
    ⟨560,267,508,4,4101912,6260816018⟩]) (by decide +kernel)

theorem edge_11_13 : Contact.GridCertificate 132078 11 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨2057,764,1738,18,2058545,564912704755⟩,
    ⟨2165,836,1847,19,2293428,761267399585⟩,
    ⟨2087,817,1793,18,2472039,689384281348⟩,
    ⟨1577,605,1358,13,2616578,220020262847⟩,
    ⟨2106,847,1837,18,2764662,783389979477⟩,
    ⟨1797,720,1574,15,2905186,419228631715⟩,
    ⟨1826,717,1607,15,3022135,437773137840⟩,
    ⟨1678,689,1490,14,3162356,345235516564⟩,
    ⟨1541,653,1381,13,3305732,265385031984⟩,
    ⟨1299,568,1175,11,3468670,144979786453⟩,
    ⟨1745,783,1597,15,3666943,511302657626⟩,
    ⟨1308,594,1207,11,3930180,169298174747⟩,
    ⟨847,411,791,7,4280256,34806531673⟩]) (by decide +kernel)

theorem edge_12_13 : Contact.GridCertificate 132078 12 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨2155,807,1824,19,2071447,692590135052⟩,
    ⟨1300,494,1103,11,2265753,95104071471⟩,
    ⟨2039,771,1742,17,2454859,587131045669⟩,
    ⟨1891,741,1633,16,2609045,473913925347⟩,
    ⟨2137,835,1859,18,2742543,785452298552⟩,
    ⟨2060,802,1798,17,2860955,683799995552⟩,
    ⟨1647,678,1454,14,2985805,314982054980⟩,
    ⟨1920,780,1701,16,3124031,578111040442⟩,
    ⟨2048,844,1825,17,3255265,782754149055⟩,
    ⟨1978,848,1789,17,3416697,751429082661⟩,
    ⟨1763,769,1606,15,3601401,500501048086⟩,
    ⟨1787,801,1640,15,3824790,571741272098⟩,
    ⟨1186,558,1105,10,4128553,125293022808⟩,
    ⟨782,353,726,6,4458600,22241704177⟩]) (by decide +kernel)

theorem edge_13_13 : Contact.GridCertificate 132078 13 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1877,693,1592,16,2183726,393405764960⟩,
    ⟨1702,627,1447,14,2369800,268746806627⟩,
    ⟨1811,734,1564,16,2480711,418182827348⟩,
    ⟨1753,698,1518,15,2620975,361303748142⟩,
    ⟨2072,796,1796,17,2751786,672293307529⟩,
    ⟨1746,710,1535,15,2865753,383498104224⟩,
    ⟨1946,764,1709,16,2983834,562070646881⟩,
    ⟨1857,782,1653,16,3094655,541045553215⟩,
    ⟨1538,642,1374,13,3215300,253572886812⟩,
    ⟨1879,801,1692,16,3364230,600582403539⟩,
    ⟨1755,776,1594,15,3523446,500209759341⟩,
    ⟨1531,687,1402,13,3718807,304389139999⟩,
    ⟨1212,541,1117,10,3966263,121049217973⟩,
    ⟨939,469,884,8,4301952,56238774705⟩,
    ⟨1234,794,1220,12,4636944,295810855448⟩]) (by decide +kernel)

theorem edge_14_13 : Contact.GridCertificate 132078 14 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1731,672,1473,15,2285615,312508561137⟩,
    ⟨1969,774,1696,17,2501952,553382407360⟩,
    ⟨1879,743,1629,16,2651363,473446187766⟩,
    ⟨2046,797,1780,17,2783121,659126003755⟩,
    ⟨2049,813,1793,17,2899213,697043252106⟩,
    ⟨1799,720,1586,15,3009504,427186855848⟩,
    ⟨1786,736,1586,15,3134781,445636827759⟩,
    ⟨1952,794,1737,16,3258716,630390179544⟩,
    ⟨1543,655,1390,13,3391980,271333429137⟩,
    ⟨1885,816,1713,16,3556275,642151415104⟩,
    ⟨1535,683,1408,13,3754575,304095977198⟩,
    ⟨1421,647,1318,12,4000736,240174892612⟩,
    ⟨1091,515,1022,9,4345224,92303664253⟩,
    ⟨585,338,565,5,4815288,11832001746⟩]) (by decide +kernel)

theorem edge_15_13 : Contact.GridCertificate 132078 15 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1967,768,1685,17,2402808,536788735767⟩,
    ⟨2006,774,1733,17,2583604,583835039036⟩,
    ⟨1960,751,1694,16,2707209,532356288703⟩,
    ⟨2000,800,1751,17,2826872,637319285679⟩,
    ⟨1946,765,1705,16,2939132,560289498270⟩,
    ⟨1907,777,1686,16,3047312,561472436459⟩,
    ⟨1797,735,1597,15,3161881,452172368300⟩,
    ⟨1807,750,1614,15,3285891,482813044146⟩,
    ⟨1956,804,1754,16,3413268,661790467946⟩,
    ⟨1888,818,1717,16,3571710,649071721414⟩,
    ⟨1801,781,1647,15,3757034,549614720062⟩,
    ⟨1419,650,1316,12,3989937,241526563744⟩,
    ⟨1099,517,1026,9,4303797,93983216696⟩,
    ⟨730,382,696,6,4792160,23488081704⟩,
    ⟨896,440,822,6,4993632,47950089028⟩]) (by decide +kernel)

theorem edge_16_13 : Contact.GridCertificate 132078 16 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1826,730,1578,16,2496093,423301634212⟩,
    ⟨1987,783,1726,17,2653981,590637157280⟩,
    ⟨1784,710,1555,15,2776076,396160978821⟩,
    ⟨1842,718,1606,15,2867577,438421388054⟩,
    ⟨1564,629,1375,13,2954146,244316767246⟩,
    ⟨1923,777,1698,16,3045554,571478911828⟩,
    ⟨1778,738,1582,15,3145296,445220075198⟩,
    ⟨1816,747,1618,15,3246382,482049652244⟩,
    ⟨1796,750,1613,15,3362757,482026501293⟩,
    ⟨1679,718,1517,14,3496082,391282850083⟩,
    ⟨1770,783,1616,15,3650029,526946516475⟩,
    ⟨1602,691,1463,13,3836178,342551893096⟩,
    ⟨1205,556,1118,10,4085383,128182209205⟩,
    ⟨979,477,918,8,4422528,64069795977⟩,
    ⟨612,336,587,5,4972396,12908331900⟩,
    ⟨1034,437,964,7,5171976,64724039370⟩]) (by decide +kernel)

theorem edge_17_13 : Contact.GridCertificate 132078 17 13 (Raw.primary.price 13) :=
  tight_grid_sound (xs:=[
    ⟨1823,735,1586,16,2568856,434133112468⟩,
    ⟨1669,654,1449,14,2689907,291726087904⟩,
    ⟨1914,755,1670,16,2806384,519086426308⟩,
    ⟨1926,768,1686,16,2889712,549123820388⟩,
    ⟨1904,769,1679,16,2984577,544780700292⟩,
    ⟨1812,735,1601,15,3070937,455087557678⟩,
    ⟨1781,738,1586,15,3158914,448040880396⟩,
    ⟨1809,748,1614,15,3254927,480364350999⟩,
    ⟨1831,746,1639,15,3352775,496367644669⟩,
    ⟨1662,716,1503,14,3462707,380283383683⟩,
    ⟨1571,667,1425,13,3585105,299141604769⟩,
    ⟨1687,730,1542,14,3749052,421011041598⟩,
    ⟨1547,699,1431,13,3954231,331622669228⟩,
    ⟨1320,627,1233,11,4224909,199178425768⟩,
    ⟨958,483,911,8,4617653,64423204717⟩,
    ⟨617,355,598,5,5314458,15151938905⟩,
    ⟨1309,805,1361,12,5350320,401149369264⟩]) (by decide +kernel)

theorem edge_18_13 : Contact.GridCertificate 132078 18 13 31486000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1618,656,1408,14,2627640,273232883776⟩,
    ⟨1917,754,1669,16,2770600,517043248493⟩,
    ⟨1542,619,1350,13,2802009,226431235964⟩,
    ⟨1968,764,1717,16,2877600,568755090861⟩,
    ⟨1727,672,1511,14,2920880,340747408450⟩,
    ⟨1578,629,1387,13,2953416,249659642078⟩,
    ⟨1842,728,1619,15,3001928,459338071064⟩,
    ⟨1688,689,1492,14,3057983,346532595406⟩,
    ⟨1886,786,1679,16,3125574,568222999706⟩,
    ⟨1756,743,1570,15,3163653,442658366345⟩,
    ⟨1966,795,1748,16,3244469,642032846828⟩,
    ⟨1544,657,1386,13,3294645,271113699934⟩,
    ⟨1741,708,1554,14,3349005,404215463718⟩,
    ⟨1696,716,1527,14,3451219,395623392478⟩,
    ⟨1778,768,1617,15,3567912,508055213026⟩,
    ⟨1657,737,1517,14,3705767,411983212733⟩,
    ⟨1587,695,1456,13,3886336,342435291896⟩,
    ⟨1336,609,1240,11,4120645,190516146447⟩,
    ⟨1570,748,1478,13,4428455,412142822611⟩,
    ⟨618,330,591,5,4919473,12664801142⟩,
    ⟨812,388,780,6,5528664,32326045007⟩]) (by decide +kernel)

theorem edge_19_13 : Contact.GridCertificate 132078 19 13 34748000000000000 :=
  tight_grid_sound (xs:=[
    ⟨2075,844,1820,18,2755928,760625009329⟩,
    ⟨2001,803,1758,17,2861790,648364401889⟩,
    ⟨1906,770,1678,16,2948769,545408561778⟩,
    ⟨1928,772,1700,16,3004667,566133896891⟩,
    ⟨2056,830,1818,17,3084665,750827013833⟩,
    ⟨1923,783,1709,16,3152237,589415273738⟩,
    ⟨1934,789,1723,16,3214385,610457354969⟩,
    ⟨2018,850,1810,17,3297617,777758245323⟩,
    ⟨2075,850,1860,17,3378736,832203771202⟩,
    ⟨1901,817,1720,16,3473354,650637314985⟩,
    ⟨1804,779,1637,15,3580544,538909493013⟩,
    ⟨1939,828,1767,16,3702545,714277118859⟩,
    ⟨1614,690,1474,13,3848751,348040888178⟩,
    ⟨1932,867,1790,16,4053814,808501471263⟩,
    ⟨983,463,919,8,4329657,60485112563⟩,
    ⟨1116,540,1058,9,4730224,110926951730⟩,
    ⟨515,297,497,4,5466942,7398468887⟩,
    ⟨413,237,407,3,5707008,3242277258⟩]) (by decide +kernel)

theorem edge_20_13 : Contact.GridCertificate 132078 20 13 39403000000000000 :=
  tight_grid_sound (xs:=[
    ⟨2216,899,1952,19,2875795,1000249470002⟩,
    ⟨2175,860,1914,18,2980203,893218450187⟩,
    ⟨2067,828,1823,17,3043960,752483103668⟩,
    ⟨2051,832,1817,17,3103870,753343475551⟩,
    ⟨2000,834,1784,17,3136691,723129333382⟩,
    ⟨1946,787,1729,16,3171464,612754120292⟩,
    ⟨2208,931,1981,19,3199453,1109463437521⟩,
    ⟨1933,798,1726,16,3261381,626820486649⟩,
    ⟨1822,749,1631,15,3320280,494339967932⟩,
    ⟨1949,810,1749,16,3391012,666980761568⟩,
    ⟨1694,717,1528,14,3466939,397397052121⟩,
    ⟨2149,914,1953,18,3574939,1056835405305⟩,
    ⟨2073,877,1887,17,3699703,917203872768⟩,
    ⟨2054,900,1886,17,3854720,964404490870⟩,
    ⟨1939,868,1795,16,4048269,816136117205⟩,
    ⟨1421,686,1337,12,4297672,280196943815⟩,
    ⟨992,487,938,8,4669276,70585702800⟩,
    ⟨630,352,608,5,5311283,15554575926⟩,
    ⟨1092,602,1066,8,5885352,151736071159⟩]) (by decide +kernel)

theorem edge_5_14 : Contact.GridCertificate 132078 5 14 (Raw.primary.price 14) :=
  grid_sound (xs:=[
    ⟨769,270,616,6,1394095,9343633360⟩,
    ⟨891,327,730,7,1850583,19246546729⟩,
    ⟨1109,385,914,8,2132522,43530943131⟩,
    ⟨932,346,783,7,2403992,25325466900⟩,
    ⟨805,312,683,6,2614442,15599201538⟩,
    ⟨1032,411,891,8,2862726,46092387673⟩,
    ⟨1058,416,921,8,3081577,51188469959⟩,
    ⟨941,379,825,7,3289650,34201897118⟩,
    ⟨848,343,741,6,3388536,22899587433⟩]) (by decide +kernel)

theorem edge_6_14 : Contact.GridCertificate 132078 6 14 (Raw.primary.price 14) :=
  grid_sound (xs:=[
    ⟨1073,397,876,9,1575423,40375319634⟩,
    ⟨1066,378,874,8,1975450,37721715354⟩,
    ⟨793,297,662,6,2258696,13182953269⟩,
    ⟨834,306,699,6,2449791,15931551903⟩,
    ⟨988,407,850,8,2658293,40246661224⟩,
    ⟨793,319,681,6,2789784,16146244630⟩,
    ⟨923,368,799,7,2965264,29862902813⟩,
    ⟨1108,421,960,8,3117641,58034547147⟩,
    ⟨877,379,778,7,3253240,29539758012⟩,
    ⟨940,382,831,7,3447099,35351140790⟩,
    ⟨984,417,866,7,3566880,46513293897⟩]) (by decide +kernel)

theorem edge_7_14 : Contact.GridCertificate 132078 7 14 (Raw.primary.price 14) :=
  tight_grid_sound (xs:=[
    ⟨1055,410,868,9,1752299,41666635093⟩,
    ⟨1760,648,1466,14,2138959,310323193151⟩,
    ⟨1625,622,1376,13,2427420,251178425978⟩,
    ⟨1157,452,990,9,2690900,68857049704⟩,
    ⟨1401,556,1216,11,2935112,158177604498⟩,
    ⟨1780,717,1563,14,3167219,438195092878⟩,
    ⟨1603,688,1432,13,3409525,334800271714⟩,
    ⟨1401,595,1261,11,3676384,196947176314⟩,
    ⟨777,328,681,5,3745224,18303757499⟩]) (by decide +kernel)

theorem edge_8_14 : Contact.GridCertificate 132078 8 14 (Raw.primary.price 14) :=
  grid_sound (xs:=[
    ⟨844,320,691,7,1677077,16171710596⟩,
    ⟨908,336,752,7,2089588,21734370514⟩,
    ⟨1061,392,890,8,2382385,42119396464⟩,
    ⟨934,354,793,7,2606723,27258116763⟩,
    ⟨936,363,803,7,2825614,29467029437⟩,
    ⟨1042,422,905,8,3009779,50377882367⟩,
    ⟨899,376,790,7,3161571,30240475701⟩,
    ⟨1015,427,901,8,3321690,50924079242⟩,
    ⟨938,387,832,7,3525007,36365173433⟩,
    ⟨893,398,807,7,3738207,35579072059⟩,
    ⟨814,347,734,6,3923568,22877502768⟩]) (by decide +kernel)

theorem edge_9_14 : Contact.GridCertificate 132078 9 14 (Raw.primary.price 14) :=
  grid_sound (xs:=[
    ⟨839,324,695,7,1803075,16756267536⟩,
    ⟨987,389,822,8,2099706,34095174102⟩,
    ⟨1046,392,880,8,2400239,40955979129⟩,
    ⟨894,360,763,7,2599025,25556798366⟩,
    ⟨942,362,807,7,2809506,29677720359⟩,
    ⟨829,319,713,6,2920625,18091236110⟩,
    ⟨783,322,683,6,3015076,16550877499⟩,
    ⟨926,376,811,7,3199991,32284089188⟩,
    ⟨834,329,729,6,3258722,20276372728⟩,
    ⟨923,388,818,7,3448798,35042632708⟩,
    ⟨898,392,808,7,3647223,34650402325⟩,
    ⟨921,405,833,7,3909368,39865804205⟩,
    ⟨747,369,692,6,4101912,22275078144⟩]) (by decide +kernel)

theorem edge_10_14 : Contact.GridCertificate 132078 10 14 (Raw.primary.price 14) :=
  tight_grid_sound (xs:=[
    ⟨1664,595,1381,13,2076186,234140280386⟩,
    ⟨1613,620,1367,13,2412720,245691717198⟩,
    ⟨1821,688,1554,14,2676524,399864170859⟩,
    ⟨1514,606,1314,12,2908083,218876618067⟩,
    ⟨1172,471,1024,9,3122464,80911008207⟩,
    ⟨1690,684,1492,13,3353594,366909087773⟩,
    ⟨1518,657,1362,12,3593995,279325307859⟩,
    ⟨1142,517,1037,9,3859536,100002013800⟩,
    ⟨899,418,827,7,4186392,41662636138⟩,
    ⟨1433,799,1357,12,4280256,407222487833⟩]) (by decide +kernel)

theorem edge_11_14 : Contact.GridCertificate 132078 11 14 (Raw.primary.price 14) :=
  tight_grid_sound (xs:=[
    ⟨1664,598,1387,13,2144809,238777103165⟩,
    ⟨1813,716,1548,15,2473761,417199834807⟩,
    ⟨1453,545,1241,11,2717794,160309546616⟩,
    ⟨1312,513,1134,10,2941412,118118385353⟩,
    ⟨1420,579,1243,11,3152178,180459035871⟩,
    ⟨1423,589,1259,11,3376871,192507892770⟩,
    ⟨1552,645,1389,12,3611559,282967442891⟩,
    ⟨1276,570,1158,10,3872676,152509039818⟩,
    ⟨1149,533,1058,9,4202318,111677599052⟩,
    ⟨842,378,769,6,4458600,30517599796⟩]) (by decide +kernel)

theorem edge_12_14 : Contact.GridCertificate 132078 12 14 (Raw.primary.price 14) :=
  tight_grid_sound (xs:=[
    ⟨1410,562,1201,12,2259443,152400012041⟩,
    ⟨1758,668,1502,14,2559108,348056882575⟩,
    ⟨1629,599,1390,12,2770148,246198575440⟩,
    ⟨1624,656,1418,13,2979485,298632388842⟩,
    ⟨1578,622,1381,12,3198998,260178704802⟩,
    ⟨1420,584,1260,11,3417072,189706860922⟩,
    ⟨1563,646,1400,12,3648198,289456013094⟩,
    ⟨1275,570,1160,10,3918231,153161705346⟩,
    ⟨1273,581,1176,10,4246428,164522856138⟩,
    ⟨1045,488,978,8,4636944,81205277288⟩]) (by decide +kernel)

theorem edge_13_14 : Contact.GridCertificate 132078 13 14 (Raw.primary.price 14) :=
  tight_grid_sound (xs:=[
    ⟨1516,560,1282,12,2308971,178176239891⟩,
    ⟨1740,681,1493,14,2637693,355241595832⟩,
    ⟨1394,562,1206,11,2856770,158190616503⟩,
    ⟨1641,665,1437,13,3076593,316741853515⟩,
    ⟨1561,636,1374,12,3289979,268168432532⟩,
    ⟨1683,701,1498,13,3506062,388682805980⟩,
    ⟨1296,553,1167,10,3744538,146519096737⟩,
    ⟨1532,691,1399,12,4013166,329851673029⟩,
    ⟨1046,476,966,8,4360866,74941484371⟩,
    ⟨674,324,631,5,4815288,14823010217⟩]) (by decide +kernel)

theorem edge_5_15 : Contact.GridCertificate 132078 5 15 (Raw.primary.price 15) :=
  grid_sound (xs:=[
    ⟨422,159,338,3,1515368,998564983⟩,
    ⟨696,258,570,5,2016039,7744914950⟩,
    ⟨821,315,686,6,2383554,16787581887⟩,
    ⟨720,281,606,5,2684846,10524917969⟩,
    ⟨694,283,596,5,2928200,10227922723⟩,
    ⟨745,289,640,5,3183693,12700839519⟩,
    ⟨837,354,734,6,3452874,24688377458⟩,
    ⟨833,357,742,6,3566880,25766501914⟩]) (by decide +kernel)

theorem edge_6_15 : Contact.GridCertificate 132078 6 15 (Raw.primary.price 15) :=
  grid_sound (xs:=[
    ⟨715,251,579,5,1769610,7678746487⟩,
    ⟨859,310,708,6,2220232,17646809121⟩,
    ⟨748,279,622,5,2538820,11079622741⟩,
    ⟨840,335,715,6,2846321,20834774231⟩,
    ⟨878,337,754,6,3129798,24031258221⟩,
    ⟨687,297,601,5,3246830,11441171675⟩,
    ⟨860,356,753,6,3526291,26602523229⟩,
    ⟨710,304,631,5,3745224,13508989326⟩]) (by decide +kernel)

end Aster71.Biv
end
end UnitGrid00
