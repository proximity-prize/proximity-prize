import ProximityPrize.SubmissionLower.DegreeEarly
import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16LinearGraph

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
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
  left : Below b u (275+b) (120+u) n
  right : Below c v (275+c) (120+v) p
  supply : ∀ L : ℕ,d*(b+c) ≤ L → L ≤ (b+c+(u+v))*178305 →
    ∀ r,b+c≤r → r≤b+c+(u+v) →
    ∃ a w m e δ,
      ((Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ) ∨
       ∃ y,Bevel.Flat.meter (b+c) (u+v) a w y r m e δ=true ∧
         Bevel.Flat.advantage (b+c) (u+v) a w y r d (limitAt d L m e) L δ) ∧
      Below b u (a+c+b) (w+v+u) n ∧ Below c v (a+b+c) (w+u+v) p

theorem joint_reject (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (hs : JointCertificate d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H
  · exact hs.left.sound.not_ge (tall_cost h src ht hd hf).le
  by_cases hv : (G.totalDegree+Raw.index G)*178305 ≤ altitude d G
  · exact hs.right.sound.not_ge (tall_cost g src hv hd hf).le
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  have he := altitude_mul h0 g0 d
  have hge := altitude_degree d (mul_ne_zero h0 g0)
  rw [hdg] at hge
  have hrange := Bevel.slope_range (H*G)
  rw [hdg,hix] at hrange
  obtain ⟨a,w,m,e,δ,hchoice,hs₁,hs₂⟩ := hs.supply _ hge (by omega)
    _ hrange.1 hrange.2
  rw [←hdg,←hix] at hchoice
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose ν₀ hν using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  have hu (i : I) : μ i+ν₀ i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hν i).divides
    omega
  have hex : ∃ F ∈ physical k a w w d (limitAt d (altitude d (H*G)) m e),
      ¬ H*G ∣ F ∧ congruent (grid ρ) (word ρ fam) (fun i => m-e*(μ i+ν₀ i)) (H*G) F := by
    rcases hchoice with ⟨hm,hg⟩ | ⟨y,hm,hg⟩
    · exact hm.pick_exact (μ:=fun i => μ i+ν₀ i) (fun i => (hμ i).times (hν i)) hu hg
    · exact Bevel.Flat.separate_bounded hu (fun i => (hμ i).times (hν i)) IRSProfile.card_index hm hg
  obtain ⟨F,hF,hn,hr⟩ := hex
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
end Pine71.Contact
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
namespace Pine71.Banner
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
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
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
end Pine71.Banner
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
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
end Pine71.Sprig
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
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
end Pine71.Sprig
end
end PairMotion

section PairStair
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Banner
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
end Pine71.Banner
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
namespace Pine71.Swell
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
    (h₁ : 47234*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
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
      (178305-(131071+D.natDegree))) = m*J.card+D.natDegree*a := by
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

end Pine71.Swell
end
end PairTrace

section PairSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

def admitted (b u : ℕ) := 3≤u ∧ u≤8

instance : Decidable (admitted b u₁) := by unfold admitted;infer_instance

theorem admitted.bounds (hp : admitted b u₁) :
    3≤u₁ ∧ 0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧
      (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁) := by
  unfold admitted at hp
  unfold horizontal vertical
  split <;> omega

def plainPrice (b u a w : ℕ) : ℚ :=
  117790^2 * Census.mixed (horizontal b u) (vertical u) b u a w

theorem Tile.plain_eq (hx : Tile B₁ (horizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ (117790^2) a w = plainPrice b u₁ a w := by
  unfold ticket Pine71.Layers.charge plainPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem ordinary_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : admitted b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117790:ℚ)^2/6^2) (117790/6) := by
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
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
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
  obtain ⟨v,hSet⟩ := has_setting (A₀:=((117790:ℚ)^2)) (l₀:=6) hφ hf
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

end Pine71.Swell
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
namespace Pine71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}

theorem volume_twice (ha : w≤a) (t : ℕ) :
    2 * vol a w t = (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
  rw [←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),
    ←mul_sum,ascending,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]

theorem row_balance (ha : w≤a) (hj : j+1≤w) (ht : t≤j+1) :
    2*vol a w t+(w-(j+1))*(vol (a-1) j t + vol (a-(w-(j+1))) j t) =
    2*vol (a-(w-(j+1))) (j+1) t+
      (w-(j+1))*(vol a (j+1) t+vol (a-(w-(j+1))+1) (j+1) t) := by
  let d := w-(j+1)
  let x := a-d
  let y := x-j
  let z := j+1-t
  have hx : j+1≤x := by unfold x d;omega
  have hw : w=j+1+d := by unfold d;omega
  have ha' : a=x+d := by unfold x d;omega
  change 2*vol a w t+d*(vol (a-1) j t+vol x j t) =
    2*vol x (j+1) t+d*(vol a (j+1) t+vol (x+1) (j+1) t)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [mul_add,←mul_assoc, mul_comm 2 2, mul_assoc,volume_twice ha,
    mul_left_comm 2 d,mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega),
    mul_add 2,volume_twice (by omega),mul_left_comm 2 d,
    mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega)]
  rw [show w+1-t=z+d+1 by unfold z;omega,
    show j+1+1-t=z+1 by unfold z;omega,
    show j+1-t=z by rfl,
    show 2*a+1+t%2+num t-w = x+y+d+t%2+num t by unfold y;omega,
    show 2*(a-1)+1+t%2+num t-j=x+y+2*d-1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-j=x+y+1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-(j+1)=x+y+t%2+num t by unfold y;omega,
    show 2*a+1+t%2+num t-(j+1)=x+y+2*d+t%2+num t by unfold y;omega,
    show 2*(x+1)+1+t%2+num t-(j+1)=x+y+2+t%2+num t by unfold y;omega,
    show x+y+2*d-1=x+(y-1)+2*d by unfold y;omega]
  generalize hy : y-1=i
  have he : y=i+1 := by unfold y at *;omega
  rw [he]
  ring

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

theorem strip_more (ha : w≤a) (hj : w≤j) :
    (∑ t ∈ range (j+1),vol a w t) = massFast a w := by
  rw [←volume_prefix ha,←strip_all ha]
  congr 1
  ext x
  rw [strip_mem,strip_mem,tail_eq,ord_eq]
  omega

def prefixMass (a w j : ℕ) :=
  let d := w-j
  (2*massFast (a-d) j + d*(massFast a j + massFast (a-d+1) j)
    -d*(massFast (a-1) (j-1) + massFast (a-d) (j-1)))/2

theorem prefix_eq (ha : w≤a) (hj : j≤w) (hp : 0<j) :
    (strip a w (j+1)).card=prefixMass a w j := by
  cases j with
  | zero => omega
  | succ j =>
    have h := sum_congr (s₁:=range (j+1+1)) rfl
      (fun t ht => row_balance ha hj (Nat.le_of_lt_succ (mem_range.mp ht)))
    simp only [sum_add_distrib,←mul_sum] at h
    rw [strip_more (by omega : j≤a-1) (by omega),
        strip_more (by omega : j≤a-(w-(j+1))) (by omega),
        strip_more (by omega : j+1≤a-(w-(j+1))) le_rfl,
        strip_more (by omega : j+1≤a) le_rfl,
        strip_more (by omega : j+1≤a-(w-(j+1))+1) le_rfl] at h
    rw [volume_prefix ha,prefixMass, Nat.succ_sub_one, ←h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
end Pine71.Swell
end
end PairPrefix

section PairTiers
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

structure Tiers where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ

def Tiers.cost (h : Tiers) (a w b u i j : ℕ) :=
  (massFast a w - massFast (a-b) (w-u))*h.f8 -
    (partialMass a w b u (i/3)*(h.f1-h.f0) +
      partialMass a w b u (2*i/3)*(h.f2-h.f1) +
      partialMass a w b u i*(h.f3-h.f2) +
      partialMass a w b u (i+i/3)*(h.f4-h.f3) +
      partialMass a w b u (i+2*i/3)*(h.f5-h.f4) +
      partialMass a w b u j*(h.f6-h.f5) +
      partialMass a w b u (j+i/3)*(h.f7-h.f6) +
      partialMass a w b u (j+2*i/3)*(h.f8-h.f7))

def Tiers.rowFee (h : Tiers) (i j t : ℕ) :=
  if t ≤ (i/3) then h.f0 else
  if t ≤ (2*i/3) then h.f1 else
  if t ≤ i then h.f2 else
  if t ≤ (i+i/3) then h.f3 else
  if t ≤ (i+2*i/3) then h.f4 else
  if t ≤ j then h.f5 else
  if t ≤ (j+i/3) then h.f6 else
  if t ≤ (j+2*i/3) then h.f7 else
  h.f8

theorem piece_sum (f : ℕ → ℕ) (hi : i≤w) (c : ℕ) :
    (∑ t ∈ range (w+1),f t*(if t ≤  i then c else 0)) =
      (∑ t ∈ range (i+1),f t)*c := by
  have he : (range (w+1)).filter (fun t => t≤ i)=range (i+1) := by
    ext t; simp only [mem_filter,mem_range];omega
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,he,sum_mul]

set_option maxHeartbeats 9000000 in
theorem Tiers.price {h : Tiers}
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hi : 4≤ i/3) (hj : i+2*i/3≤j) (hw : j+2*i/3+u≤w)
    (hq : 3≤q) (hu : q≤u) (hx : h.f0≤h.f1 ∧ h.f1≤h.f2 ∧ h.f2≤h.f3 ∧ h.f3≤h.f4 ∧ h.f4≤h.f5 ∧ h.f5≤h.f6 ∧ h.f6≤h.f7 ∧ h.f7≤h.f8) :
    (∑ t ∈ range (w+1),increment a w b u q t*h.rowFee i j t) ≤ h.cost a w b u i j := by
  let f := increment a w b u q
  have he (t : ℕ) : h.rowFee i j t + ((if t ≤ (i/3) then (h.f1-h.f0) else 0)+
      (if t ≤ (2*i/3) then (h.f2-h.f1) else 0)+
      (if t ≤ i then (h.f3-h.f2) else 0)+
      (if t ≤ (i+i/3) then (h.f4-h.f3) else 0)+
      (if t ≤ (i+2*i/3) then (h.f5-h.f4) else 0)+
      (if t ≤ j then (h.f6-h.f5) else 0)+
      (if t ≤ (j+i/3) then (h.f7-h.f6) else 0)+
      (if t ≤ (j+2*i/3) then (h.f8-h.f7) else 0)) = h.f8 := by
    unfold rowFee
    by_cases edge0 : t ≤ (i/3)
    · simp only [if_pos (show t ≤ (i/3) by omega), if_pos (show t ≤ (2*i/3) by omega), if_pos (show t ≤ i by omega), if_pos (show t ≤ (i+i/3) by omega), if_pos (show t ≤ (i+2*i/3) by omega), if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge1 : t ≤ (2*i/3)
    · simp only [if_neg edge0, if_pos (show t ≤ (2*i/3) by omega), if_pos (show t ≤ i by omega), if_pos (show t ≤ (i+i/3) by omega), if_pos (show t ≤ (i+2*i/3) by omega), if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge2 : t ≤ i
    · simp only [if_neg edge0, if_neg edge1, if_pos (show t ≤ i by omega), if_pos (show t ≤ (i+i/3) by omega), if_pos (show t ≤ (i+2*i/3) by omega), if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge3 : t ≤ (i+i/3)
    · simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_pos (show t ≤ (i+i/3) by omega), if_pos (show t ≤ (i+2*i/3) by omega), if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge4 : t ≤ (i+2*i/3)
    · simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_neg edge3, if_pos (show t ≤ (i+2*i/3) by omega), if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge5 : t ≤ j
    · simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_neg edge3, if_neg edge4, if_pos (show t ≤ j by omega), if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge6 : t ≤ (j+i/3)
    · simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_neg edge3, if_neg edge4, if_neg edge5, if_pos (show t ≤ (j+i/3) by omega), if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    by_cases edge7 : t ≤ (j+2*i/3)
    · simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_neg edge3, if_neg edge4, if_neg edge5, if_neg edge6, if_pos (show t ≤ (j+2*i/3) by omega)] <;> omega
    simp only [if_neg edge0, if_neg edge1, if_neg edge2, if_neg edge3, if_neg edge4, if_neg edge5, if_neg edge6, if_neg edge7] <;> omega
  have ht := sum_congr (s₁:=range (w+1)) rfl (fun t _ => congrArg (f t * ·) (he t))
  simp only [mul_add,sum_add_distrib] at ht
  rw [piece_sum f (by omega : (i/3)≤w),
      piece_sum f (by omega : (2*i/3)≤w),
      piece_sum f (by omega : i≤w),
      piece_sum f (by omega : (i+i/3)≤w),
      piece_sum f (by omega : (i+2*i/3)≤w),
      piece_sum f (by omega : j≤w),
      piece_sum f (by omega : (j+i/3)≤w),
      piece_sum f (by omega : (j+2*i/3)≤w),←sum_mul] at ht
  have hfull := Nat.mul_le_mul_right h.f8 (inc_full hf ha hr hu (by omega))
  have h0 := Nat.mul_le_mul_right (h.f1-h.f0) (inc_part hf ha hr (by omega : 4 ≤ (i/3)) (by omega) hq)
  have h1 := Nat.mul_le_mul_right (h.f2-h.f1) (inc_part hf ha hr (by omega : 4 ≤ (2*i/3)) (by omega) hq)
  have h2 := Nat.mul_le_mul_right (h.f3-h.f2) (inc_part hf ha hr (by omega : 4 ≤ i) (by omega) hq)
  have h3 := Nat.mul_le_mul_right (h.f4-h.f3) (inc_part hf ha hr (by omega : 4 ≤ (i+i/3)) (by omega) hq)
  have h4 := Nat.mul_le_mul_right (h.f5-h.f4) (inc_part hf ha hr (by omega : 4 ≤ (i+2*i/3)) (by omega) hq)
  have h5 := Nat.mul_le_mul_right (h.f6-h.f5) (inc_part hf ha hr (by omega : 4 ≤ j) (by omega) hq)
  have h6 := Nat.mul_le_mul_right (h.f7-h.f6) (inc_part hf ha hr (by omega : 4 ≤ (j+i/3)) (by omega) hq)
  have h7 := Nat.mul_le_mul_right (h.f8-h.f7) (inc_part hf ha hr (by omega : 4 ≤ (j+2*i/3)) (by omega) hq)
  unfold cost
  unfold f at ht
  omega
end Pine71.Swell
end
end PairTiers

section PairBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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
  let s := horizontal b u
  let t := vertical u
  117790 ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def plainBill (b u a w : ℕ) : ℕ := (plainGross b u a w + 35999999)/36000000

def plainBillRate (b u : ℕ) := plainBill b u (b-1) (u-2)

theorem plainGross_identity (ht : vertical u₁≤horizontal b u₁) (a w : ℕ) :
    (plainGross b u₁ a w:ℚ) = 36 * plainPrice b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁ := by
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
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut p (plainBoth b u a w l) (plainDrift b u l)
    (1031*plainBoth b u a w l*47234) (k+1) (y-1031*k) y (y/1031)
  bend : Cut p (plainBoth b u a w l) (plainDrift b u l)
    (1031*plainBoth b u a w l*hazard u) (k+1) (y-1031*k) e (y/1031)
def plainNodeTest (b u a w l e p k y : ℕ) :=
  let m := plainBoth b u a w l
  let n := plainDrift b u l
  decide (1031*k<y ∧ y≤1031*l) &&
    cutTest p m n (1031*m*47234) (k+1) (y-1031*k) y y &&
    cutTest p m n (1031*m*hazard u) (k+1) (y-1031*k) e y

theorem plainNode_sound (he : 0<e) (h : plainNodeTest b u a w l e p k j=true) :
    plainOffer b u a w l e p k j := by
  simp only [plainNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem plainOffer.slope {y : ℚ} (he : 0<e) (h : plainOffer b u a w l e p k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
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
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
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
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(plainBoth b u a w l:ℚ)+1000000*x*(plainDrift b u l:ℚ))/(x*τ) =
      1000000*((plainBoth b u a w l:ℚ)/(x*τ)+(plainDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (plainBoth b u a w l:ℚ)/(x*τ)+(plainDrift b u l:ℚ)/τ+(plainBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]


end Pine71.Swell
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
namespace Pine71.Swell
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
  decide (admitted b u ∧ 0<e ∧ 4≤ i/3 ∧ i+2*i/3≤ j ∧ j+2*i/3+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ h.f0≤h.f1 ∧ h.f1≤h.f2 ∧ h.f2≤h.f3 ∧ h.f3≤h.f4 ∧ h.f4≤h.f5 ∧ h.f5≤h.f6 ∧ h.f6≤h.f7 ∧ h.f7≤h.f8) &&
  plainNodeTest b u a w l e p (u*(i/3)/6) h.f0 &&
  plainNodeTest b u a w l e p (u*(2*i/3)/6) h.f1 &&
  plainNodeTest b u a w l e p (u*i/6) h.f2 &&
  plainNodeTest b u a w l e p (u*(i+i/3)/6) h.f3 &&
  plainNodeTest b u a w l e p (u*(i+2*i/3)/6) h.f4 &&
  plainNodeTest b u a w l e p (u*j/6) h.f5 &&
  plainNodeTest b u a w l e p (u*(j+i/3)/6) h.f6 &&
  plainNodeTest b u a w l e p (u*(j+2*i/3)/6) h.f7 &&
  plainNodeTest b u a w l e p (u*w/6) h.f8

theorem Tiers.node {o : Tiers} (hp : o.test b u a w l e p i j=true)
    (hq : q≤u) (hn : n≤w) :
    ∃ k : ℕ, q*n<6*1*(k+1) ∧ plainOffer b u a w l e p k (o.rowFee i j n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,he,_,_,_,_,_,_,_,_⟩,hv0⟩,hv1⟩,hv2⟩,hv3⟩,hv4⟩,hv5⟩,hv6⟩,hv7⟩,hv8⟩ := hp
  have step (t : ℕ) (h : n≤t) : q*n<6*1*(u*t/6+1) := by
    have := Nat.mul_le_mul hq h
    omega
  unfold rowFee
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv0⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv1⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv2⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv3⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv4⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv5⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv6⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv7⟩
  exact ⟨_,step _ hn,plainNode_sound he hv8⟩

theorem Tiers.reject {o : Tiers} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1031) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47234*j'+d*i'≤o.rowFee i j n → hazard u*j'≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨k,hu,ho⟩ := node hp ((Banner.width_bound H).trans hh.index.le) hn'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨had,hpos,_,_,_,_,_,hsmall,hbound,_⟩ := hp.1.1.1.1.1.1.1.1.1
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hpos
  refine (hcost.plainToll had hbound hμ hk).not_gt
    (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk hτ hu ?_)
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<o.rowFee i j n+1 := hb.trans_lt (by linarith)
  have h₄ : hazard u*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr hm)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Pine71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht'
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
  have h₅ := Tiers.price h₄ hA hR hi hj hu (Plane.partial_width h.full.derivative)
    ((width_bound _).trans h.full.index.le) hx
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Tiers.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.short le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Pine71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

end Pine71.Swell
end
end PairJoint

section PairPlan
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


open Tests
variable {h L δ : ℕ}

theorem coupon {z : Block} (ht : a≤l) (hx : z.passes b u a w l 0 c i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤z.top)
    (hd : (131071+h)*b≤L) :
    allowed (131071+h) L z.depth z.scale ∧
    Funding b u L h l a w z.depth z.scale z.charge c := by
  rcases z with ⟨m,e,j,δ⟩
  simp only [Block.passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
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
  | i,[] => decide ((b+u)*178305 ≤ i)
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
    (hh : h≤1031) (hl : i≤L) (ht : L<(b+c+(u+v))*178305) (hd : (131071+h)*(b+c)≤L) :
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
  Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p ∧
    ∀ L h : ℕ,h≤1031 → (131071+h)*(b+c)≤L → L<(b+c+(u+v))*178305 →
      Twins b u n c v p L h

theorem planned {zs : List Coupon} (hr : ready (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p) :
    JointPlan b u n c v p := by
  refine ⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht => available hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd

end Pine71.Swell
end
end PairPlan
end UnitHingeEdges

section UnitFineEdges
-- FineRules

set_option autoImplicit false

section FineRules
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}

structure Fine where
  cap : ℕ
  z : ℕ
  levels : List (ℕ × ℕ)

namespace Fine
def cost (h : Fine) (_a _w _b _u _i _j : ℕ) := h.cap
def stop (w u q k : ℕ) := min (w-u) ((6*k+5)/q)
def first (z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::_ => p.2
def feeAt (w u z q t : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::ps => if t ≤ stop w u q p.1 then p.2 else feeAt w u z q t ps
def rowFee (h : Fine) (w u q t : ℕ) := feeAt w u h.z q t h.levels
def rebate (a w b u z q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let s := stop w u q p.1
    (if q<s then (prefixMass a w s - prefixMass (a-b) (w-u) (s-q))*(first z ps-p.2)
      else 0) + rebate a w b u z q ps

def valid (z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p::ps => decide (p.2 ≤ first z ps) && valid z ps
variable {z : ℕ}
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
end Fine
end Pine71.Swell
end
end FineRules
section PairReject
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

def Fine.test (h : Fine) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i ∧ i≤ j ∧ j+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ Fine.valid h.z h.levels=true ∧
    Tests.check (fun q => decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*h.z ≤
      h.cap+Fine.rebate a w b u h.z (q+3) h.levels)) (u-2)=true) &&
  plainNodeTest b u a w l e p (u*w/6) h.z &&
  h.levels.all (fun t => plainNodeTest b u a w l e p t.1 t.2)

theorem Fine.node {o : Fine} (hp : o.test b u a w l e p i j=true)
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

theorem Fine.reject {o : Fine} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1031) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47234*j'+d*i'≤o.rowFee w u (Banner.width H) n → hazard u*j'≤m →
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
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Pine71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

variable {o : Fine}

theorem Trace.fineStep [Module.Finite k V] (τ : Trace ρ fam D S)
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
  simp only [Fine.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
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
    have hr := Fine.savings h₄ hA hR hq hQ hw hx
    have hy' := of_decide_eq_true (Tests.checked hy
      (show width (toE H)-3 < Raw.index H-2 by omega))
    rw [Nat.sub_add_cancel hq] at hy'
    exact Nat.le_of_add_le_add_right (hr.trans hy')
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Fine.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.short le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Pine71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

variable {o o' : Fine}

structure Duet (b u n c v p L h : ℕ) : Prop where
  exists_data : ∃ (a w l m e δ i j x y : ℕ) (o o' : Fine),
    Allows b u c v n x ∧ Allows c v b u p y ∧
    o.test b u a w l e x i j=true ∧ o'.test c v a w l e y i j=true ∧
    Biv.allowed (131071+h) L m e ∧ Funding (b+c) (u+v) L h l a w m e δ
      (o.cost a w b u i j+o'.cost a w c v i j)

theorem Trace.duet (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (q : Concrete k fam jets)
    (hs : Duet H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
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
  obtain ⟨U,hU,hx'⟩ := τ.fineStep h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w) hx ht hμ hη ha rfl hH
  let _ : Module.Finite k U := Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
  obtain ⟨W,hW,hy'⟩ := τ.fineStep g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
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

end Pine71.Swell
end
end PairJoint

section PairPlan
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


open Tests
variable {h L δ : ℕ}

def DuetPlan (b u n c v p : ℕ) :=
  Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p ∧
    ∀ L h : ℕ,h≤1031 → (131071+h)*(b+c)≤L → L<(b+c+(u+v))*178305 →
      Duet b u n c v p L h

end Pine71.Swell
end
end PairPlan
end UnitFineEdges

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
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
    < p*columns a w w d n + q*columns A U U d (M*178305-r*L)

theorem TwinMeter.cover {μ : ι → ℕ}
    (h : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178305-r*altitude d H),F ≠ 0 ∧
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
  by_cases he : (∑ i,rightCost i) < columns A U U d (M*178305-r*altitude d H)
  · exact Or.inr (split_right (r₀:=fun i => M-r*μ i) he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ht := Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
  rw [mul_add,add_right_comm] at ht
  exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))


open Pine71.Bevel Pine71.Bevel.Flat
variable {Y₀ : ℕ}

/-- A restriction on the top slope of the second form reduces both its dimension
and its local cost. The restricted form still lies in the original box. -/
theorem split_clipped
    (hb : ∃ t,M ≤ t ∧ DoubleCut.BalancedC A U U U t)
    (hs : (∑ i,Bevel.bill A U U U (A+U-Y₀) (M-r*r₀ i)) <
      Bevel.volume A U U U (A+U-Y₀) d n) :
    ∃ F ∈ physical k A U U d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(M-r*r₀ i) ∣ tube (pin i) (msg i) F := by
  by_contra! hx
  have ht := simultaneous (P:=fun i => Image (pin i) (M-r*r₀ i))
    (V:=stock k A U U U (A+U-Y₀) d n)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (M-r*r₀ i))
    (by
      intro F hF he
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := hx F (stock_full hF) hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
  rw [stock_dim,finrank_bot,add_zero] at ht
  apply hs.not_ge
  refine ht.trans (sum_le_sum fun i _ => ?_)
  obtain ⟨t,ht,hb⟩ := hb
  exact (Submodule.finrank_mono (show _ ≤ area (pin i) (msg i) A U U U (A+U-Y₀) (M-r*r₀ i)
    from Submodule.map_mono stock_le)).trans (Bevel.rank hb ((Nat.sub_le _ _).trans ht) _ _ _).le

structure ClipMeter (b u a w m e A U Y₀ M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  balance : ∃ t,M≤t ∧ DoubleCut.BalancedC A U U U t
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*Bevel.bill A U U U (A+U-Y₀) (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def ClipGain (d L b u a w m e A U Y₀ M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L)
    < p*columns a w w d n + q*Bevel.volume A U U U (A+U-Y₀) d (M*178305-r*L)

theorem ClipMeter.cover {μ : ι → ℕ}
    (h : ClipMeter H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : ClipGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178305-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := Bevel.bill A U U U (A+U-Y₀) (M-r*μ i)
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
  by_cases he : (∑ i,rightCost i) < Bevel.volume A U U U (A+U-Y₀) d (M*178305-r*altitude d H)
  · exact Or.inr (split_clipped (r₀:=μ) h.balance he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ht := Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
  rw [mul_add,add_right_comm] at ht
  exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))

end Pine71.Contact
end
end TwinMeter

section TwinSeed
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
    ((TwinMeter b u a w m e A U M r p q δ ∧
      TwinGain 132102 L b u a w m e A U M r p q δ) ∨
     ∃ Y₀, ClipMeter b u a w m e A U Y₀ M r p q δ ∧
       ClipGain 132102 L b u a w m e A U Y₀ M r p q δ) ∧
    Below b u (a+b) (w+u) n ∧ M≤204

structure TwinPlan (b u n A U : ℕ) : Prop where
  reduced : A+b≤275 ∧ U+u≤120
  tall : Below b u (275+b) (120+u) n
  care : ∀ L,132102*b≤L → L≤(b+u)*178305 → TwinUsable L b u n A U

theorem TwinPlan.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132102) (s : TwinPlan H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132102 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  obtain ⟨a,w,m,e,M,r,p,q,δ,hr,hpair,hb,hM⟩ :=
    s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have hchoice :
      (∃ F ∈ physical k a w w 132102 (limitAt 132102 (altitude 132102 H) m e),
        ¬ H ∣ F ∧ congruent (grid ρ) (word ρ fam) (fun i => m-e*μ i) H F) ∨
      (∃ F ∈ physical k A U U 132102 (M*178305-r*altitude 132102 H),F ≠ 0 ∧
        ∀ i,lineX (grid ρ i)^(M-r*μ i) ∣ tube (grid ρ i) (word ρ fam i) F) := by
    rcases hpair with ⟨hm,hg⟩|⟨Y₀,hm,hg⟩
    · exact hm.cover h.toAtom hμ IRSProfile.card_index hg
    · exact hm.cover h.toAtom hμ IRSProfile.card_index hg
  rcases hchoice with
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
  have hx (j : ℕ) : altitude 132102 (H^j*F) = j*altitude 132102 H + altitude 132102 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132102 (H^r*F) < M*178305 := by
    rw [hx]
    omega
  have hk : altitude 132102 (H*F) < M*178305 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132102 H) (show 1≤r from hr)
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
    exact sample_order (j:=0) (g:=46203) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

theorem return_factor {S : Form k} (hr : Seed fam jets R) (g : Setup fam jets)
    (h : Rich fam jets S H n) (hb : Below H.totalDegree (Raw.index H)
      (275+H.totalDegree) (120+Raw.index H) n) : H ∣ R := by
  by_contra hn
  refine hb.sound.not_ge (regular_section h g (full_box.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
  intro z hz _ _
  exact read_zero.mp (hr.vanishes z hz)

end Pine71.Contact
end
end TwinSeed
end UnitSlateord9_4

section UnitSlateord9_14
-- TrimFocus
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Raw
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
    (hl : 275 + W.price U < (rest f y D).card) :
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
    (hl : (hits f y D).card + 275 + W.price U < target) :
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
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤275;omega) (by change index H+W.t≤120;omega)
    (h.toAtom.box hr) (by decide) h.large.le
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
    (hb : Below H.totalDegree (index H) (275+H.totalDegree) (120+index H) n)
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

end Pine71.Raw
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
namespace Pine71.Tests
open Layers Raw Census Finset
def goodLast (V : Trial) := V.Checked ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
structure Voucher (b u floor : ℕ) where
  degree : ℕ
  weight : ℕ
  amount : ℕ
  proof : Swell.JointPlan b u floor degree weight amount ∨
    Contact.JointCertificate 132102 b u floor degree weight amount ∨
    Swell.DuetPlan b u floor degree weight amount

def listed {b u floor : ℕ} (xs : List (Voucher b u floor)) (e v p : ℕ) :=
  xs.any fun x => decide (x.degree=e ∧ x.weight=v ∧ x.amount≤p)

def secondI (W V : Trial) (b u n floor e v : ℕ) :=
  let burden := n+275+V.price (120-u-v)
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
      n+275+W.price (if U=0 then 120-u else U) < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (A=0 ∨ Below e v (275+e) (120+v) (W.price v))) &&
        (listed xs e v (W.price v) || secondI W (next e v) b u n floor e v))

def Support (b u floor A U : ℕ) :=
  (A=0 ∧ U=0) ∨ (0<A ∧ 0<U ∧ ∃ s, s≤floor ∧ Contact.TwinPlan b u s A U)

structure Bill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Trial),
    Support b u floor A U ∧ Trimmed W A U ∧ (∀ e v, goodLast (next e v)) ∧
      passesI W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Swell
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
  rcases hp with hp|hp|hp
  · let d := 131071+D.natDegree
    have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
    by_cases ht : (H.totalDegree+Raw.index H)*178305≤altitude d H
    · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
    by_cases ht' : (G.totalDegree+Raw.index G)*178305≤altitude d G
    · exact hp.2.1.sound.not_ge (tall_cost hg src ht' hd τ.fits).le
    obtain ⟨q⟩ := src.table
    apply τ.joint h hg hc q
    apply hp.2.2 _ _ τ.short
    · rw [mul_add]
      exact Nat.add_le_add (altitude_degree _ h.prime.ne_zero)
        (altitude_degree _ g.prime.ne_zero)
    · have hlt := Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
      rw [←Nat.add_mul] at hlt
      rw [show H.totalDegree + G.totalDegree + (Raw.index H + Raw.index G) =
          H.totalDegree + Raw.index H + (G.totalDegree + Raw.index G) by omega]
      exact hlt
  · have hf : Contact.Fits fam 132102 :=
      fun z hz => (τ.fits z hz).trans ((Nat.add_le_add_left τ.short 131071).trans (by decide))
    exact joint_reject src h hg hc hp le_rfl hf
  · let d := 131071+D.natDegree
    have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
    by_cases ht : (H.totalDegree+Raw.index H)*178305≤altitude d H
    · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
    by_cases ht' : (G.totalDegree+Raw.index G)*178305≤altitude d G
    · exact hp.2.1.sound.not_ge (tall_cost hg src ht' hd τ.fits).le
    obtain ⟨q⟩ := src.table
    apply τ.duet h hg hc q
    apply hp.2.2 _ _ τ.short
    · rw [mul_add]
      exact Nat.add_le_add (altitude_degree _ h.prime.ne_zero)
        (altitude_degree _ g.prime.ne_zero)
    · have hlt := Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
      rw [←Nat.add_mul] at hlt
      rw [show H.totalDegree + G.totalDegree + (Raw.index H + Raw.index G) =
          H.totalDegree + Raw.index H + (G.totalDegree + Raw.index G) by omega]
      exact hlt


end Pine71.Swell
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem getSecond (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Support H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+275+W.price (if U=0 then 120-Raw.index H else U)<target)
    (hb : ∀ e v, possible W e v → A=0 ∨ Below e v (275+e) (120+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) := by
  obtain ⟨q⟩ := src.table
  rcases hs with ⟨rfl,rfl⟩|⟨hA,hU,s,hs,plan⟩
  · rw [ite_eq_left rfl] at h₄
    obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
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
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk)).resolve_left (Nat.ne_of_gt hA)
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk⟩

end Pine71.Contact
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
namespace Pine71.Raw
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
    split <;> omega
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
end Pine71.Raw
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
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem advance {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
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
  have hm : (hits fam jets G).card ≤ target-(n+275+V.price (120-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hu' hl hh).trans hc
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+275+V.price (120-Raw.index H-Raw.index G))-1)+275+
        V.price (120-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed
    (graph_sound (of_decide_eq_true (limits_sound (hv _ _).2 (hq.possible src.seed hq'))))

end Pine71.Contact
end
end BillAdvance
end UnitArc181

section UnitTaxBoard
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def shadowTrial (W : Trial) (a v : ℕ) : Trial := ⟨W.c,275-a,120-v,W.z,[]⟩

/-- Each vertical bound can be rounded up independently when the better
plane estimate compensates for the extra degree. -/
def checkShade (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide ((v < s ∧ projectedI W.width u s v (W.price u)) ∨
      (v ≤ 96 ∧ 96 < s ∧ projectedI W.width u s 96 (W.price u)))) (120-W.t)

theorem shade_sound (h : checkShade W = true) (hu : 0 < u) (hv : u+W.t ≤ 120) :
    ∃ j : ℕ, 2*u-1 ≤ j ∧ j < 2*(W.width-1) ∧
    projectedCost W.width u (2*(W.width-1)) j < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 120-W.t by omega)
  dsimp only at hh
  rcases of_decide_eq_true hh with hl|hr
  · exact ⟨_,le_rfl,hl.1,projected_sound hl.2⟩
  exact ⟨_,hr.1,hr.2.1,projected_sound hr.2.2⟩

structure Taxed (W : Trial) (a v : ℕ) : Prop where
  rate : 0 < W.c
  project : checkShade (shadowTrial W a v) = true
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 275 → 2*u+W.t ≤ 120 → 2*b ≤ a → 2*u ≤ v →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

def taxTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && scanHere W a v 3 M && scanI W true 3 N

theorem taxTest.sound {M N : List (List Window)} (h : taxTest W a v M N = true) :
    Taxed W a v := by
  simp only [taxTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht _ _
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

theorem Taxed.positive (h : Taxed W a v) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold Trial.price
  positivity

end Pine71.Tests
end

section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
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
    (hb : b+W.r ≤ 275) (hw : u+W.t ≤ 120) (ha : b ≤ a₁) (hv : u ≤ v₁) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) (by omega) (by omega) with he|he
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
    (hu : 0 < u) (hb : b+W.r ≤ 275) (hw : u+W.t ≤ 120)
    (ha : b ≤ a₁) (hv : u ≤ v₁)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) := by
  have hf : Full f y H b u T := by
    refine ⟨hh,?_,by omega⟩
    by_contra hn
    obtain ⟨j,hj,h₁,h₂⟩ := shade_sound h.project hu
      (show u+(shadowTrial W a₁ v₁).t ≤ 120 by unfold shadowTrial; dsimp; omega)
    have hb' : b ≤ (shadowTrial W a₁ v₁).width := by unfold Trial.width shadowTrial; dsimp;omega
    have hm' : (shadowTrial W a₁ v₁).width ≤ 275 := Nat.sub_le ..
    exact h₂.not_ge ((Nat.cast_le.mpr hx).trans
      (hh.toTypeCap.lower_count (g.jets_at hh.inside) g.rates g.properties
        (hF.short hm (hh.degree.le.trans (hb'.trans hm')))
        hh.nonempty hh.vanishes hu hn hb' hm' le_rfl hj h₁))
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw ha hv hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  exact ⟨hf,ha⟩

end Taxed
end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Raw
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
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤275;omega) (by change index H+W.t≤120;omega)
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

end Pine71.Raw
end
end UnitTaxBoard

section UnitMapleInlet
-- EarlyRoute
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


structure Inlet (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  small : Fits fam 132102
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem tall_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H)
    (hd : d ≤ 132102) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (275+H.totalDegree) (120+Raw.index H) := by
  obtain ⟨P₀,hs,h₀⟩ := new_seed (E:=E) ρ fam (fun {_} hz => g.small _ hz) g.seed.count
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh hs.ne
    ((altitude_mono hd P₀).trans_lt hs.height) h₀
    (full_box.mpr ⟨hs.degree,hs.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

end Inlet

def edgePeak (b u : ℕ) := (u=12 ∧ 28≤b ∧ b≤30) ∨ (u=13 ∧ 14≤b ∧ b≤28)
end Pine71.Contact
end
end
end UnitMapleInlet

section UnitBevelHalt
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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

theorem cap₆ (hu : Raw.index H = 6) : endWeight H ≤ 2 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [tag_eq]
  rw [ord_eq] at hh
  omega
theorem topPair_cases (hu : Raw.index H = 6) (htop : endWeight H = 2) :
    DoubleCut.topPair H = 2 ∨ DoubleCut.topPair H = 3 := by
  have hlo : 2 ≤ DoubleCut.topPair H := by
    rw [←htop]
    refine Finset.sup_le fun x hx => ?_
    have hj : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [Clipped.tag_eq]
    rw [DoubleCut.tag_eq] at hj
    omega
  have hhi : DoubleCut.topPair H ≤ 3 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  omega


def Options (b u : ℕ) : Prop :=
  PlanB b u ∨ u=6 ∧ 2≤b ∧ b≤16 ∧ (Bevel.PlanC b u ∨ PlanD b u 2 ∧ PlanD b u 3) ∧ PlanM b u

theorem Trace.haltB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : PlanB H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
  obtain ⟨table⟩ := g.table
  exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
    (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltC (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hp : Bevel.PlanC H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  obtain ⟨r,hr,hs⟩ := p.supply
  have hq : Banner.width (toE H)=Raw.index H := (top_width htop hu₆).trans hu₆.symm
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨r,hr',hs⟩ := Pine71.Swell.oneBand
    (g:=Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)))
    (good:=fun t j u => Mixed H.totalDegree (Raw.index H) a w j d₀ (Raw.index H) t u)
    r hr' hs
  obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateCropBands hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr' hs
  obtain ⟨table⟩ := g.table
  exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics (by rw [hq]; exact hmixB) τ.short he
    (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂) (hp : PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateDouble hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectD hh.full table hh.large hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltM (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0) (hp : PlanM H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 (.inr le_rfl) (Bevel.index_caps H).2 (.inr le_rfl) hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by rw [hw];exact hr)
  obtain ⟨table⟩ := g.table
  exact rejectM hh.full table hh.large hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)



theorem Trace.options (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : Options H.totalDegree (Raw.index H)) : False := by
  rcases hp with h|⟨hi,hl,hr,hc,hm⟩
  · exact τ.haltB g hh hu h
  by_cases htop : endWeight H = 2
  · rcases hc with hc|⟨h₂,h₃⟩
    · exact τ.haltC g hh hu hi htop hc
    rcases topPair_cases hi htop with hh'|hh'
    · exact τ.haltD g hh hu hi htop hh' h₂
    · exact τ.haltD g hh hu hi htop hh' h₃
  have ht : endWeight (toE H) ≤ 1 := by
    rw [base_top];have := cap₆ hi;omega
  by_cases hd : pderiv 2 (pderiv 3 (toE H))=0
  · obtain ⟨table⟩ := g.table
    exact hh.close_sixteen table g.seed hi hl hr ht hd
  exact τ.haltM g hh hu hi ht hd hm

end Pine71.Swell
end
end BevelHaltProof
end UnitBevelHalt

section UnitSlopeRows
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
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
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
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

theorem split_grid {ts : List Step} (tall : Tests.Below b u (275+b) (120+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.SlopeSupply d b u n r j)
    (hi : schedule d b u n (l+1) ts = true) : Contact.GridCertificate d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inr (Or.inl (low r j hr hr' hj h))
  exact Or.inl (schedule_sound hi (by omega) hj')

end Pine71.Biv
end
end
end UnitSlopeRows
