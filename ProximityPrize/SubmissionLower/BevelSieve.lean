import ProximityPrize.SubmissionLower.BevelStore
import ProximityPrize.SubmissionLower.Arc025
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree DoubleCut.tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

def topSlope {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree slope F

theorem slope_mul (hf : F≠0) (hg : G≠0) : topSlope (F*G)=topSlope F+topSlope G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topSlope (φ T) = topSlope T := by
    unfold topSlope weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topSlope,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topSlope F≤L₀ := by
  rw [caps,DoubleCut.caps,Clipped.clipped_box,topPair,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem index_caps (H : Form k) :
    Clipped.endWeight H ≤ Raw.index H ∧ topPair H ≤ Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [DoubleCut.tag_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at he
    omega

theorem slope_range (H : Form k) : H.totalDegree ≤ topSlope H ∧
    topSlope H ≤ H.totalDegree+Raw.index H := by
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have he : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hx
    rw [slope_eq] at he
    change x.degree ≤ topSlope H
    omega
  · refine Finset.sup_le fun x hx => ?_
    rw [slope_eq]
    have he : ord x≤Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have ht : x.degree ≤ H.totalDegree := le_totalDegree hx
    rw [ord_eq] at he
    omega

def multipleC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ L₀ t₀ r₀ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ L₀ t₀ r₀ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))



end Aster71.Bevel
end
end
