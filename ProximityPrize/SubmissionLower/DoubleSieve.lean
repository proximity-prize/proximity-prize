import ProximityPrize.SubmissionLower.CroppedReserve
import ProximityPrize.SubmissionLower.DoubleTangent
import ProximityPrize.SubmissionLower.Arc025
set_option linter.all false
set_option Elab.async false

section AgMerge_DoubleStore
set_option autoImplicit false

section DoubleStore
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ cell k a w z q₀) : LC F ∈ shelf k 0 a w z q₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀) : P*LV ∈ shelf k (l+1) a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ ≤ shelf k (l+1) a w z q₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀) :
    A.swap l P ∈ shelf k l a w z q₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ d n : ℕ) :
    n*count a w z q₀ ≤ Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ : ℕ) :
    n*count a w z q₀ = Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Hinge.inside.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ cell k c u 2 r₀) (hc : c≤a) (hu : u≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-2) (q₀-r₀)) : LC H*P ∈ shelf k l a w z q₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ r₀ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ r₀ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ r₀ d n ≤ Banner.palette l (stock k a w z q₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ r₀ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
      finrank k (poleImg D l a w z q₀ a)+finrank k (store pin msg μ H D π l a w z q₀ r₀ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Aster71.DoubleCut
end
end
end DoubleStore

section DoubleCash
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ r₀ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
    h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)

def debitC (l a w z q₀ r₀ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ =
      Hinge.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-2) (q₀-r₀) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
    (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
    (poles a w z q₀) (poles (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Aster71.DoubleCut
end
end
end DoubleCash
end AgMerge_DoubleStore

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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ cell k a w z q₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ := by
  rw [caps,Clipped.clipped_box,topPair,weightedTotalDegree,Finset.sup_le_iff]
  tauto

def multipleC (H : Form k) (a w z q₀ r₀ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ r₀ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ r₀ d n : ℕ) :
    finrank k (multipleC H a w z q₀ r₀ d n) ≤
      Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = 2) (hp : topPair H = r₀) (hF : F ∈ stock k a w z q₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ r₀ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,ht,pair_mul h₁ h₂,hp] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (hh : ∀ P ∈ layer V H l a w d n r,LC H ∣ P) :
    finrank k (layer V H l a w d n r) ≤ (l+1)*Hinge.space (a-H.totalDegree)
      (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H) := by
  have he : layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ r₀ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ (hf i) (ht i)⟩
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

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H)
      (z-2) (q₀-r₀) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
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
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hv hs)))



end Aster71.DoubleCut
end
end
