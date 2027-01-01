import ProximityPrize.SubmissionLower.DoubleRowThree
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure Funded(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateFull(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
end Aster71.Bevel
end
end
