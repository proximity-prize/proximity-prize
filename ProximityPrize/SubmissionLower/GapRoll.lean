import ProximityPrize.SubmissionLower.Parity
import ProximityPrize.SubmissionLower.LTieU
import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.Slateord9_16
import ProximityPrize.SubmissionLower.Slateord8_12
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ} {xs : List Node}

def lane (χ : ℕ) : Scheme := ((if χ%2=1 then 31 else 30,0,false),false)
theorem laneStride (χ : ℕ) : stride (lane χ)=1 := by
  unfold stride lane
  split_ifs <;> simp_all

structure CardC (χ b u a w z l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e u t (r t)

theorem cardC (h : pageMix (lane χ) b u a w l e i x xs=true) (hu : 0<u) (hn : u≠5)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC χ b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,?_⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive le_rfl ht hc

def lineChain (χ b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
      lineChain χ b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain χ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer (lane χ) b u a 0 l e s z ∨ OfferF (lane χ) b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def MixedLin (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer (lane χ) b u a w l e k y ∨ OfferF (lane χ) b u a w l e k y)

def linearPage (χ b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel (lane χ) b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic (h : linearPage χ b u a w l e z i x xs=true) :
    Basics (lane χ) b u a w l e ∧ LinearPermit b u a w z ∧ lineChain χ b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (χ b u a w l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin χ b u z 0 l e t (r t)

theorem lineCardM (h : linearPage χ b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM χ b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell.Affine
end

namespace Aster71.Bevel
open Swell

def GapC (b u χ : ℕ) := ∃ a w z l d c, Affine.CardC χ b u a w z l d c ∧
  Tilt.MapReady b u a w z w 2 u l d c χ

def GapM (b u χ : ℕ) := ∃ a w l d c, Affine.LineCardM χ b u a w l d c ∧
  Tilt.MapReady b u a w w w u u l d c χ


def GapClipSpan (b u χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z l d c, Affine.ClipLin.LineCardM χ b u a w z l d c ∧
      Tilt.FundsB b u a w z w 1 u l d c χ g L h

theorem GapClipSpan.ofCoverage {χ i j g b u a w z l d c : ℕ}
    (card : Affine.ClipLin.LineCardM χ b u a w z l d c)
    (cover : Tilt.Coverage b u a w z w 1 u l d c χ i j g g) :
    GapClipSpan b u χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapClipSpan.join {χ i j k g b u : ℕ}
    (a : GapClipSpan b u χ i j g) (c : GapClipSpan b u χ j k g) :
    GapClipSpan b u χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapClipM (b u χ : ℕ) :=
  ∀ g≤u, GapClipSpan b u χ (131071*b) ((b+u)*178344+1) g
def GapLinSpan (b u χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w l d c, Affine.LineCardM χ b u a w l d c ∧
      Tilt.FundsB b u a w w w u u l d c χ g L h

theorem GapLinSpan.ofCoverage {χ i j g b u a w l d c : ℕ}
    (card : Affine.LineCardM χ b u a w l d c)
    (cover : Tilt.Coverage b u a w w w u u l d c χ i j g g) :
    GapLinSpan b u χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapLinSpan.join {χ i j k g b u : ℕ}
    (a : GapLinSpan b u χ i j g) (c : GapLinSpan b u χ j k g) :
    GapLinSpan b u χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapLinChoice (b u χ : ℕ) :=
  ∀ g≤u, GapLinSpan b u χ (131071*b) ((b+u)*178344+1) g


end Aster71.Bevel

noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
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
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraCrop (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem extraLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementLin hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_startLin φ l a w) (roof_monoLin φ l a w)
    (fun _ => roof_finiteLin) (fun t _ => hr t)
    (fun P hP => project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end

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

variable {χ : ℕ}

theorem selectExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem selectBFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem rejectBExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.Mixed (Affine.lane χ) b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBFExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


theorem selectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectMFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  have hW := shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  unfold sharpened
  gcongr


theorem rejectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : Banner.widthLin H=3)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.MixedLin χ b u₁ z₀ 0 l e n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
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


open Clipped Bevel

open Aster71.Contact.Triple
section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem spill_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

end

theorem Trace.split_labels (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=6 ∨ Raw.index H=7) :
    ∃ χ : ℕ, (χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6)) ∧
      Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card ∧
      (χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) := by
  by_cases hg : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  · refine ⟨31+2*(Raw.index H-6),Or.inr rfl,?_,fun _ => hg⟩
    have he : (31+2*(Raw.index H-6))%2=1 := by omega
    simpa only [Affine.budget,Affine.lane,he,if_true,show 30≤31 by decide] using hh.large
  refine ⟨30+2*(Raw.index H-6),Or.inl rfl,?_,by omega⟩
  have he : (30+2*(Raw.index H-6))%2≠1 := by omega
  have hv : 250219999999999999 < (hits fam jets H).card := by
    push Not at hg
    refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  simpa only [Affine.budget,Affine.lane,if_neg he,show 30≤30 by decide,if_true,if_neg (show (30:ℕ)≠31 by decide)] using hv

theorem Trace.spill_reserve {χ L₀ L₁ y : ℕ} (τ : Trace ρ fam D S)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=L₁ ∨ y≤L₀-L₁)
    (hlin : Raw.index H=6 → H.totalDegree≤11 → Clipped.endWeight H≤1 := by omega) :
    Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) y μ := by
  refine ⟨?_,by
    intro hχ hb₁
    have hu : Raw.index H=6 := by omega
    have ht := hlin hu hb₁.le
    have hb' : H.totalDegree≤16 := by omega
    have hd : 131071≤131071+D.natDegree := by omega
    by_cases he : Aster71.Contact.Triple.LineEight.summit H%2=0
    · have a := Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
      have b := Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
    have a := Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    have ho : Aster71.Contact.Triple.LineEight.summit H%2=1 := by omega
    have b := Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
  intro M
  have hu : (if χ≤31 then 6 else 7)=Raw.index H := by split <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
  try dsimp only
  rw [hu,max_le_iff,max_le_iff,max_le_iff]
  have hv : ∀ n : ℕ, 1≤n → n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hn'
    split at hn' <;> omega
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · split
    next h =>
      obtain ⟨h₆,h₁⟩ := h
      split_ifs with h₇ h₈ h₉
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      exact Nat.zero_le _
    exact Nat.zero_le _
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hg ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
        (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
        (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have := τ.tight;omega)
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _

theorem Trace.gapCrop {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : Banner.width (toE H)=Raw.index H) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapC H.totalDegree (Raw.index H) χ)
    (hbig : Raw.index H=6 → 12≤H.totalDegree := by omega) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapM H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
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
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapClipLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapClipM H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,z,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS' 
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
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

  have hZ : Clipped.endWeight H=1 := by
    have hsep : pderiv 3 (toE H)≠0 := fun hz => hmix (by rw [hz,map_zero])
    have hvar := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hsep)
    obtain ⟨x,hx,hx₃⟩ := (mem_vars_iff_mem_support 3).mp hvar
    have h₁ := Koala73.Loom.highest Clipped.tag (toE H) _ hx
    rw [Clipped.tag_eq] at h₁
    change x 3 ≤ Clipped.endWeight (toE H) at h₁
    have h₂ := Finsupp.mem_support_iff.mp hx₃
    rw [←Clipped.base_top (E:=E) H]
    omega
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraClipLin hh.toAtom τ.positive
    hZ (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapLineChoice {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapLinChoice H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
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
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)




end Aster71.Swell
end
