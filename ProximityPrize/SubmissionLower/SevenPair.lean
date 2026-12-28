import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ}
  {cuts : List ℕ} {xs : List Node}

def pairPlan (b u q a w z p : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p 3 0 t-clearRow (a-b) (w-u) (z-2) (p-3) 3 q t
  stride := 6
  valid := fun i j => threeInterval w z p 0 i j && threeInterval (w-u) (z-2) (p-3) q i j
  breaks := cuts

def PairOrdered (b u q a w z p : ℕ) := ∀ t : ℕ,
  (rowC (a-b) (w-u) (z-2) (p-3) 3 q t).card ≤ (rowC a w z p 3 0 t).card

theorem pairPlan_sound (ha : WindowFit a w z p)
    (ht : WindowFit (a-b) (w-u) (z-2) (p-3))
    (ho : PairOrdered b u q a w z p) :
    (pairPlan b u q a w z p cuts).Sound (incrementC a w z p 3 b u q) := by
  constructor
  · exact Nat.zero_lt_succ _
  · intro t
    simp only [pairPlan,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall (Or.inr rfl : 3=2 ∨ 3=3),
      DoubleCut.volume_eq ht.cap.tall (Or.inr rfl : 3=2 ∨ 3=3)]
  · intro i j hh
    simp only [pairPlan,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

namespace Affine
open Banner

structure CardPair (χ b u q a w z p l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : PairOrdered b u q a w z p → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p 3 b u q t*r t) ≤ c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardPair (h : pageMix (lane χ) b u a w l e i x xs=true)
    (hq : 0<q) (hu : q≤u) (hn : u≠5)
    (ha : fitD a w z p=true) (ht : fitD (a-b) (w-u) (z-2) (p-3)=true)
    (hs : withinCardCost c ((pairPlan b u q a w z p cuts).scaled w u q 0 i x xs)=true) :
    CardPair χ b u q a w z p l e c := by
  obtain ⟨hb,hc⟩ := page_basic h
  refine ⟨hb,fun ho => ⟨bdr u q i x xs,?_,?_⟩⟩
  · obtain ⟨v,hv,he⟩ := withinCardCost_sound hs
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound (pairPlan_sound (fitD_sound ha) (fitD_sound ht) ho)
      (Nat.zero_le _) hq hv).trans he
  intro t hh
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix hb.positive hu hh hc

end Affine
end Aster71.Swell

namespace Aster71.Bevel
open Swell

def GapSevenSpan (b u q χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z p l d c, Affine.CardPair χ b u q a w z p l d c ∧
      Tilt.FundsB b u a w z p 2 3 l d c χ g L h

theorem GapSevenSpan.ofCoverage {χ i j g b u q a w z p l d c : ℕ}
    (card : Affine.CardPair χ b u q a w z p l d c)
    (cover : Tilt.Coverage b u a w z p 2 3 l d c χ i j g g) :
    GapSevenSpan b u q χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,p,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapSevenSpan.join {χ i j k g b u q : ℕ}
    (a : GapSevenSpan b u q χ i j g) (c : GapSevenSpan b u q χ j k g) :
    GapSevenSpan b u q χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapSeven (b u q χ : ℕ) :=
  ∀ g≤u, GapSevenSpan b u q χ (131071*b) ((b+u)*178344+1) g

end Aster71.Bevel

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
theorem extraPair (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=3) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 3 L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ 3 H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤3 ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ 3) (DoubleCut.roof_monoC φ l a w z q₀ 3)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,?_,hn⟩
  · refine Submodule.span_mono (Set.image_mono ?_) hy
    intro P h
    exact ⟨store_sub h.1,h.2⟩
  refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hs
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨h₁,h₂,_,_,h₃⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨h₁,h₂,h₃⟩

end Aster71.Bevel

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


theorem seven_pair (hu : Raw.index H=7) (hq : Banner.width (toE H)=7) :
    DoubleCut.topPair H=3 := by
  have hhi : DoubleCut.topPair H≤3 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 7 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  by_contra he
  have hsmall : Banner.width (toE H)≤6 := by
    refine Finset.sup_le fun x hx => ?_
    have hv := (Koala73.Loom.highest DoubleCut.tag (toE H) x hx)
    change Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair (toE H) at hv
    rw [DoubleCut.base_pair,DoubleCut.tag_eq] at hv
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq]
    omega
  omega

theorem Trace.gapSeven {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : Banner.width (toE H)=q) (hp₃ : DoubleCut.topPair H=3) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapSeven H.totalDegree (Raw.index H) q χ)
    (hbig : Raw.index H=6 → 12≤H.totalDegree := by omega) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : PairOrdered H.totalDegree (Raw.index H) q a w z₀ p₀ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hp₃) hF.meter.joint t).2
    rw [base_degree,base_index] at hv
    rw [←hq]
    exact hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraPair hh.toAtom τ.positive htop hp₃ hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF (by rw [hq];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
