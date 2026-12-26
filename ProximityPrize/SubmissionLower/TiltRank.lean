import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.BevelLedger
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Banner
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d l n u w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {H : Form k} {P : Labels k}

/-- Reserve the initial part of the price range for the trim rebate. -/
def labelReserve (w : ℕ) :=
  if w=207684 then 33021756 else if w=173730 then 24322200 else
    if w=4169520 then 571099322 else 78*w

def chargeStart (_b w : ℕ) := if 0<w then labelReserve w else 0

def tiltGap (b u a w z q₀ t₀ r₀ L₀ L₁ : ℕ) :=
  (DoubleCut.count a w z q₀ - DoubleCut.count (a-b) (w-u) (z-t₀) (q₀-r₀)) -
    (count a w z q₀ L₀ - count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))

def cutPrice (b u a w z q₀ t₀ r₀ L₀ L₁ c : ℕ) :=
  c - chargeStart b w * tiltGap b u a w z q₀ t₀ r₀ L₀ L₁

def quickPrice (b u a w z q₀ t₀ r₀ L₀ L₁ c : ℕ) :=
  if 0<w then
    c - labelReserve w * ((baseCount a w z q₀ - baseCount (a-b) (w-u) (z-t₀) (q₀-r₀)) -
      (valueCount a w z q₀ L₀ - valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
  else c

theorem price_exact (hM : Model a w z q₀) (hN : Model (a-b) (w-u) (z-t₀) (q₀-r₀))
    (hF : Fit a w z q₀ (a+w-L₀))
    (hG : Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁))) :
    cutPrice b u a w z q₀ t₀ r₀ L₀ L₁ c = quickPrice b u a w z q₀ t₀ r₀ L₀ L₁ c := by
  unfold cutPrice quickPrice chargeStart tiltGap
  split
  · rw [baseCount_eq hM,baseCount_eq hN,valueCount_eq hF hM,valueCount_eq hG hN]
  rw [zero_mul,Nat.sub_zero]

section
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {B F : MvPolynomial Coord E}

def tiltSpace (E : Type) [Field E] (a w z q₀ L₀ : ℕ) :=
  restrictSupport E (↑(tiles a w z q₀ L₀) : Set Shape)

theorem mem_tilt : F ∈ tiltSpace E a w z q₀ L₀ ↔ ∀ x ∈ F.support,x ∈ tiles a w z q₀ L₀ :=
  mem_restrictSupport_iff E

instance tilt_finite : Module.Finite E (tiltSpace E a w z q₀ L₀) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tilt_dim (E : Type) [Field E] (a w z q₀ L₀ : ℕ) :
    finrank E (tiltSpace E a w z q₀ L₀) = count a w z q₀ L₀ := by
  rw [tiltSpace,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

theorem tilt_product (hB : B∈tiltSpace E b u t₀ r₀ L₁)
    (hb : b≤a) (hu : u≤w) (hz : t₀≤z) (hq : r₀≤q₀) (hL : L₁≤L₀)
    (hF : F∈tiltSpace E (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) :
    B*F ∈ tiltSpace E a w z q₀ L₀ := by
  refine mem_tilt.mpr fun x hx => ?_
  obtain ⟨y,hy,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hx)
  have he := tile.mp (mem_tilt.mp hB y hy)
  have hf := tile.mp (mem_tilt.mp hF v hv)
  apply tile.mpr
  simp only [ord_eq,deg_eq,Finsupp.add_apply] at he hf ⊢
  omega

theorem tilt_bound (hp : principal φ B) (hh : B≠0) (hB : B∈tiltSpace E b u t₀ r₀ L₁)
    (hb : b≤a) (hu : u≤w) (hz : t₀≤z) (hq : r₀≤q₀) (hL : L₁≤L₀) :
    finrank E ((tiltSpace E a w z q₀ L₀).map φ.toLinearMap) ≤
      count a w z q₀ L₀ - count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) := by
  have hx : Function.Injective (LinearMap.mulLeft E B) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tiltSpace E a w z q₀ L₀)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tilt_dim] at hg
  have ht : (tiltSpace E (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)).map (LinearMap.mulLeft E B) ≤
      tiltSpace E a w z q₀ L₀ ⊓ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨F,hF,rfl⟩
    exact ⟨tilt_product hB hb hu hz hq hL hF,(hp _).mpr (dvd_mul_right _ F)⟩
  have hfin : Module.Finite E ↥(tiltSpace E a w z q₀ L₀ ⊓ LinearMap.ker φ.toLinearMap) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hs := Submodule.finrank_mono ht
  rw [inj_map_dim _ hx,tilt_dim] at hs
  omega

def tiltRoof (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ L₀ : ℕ) :=
  Banner.palette l ((tiltSpace E a w z q₀ L₀).map φ.toLinearMap)

instance tiltRoof_finite : Module.Finite E (tiltRoof φ l a w z q₀ L₀) := by
  unfold tiltRoof
  infer_instance

theorem strip_all (a w z q₀ r₀ : ℕ) : DoubleCut.stripC a w z q₀ r₀ (w+1) = Hinge.pool a w z q₀ := by
  ext x
  rw [DoubleCut.strip_memC,Hinge.inside,DoubleCut.mark_eq,ord_eq]
  split <;> omega

variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem base_tilt (hH : H ∈ frame k a w z q₀ L₀) : toE H ∈ tiltSpace E a w z q₀ L₀ := by
  refine mem_tilt.mpr fun x hx => ?_
  rw [Raw.base_support] at hx
  exact member.mp hH _ hx

theorem project_tilt (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ shelf k l a w z q₀ L₀) :
    Banner.project k φ P ∈ tiltRoof φ l a w z q₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  exact ⟨toE (P.coeff i),base_tilt (hf i),rfl⟩

theorem tilt_size (hp : principal φ (toE H)) (hh : H≠0)
    (ht : Clipped.endWeight H=2) (hq : topPair H=r₀)
    (hH : H ∈ frame k H.totalDegree (Raw.index H) 2 r₀ L₁)
    (hb : H.totalDegree≤a) (hu : Raw.index H≤w) (hz : 2≤z) (hv : r₀≤q₀) (hL : L₁≤L₀)
    (l : ℕ) (hgap : 0 < tiltGap H.totalDegree (Raw.index H) a w z q₀ 2 r₀ L₀ L₁) :
    finrank E (tiltRoof φ l a w z q₀ L₀) + (l+1)*tiltGap H.totalDegree (Raw.index H) a w z q₀ 2 r₀ L₀ L₁ ≤
      finrank E (DoubleCut.roofC φ l a w z q₀ r₀ (w+1)) := by
  have h₁ := tilt_bound hp (base_ne hh) (base_tilt hH) hb hu hz hv hL
  have h₂ := DoubleCut.tail_rank_sumC hp (base_ne hh)
    ((base_degree _).le.trans hb) ((base_index _).le.trans hu)
    ((DoubleCut.base_top H).trans ht) hz ((DoubleCut.base_pair H).trans hq) hv (w+1)
  rw [base_degree,base_index,strip_all] at h₂
  have h₃ : (DoubleCut.stripC (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) r₀
      (w+1-DoubleCut.spanIndex r₀ (toE H))).card ≤
      (Hinge.pool (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)).card :=
    Finset.card_le_card (filter_subset _ _)
  rw [tiltRoof,DoubleCut.roofC,palette_dim,palette_dim,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold tiltGap DoubleCut.count at hgap ⊢
  omega
end

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveCut {n₀ S : ℕ} {trim : Submodule E M} [Module.Finite E trim] [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hmin : ∀ t≤w,n₀≤bdr t) (htrim : ∀ P ∈ V,ρ P ∈ trim)
    (hsize : 0<S → finrank E trim+(l+1)*S ≤ finrank E (cap (w+1)))
    (hp : (l+1)*(c-n₀*S)+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),Polynomial.C H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  let paid := due w (fun t => (l+1)*fees t) bdr
  let saving := fun r : ℕ => if r<n₀ then (l+1)*S else 0
  have he (i : ℕ) (hi : i≤w+1) :
      ∑ t ∈ range i,(l+1)*fees t = finrank E (cap i) := by
    induction i with
    | zero => rw [sum_range_zero,h₀,finrank_bot]
    | succ i ih =>
      rw [sum_range_succ,hm i (by omega),ih (by omega)]
  have charge (r : ℕ) : layerLimit E ρ (Banner.layer V H l a w d n r) (paid r-saving r) ∧ saving r≤paid r := by
    by_cases hx' : r<n₀ ∧ 0<S
    · have hu : paid r = finrank E (cap (w+1)) := by
        rw [←he _ le_rfl]
        refine sum_congr rfl fun t ht => ?_
        exact if_pos (hx'.1.trans_le (hmin t (Nat.le_of_lt_succ (mem_range.mp ht))))
      have hsz := hsize hx'.2
      rw [hu,show saving r=(l+1)*S from if_pos hx'.1]
      refine ⟨?_,by omega⟩
      intro t p hp' hi
      have hx₁ : Submodule.span E (Set.range fun i => ρ (p i)) ≤ trim := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact htrim _ (hp' i).1
      have ht := Submodule.finrank_mono hx₁
      rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
      omega
    have hz' : saving r=0 := by
      unfold saving
      split
      · rw [show S=0 by omega,mul_zero]
      rfl
    rw [hz',Nat.sub_zero]
    exact ⟨fleet_limit h₀ hc hf hm hV hr r,Nat.zero_le _⟩
  have htotal : ∑ r ∈ range (bdr w),(paid r-saving r) ≤ (l+1)*(c-n₀*S) := by
    have hfilter : (range (bdr w)).filter (fun r => r<n₀) = range n₀ := by
      ext r
      simp only [mem_filter,mem_range]
      have := hmin w le_rfl
      omega
    have hs' : ∑ r ∈ range (bdr w),saving r=(l+1)*(n₀*S) := by
      unfold saving
      rw [←sum_filter,hfilter,sum_const,smul_eq_mul,card_range]
      ring
    have he' : (∑ r ∈ range (bdr w),(paid r-saving r))+(∑ r ∈ range (bdr w),saving r) =
        ∑ r ∈ range (bdr w),paid r := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun r _ => Nat.sub_add_cancel (charge r).2
    rw [hs'] at he'
    change ∑ r ∈ range (bdr w),paid r ≤ (l+1)*c at hh
    rw [Nat.mul_sub]
    omega
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=fun r => paid r-saving r) (m:=bdr w) hz (fun r _ => (charge r).1)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add htotal (layer_stopC htop hp₀ hsl hv hs)))

end Aster71.Bevel
end
