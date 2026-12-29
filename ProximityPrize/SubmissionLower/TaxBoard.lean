import ProximityPrize.SubmissionLower.MidProved
import ProximityPrize.SubmissionLower.MidPrice
import ProximityPrize.SubmissionLower.Slateord9_14
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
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


open Tests Contact
def Payable (b u r t z n : ℕ) := Afford b u r t z n ∨
  (b ≤ 251 ∧ u ≤ 111 ∧ (occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
    MidLicensed 144500 63000 b u r t z n 4495000000 longSum)
namespace Full
variable (h : Full f y H b u T)
include h

theorem pay (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hh : Payable b u r t z n) :
    T.card < n := by
  rcases hh with hh|⟨hb'',hu',hs₀,he⟩
  · exact h.afford g hp hd ha hR hm h₀ hh
  have hx := g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)

  have hm₀ : Band B H b u (MidsRate b u) (MidvRate u) l :=
    ⟨h.toTypeCap.model hb.toRoom,h.active,hb''.trans (by decide),hb.speed,hb.scale.trans (by decide),hb.multiple,
      by unfold MidsRate;omega,by unfold MidvRate;omega⟩
  refine hm₀.scene g.rates (by decide) hj ho hw (by positivity) ?_
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  exact MidBound.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.toRoom.flat.le)
    (by unfold MidsRate MidvRate;omega) (by unfold MidvRate;omega) (by unfold MidsRate MidvRate;omega)
    hm₀.law hm₀.deg hm₀.indexSpeed (by unfold MidsRate MidvRate;omega) h.active hb'' hu' h.prime hR hm
    ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t l : ℕ} {W : Trial} {D : Window} {L : List Window}
def priced (W : Trial) (u : ℕ) (D : Window) :=
  if D.first = 2 then
    u ≤ 111 ∧ light D.lo u W.r W.t W.z ∧
      midWindowI {D with first:=1} u W.r W.t W.z (W.price u) 4495000000
  else testI W false u D
instance : Decidable (priced W u D) := by unfold priced;infer_instance

theorem priced.sound (h : priced W u D)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Payable b u W.r W.t W.z (W.price u) := by
  unfold priced at h
  split at h
  · exact Or.inr ⟨hv.trans h.2.2.1,h.1,h.2.1.sound hl,h.2.2.sound hu hl hv⟩
  exact Or.inl (h.sound hu hl hv)
def homeCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ priced W u D) && homeCover W u v (D.hi+1) L

theorem homeCovered (h : homeCover W u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : Payable b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    have := of_decide_eq_true (show decide (v < l) = true from h)
    omega
  | cons D L ih =>
    rw [homeCover,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt b D.hi with he|he
    · exact h.1.2.sound hu (h.1.1.trans hl) he
    exact ih h.2 he

structure Rated (W : Trial) (a v : ℕ) : Prop where
  globalCheck : (flood W).Scoped (limitU W v)
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Payable b u W.r W.t W.z (W.price u)

def scanRated (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => homeCover W i (limitA W a) (lowerI W false i) L &&
    scanRated W a v (i+1) M

theorem scanRated.sound {M : List (List Window)} (h : scanRated W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Payable b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [scanRated,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [scanRated,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact homeCovered h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def ratedTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && smallProjection W v && scanRated W a v 3 M && scanCap v W true 3 N

theorem ratedTest.sound {M N : List (List Window)} (h : ratedTest W a v M N = true) :
    Rated W a v := by
  simp only [ratedTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu _ hv => small_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤256 at hb
    change u+W.t≤111 at ht
    have hh : u-3 < 109 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanRated.sound hs hu hu

end Aster71.Tests
end
set_option linter.all false
set_option Elab.async false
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
theorem Excess.focus_rate (h : Excess f y R D H W) (g : Concrete k f y) (hr : Seed f y R) (hw : Rated W A U)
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
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤256;omega) (by change index H+W.t≤111;omega)
    (h.toAtom.box hr) (by decide) h.large.le (by omega)
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.globalCheck.positive h.positive
    exact h.large.not_ge (hf.pay g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Aster71.Raw
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1982000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def shadowTrial (W : Trial) (a v : ℕ) : Trial := ⟨W.c,256-a,111-v,W.z,[]⟩

structure Taxed (W : Trial) (a v : ℕ) : Prop where
  rate : 0 < W.c
  project : checkProjection (shadowTrial W a v) = true
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 256 → 2*u+W.t ≤ 111 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Payable b u W.r W.t W.z (W.price u)

def taxTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection (shadowTrial W a v) && scanRated W a v 3 M && scanI W true 3 N

theorem taxTest.sound {M N : List (List Window)} (h : taxTest W a v M N = true) :
    Taxed W a v := by
  simp only [taxTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanRated.sound hs hu hu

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
    (hb : b+W.r ≤ 256) (hw : u+W.t ≤ 111) (hx : W.price u ≤ T.card) :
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
    (hu : 0 < u) (hb : b+W.r ≤ 256) (hw : u+W.t ≤ 111)
    (ha : b ≤ a₁) (hv : u ≤ v₁)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) := by
  have hf : Full f y H b u T := by
    refine ⟨hh,?_,by omega⟩
    by_contra hn
    obtain ⟨h₁,h₂⟩ := projection_sound h.project hu
      (show u+(shadowTrial W a₁ v₁).t ≤ 111 by unfold shadowTrial; dsimp; omega)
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
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤256;omega) (by change index H+W.t≤111;omega)
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt ha)] at h₁;omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hv)] at h₂;omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.positive h.positive
    exact h.large.not_ge (hf.pay g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Aster71.Raw
end
