import ProximityPrize.SubmissionLower.P17SurfaceSquareGroup
import ProximityPrize.SubmissionLower.P16ShelfGauge
import ProximityPrize.SubmissionLower.P16Arc015
import ProximityPrize.SubmissionLower.P17SurfaceSquareGroup
import ProximityPrize.SubmissionLower.P16Slateord7_8
import ProximityPrize.SubmissionLower.P16MidPrice
import ProximityPrize.SubmissionLower.P17MixQuartic1Group
import ProximityPrize.SubmissionLower.P17MixExtra2Group
import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16Arc020
import ProximityPrize.SubmissionLower.P16BevelTangent

set_option linter.all false
set_option Elab.async false

section UnitQuinticFirst
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}


section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Pine71.Contact.JointSeed.Fourth
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Layers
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
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 540 235 540 (compactRow k f.labels y 540) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 128)
    (hex : ∃ V, Pole.Extra g.d y f.labels V)
    (mode : (b ≤ 228 ∧ u ≤ 100) ∨ ∃ F G q, Bounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
      q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FineLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (FinesRate b u) (FinevRate u) := ht.speed
  have high : 193 ≤ FinevRate u := by unfold FinevRate;split <;> omega
  have ceiling : u ≤ 100 → 2*(u-3)+1 ≤ FinevRate u := by
    unfold FinevRate;split <;> omega
  replace mode := mode.imp_left (fun h => And.intro (show 2*(b-1) ≤ FinesRate b u by
    unfold FinesRate;omega) (ceiling h.2))
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117820 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (FinesRate b u) (FinevRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    exact hc₀.2.2.imp (fun a => ⟨a,by omega⟩) fun h => ⟨h.1,46,le_rfl,h.2,hex⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 (by omega) (by unfold FinesRate;decide) (by omega)
      (h.toTypeCap.model ht.toRoom).law
      (mode.imp_right (by
        rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,by unfold FinesRate;decide,high,fun z hz => h₅ z (h.inside (hS hz))⟩))
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
  · exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  exact (hb.curves hj he (by unfold FinesRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


theorem price_mid (mini : Supply f.labels y 540 235 540 (compactRow k f.labels y 540) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : midFee b u) (hu : u ≤ 100)
    (hex : (∃ V, Pole.Extra g.d y f.labels V) ∨ (b ≤ 97 ∧ u ≤ 46))
 :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,hsmall,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine LevelLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (LevelsRate b u) (LevelvRate u) := ht.speed
  have high : LevelvRate u = 76 ∨ 95 ≤ LevelvRate u := by unfold LevelvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ LevelvRate u := by unfold LevelvRate;split <;> omega
  have hb : 2*(b-1) ≤ LevelsRate b u := by unfold LevelsRate;omega
  have hb' : LevelsRate b u ≤ 588 := by
    have := h.small
    unfold LevelsRate LevelvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117820 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (LevelsRate b u) (LevelvRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    rcases hex with hex|⟨ha,hb⟩
    · exact hc₀.2.2.imp (fun a => ⟨a,by omega⟩) fun h => ⟨h.1,46,le_rfl,h.2,hex⟩
    exact Or.inl ⟨hsmall ha hb,by omega⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 (Or.inr high) hb' (by omega)
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end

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

/-- The extra allowance on large orders can only be used after paying
the fixed charge. The cap bounds every other factor in this case. -/
theorem charge_add {a b x y z : ℕ} (h : x+y ≤ z) :
    charge15 a x + charge15 b y ≤ charge15 (a+b) z := by
  have cap (a x : ℕ) : charge15 a x ≤ 2280*x+48*a := by unfold charge15;omega
  have hx := cap a x
  have hy := cap b y
  unfold charge15 at *
  omega

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    screenPrice F.totalDegree (index F) + screenPrice G.totalDegree (index G) ≤
    screenPrice (F*G).totalDegree (index (F*G)) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold screenPrice
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have he : enlarged F.totalDegree (index F) + enlarged G.totalDegree (index G) ≤
      enlarged (F.totalDegree+G.totalDegree) (index F+index G) := by
    unfold enlarged
    omega
  exact charge_add he

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ screenPrice H.totalDegree (index H)) :
    (locus y T R).card ≤ R.totalDegree + screenPrice R.totalDegree (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + screenPrice H.totalDegree (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Pine71.Raw
end
end UnitQuinticFirst

section UnitQuinticStarter
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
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
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


namespace JointSeed.Quintic

def convertField (E : Type) [Field E] [Algebra (Polynomial k) E]
    (V : Fin 9 → Form k) (i : ℕ) : MvPolynomial Coord E :=
  if hi : i < 9 then MvPolynomial.C ((24:E)^(8-i))*MvPolynomial.map (algebraMap (Polynomial k) E) (V ⟨i,hi⟩) else 0

theorem scalar_nonzero : (24:E) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)

variable {V : Fin 9 → Form k}
theorem Result.extra (h : Result ρ fam V) (d : Derivation ℤ E E) (hd : NaturalDeriv k d)
    (hl : ∃ i : Fin 9, 0 < i.val ∧ V i ≠ 0) : Pole.Extra d jets fam.labels (convertField E V) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,h₁,h₂⟩ := hl
    have hg : toE (V i) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr h₂
    refine ⟨i,h₁,i.isLt,?_⟩
    rw [convertField,dif_pos i.isLt]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ scalar_nonzero)) hg
  · intro i hi
    rw [convertField,dif_pos hi]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add,base_degree]
    exact (h.bounds ⟨i,hi⟩).1.trans (Nat.sub_le ..)
  · intro i hi
    rw [convertField,dif_pos hi]
    have hw := (h.bounds ⟨i,hi⟩).2
    rw [←base_index (E:=E)] at hw
    exact (WeightCap.const (w:=(Fin.val : Coord → ℕ)) ((24:E)^(8-i))).mul
      (show WeightCap Fin.val (46-4*i) (toE (V ⟨i,hi⟩)) from
         fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw) |>.mono (by rw [zero_add];omega)
  intro z hz
  let L := (fam.g z).map ρ
  have he := congrArg ν (h.hits z hz)
  rw [map_zero,evaluate,map_sum] at he
  rw [←he,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [convertField,dif_pos i.isLt,map_mul,eval_C]
  change (-d (ν (state L 3)))^i.val*((24:E)^(8-i.val)*eval (point E L) (toE (V i))) =
      ν ((-Fourth.last L)^i.val*24^(8-i.val)*eval (state L) (V i))
  rw [read_field,hd,map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,Fourth.last,mul_assoc]

theorem Result.small (h : Result ρ fam V)
    (hl : ¬∃ i : Fin 9, 0 < i.val ∧ V i ≠ 0) : Launch ρ fam (V 0) E := by
  push Not at hl
  have hn : V 0 ≠ 0 := by
    obtain ⟨i,h₀⟩ := h.live
    have hi : i=0 := by
      by_contra hb
      exact h₀ (hl i (by omega))
    exact hi ▸ h₀
  refine ⟨hn,(h.bounds 0).1.trans (by decide),(h.bounds 0).2.trans (by decide),
    (h.heights 0).trans (by decide),?_⟩
  intro z hz
  let L := (fam.g z).map ρ
  have he := h.hits z hz
  unfold evaluate at he
  rw [Fin.sum_univ_succ] at he
  have h₀ (i : Fin 8) : V i.succ = 0 := hl i.succ (by simp)
  have he' : (24:Polynomial k)^8 * eval (state L) (V 0) = 0 := by simpa [h₀] using he
  have ht := congrArg (algebraMap (Polynomial k) E) he'
  rw [map_mul,map_pow,map_ofNat,map_zero] at ht
  change eval (point E L) (toE (V 0)) = 0
  rw [read_field]
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ scalar_nonzero)

end JointSeed.Quintic

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 228 ∧ Raw.index F ≤ 100) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,169*178305-132140,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩


def MoreData (g : Concrete k fam jets) : Prop :=
  ∃ V, Pole.Extra g.d jets fam.labels V

theorem complete_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧
      ((F.totalDegree ≤ 97 ∧ Raw.index F ≤ 46) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 228 ∧ Raw.index F ≤ 100) ∨ MotionData (ρ:=ρ) g))) := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 9, 0 < i.val ∧ V i ≠ 0
  · obtain ⟨F,hF,hm⟩ := fast_launch ρ fam fit g
    exact ⟨F,hF,Or.inr ⟨⟨_,hV.extra g.d g.properties.deriv hl⟩,hm⟩⟩
  exact ⟨V 0,hV.small (E:=E) hl,Or.inl (hV.bounds 0)⟩
end Pine71.Contact
end
end UnitQuinticStarter

section UnitBasinSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

structure WideBounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 228 F
  next : WeightCap Fin.val 100 F
  lead : WeightCap (fun _ => 1) 228 G
  endCap : WeightCap Fin.val 100 G

theorem WideBounds.one (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 456 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=228) (b:=228) h.lead (h.first.mono (by decide)) le_rfl hb (by omega) (after_one 3)

theorem WideBounds.idx (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 201 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=100) (b:=101) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 201 by decide).trans hb) (after_index 3)

theorem WideBounds.stream (h : WideBounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 456 ≤ s) (hv : 201 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem WideBounds.allowed (h : WideBounds F G) (hc : Speeds B l s v) (hs : 456 ≤ s)
    (hv : 201 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem WideBounds.curves [CharP E 2130706433] (h : WideBounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 456 ≤ s) (hv : 201 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 228 100 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 228 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


theorem WideBounds.data (h : WideBounds F G) (hs : 456 ≤ s) (hv : 201 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Pine71.Contact.JointSeed.Fourth

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_wider [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 20000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 295) (hw' : w₀ ≤ 128)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 456 ≤ s ∧ 201 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 295 ∧ a ≤ 128 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 295) (ha₁ : a ≤ 128) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 295 ∧ a ≤ 128 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf hu₁ hv₁ (by omega) (Or.inr hv),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 228 100 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 228 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 228 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hsf
  · rw [he.second,driver_mover];exact hh₁.idx d hvf
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_wider [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 108 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75367) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 588)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 456 ≤ s ∧ 201 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 295) (hw' : w₀ ≤ 128) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 540 ∧ WeightCap Fin.val 235 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117820 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(20000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hsf hvf hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 20000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_wider he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz => h₇ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 20000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  have modeFee : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ (444 ≤ s ∧ 193 ≤ v₀) := by
    rcases mode with h|⟨_,_,_,_,_,_,_,hs,hv,_⟩
    · exact Or.inl h
    exact Or.inr ⟨by omega,by omega⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs (Or.inr hv) hs' (fun h => False.elim (Nat.not_lt.mpr (show 76 ≤ v₀ by rcases hv with a|a;exact le_of_eq a.symm;exact le_trans (by decide : 76 ≤ 95) a) h)) modeFee
    (Pole.graph_cut he (by omega) (Or.inr hv) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end
end UnitBasinSurface

section UnitBasinMotion
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 18000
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
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}



open JointSeed.Fourth

theorem basin_motion (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
      w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (fieldJet E ρ fam z) X₀ = eval (fieldJet E ρ fam z) Y₀ * g.d (fieldJet E ρ fam z 3) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  have hb := h.bounds (E:=E)
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    have hA' : toE A ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr hn
    refine ⟨toE A,toE A,169*178305,⟨hb.first,hb.next,hb.first,hb.next⟩,hA',
      polyBox_map (altitude_iff.mp h.fh.le),by decide,?_⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := JointSeed.Quintic.scalar_nonzero
    rw [(mul_eq_zero.mp hh).resolve_left h₂,mul_zero,zero_mul]
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨toE A,toE Q,169*178305-132140,
    ⟨hb.first,hb.next,hb.lead.mono (by decide),hb.endCap.mono (by decide)⟩,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩

theorem basin_extra (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ V, Pole.Extra g.d (fieldJet E ρ fam) fam.labels V 49 := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 9, 0 < i.val ∧ V i ≠ 0
  · have h := hV.extra g.d g.properties.deriv hl
    exact ⟨_,h.live,h.ordinary,fun i hi => (h.index i hi).mono (by omega),h.value⟩
  have h := hV.small (E:=E) hl
  have hn : toE (V 0) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr h.ne
  let L : ℕ → MvPolynomial Coord E := fun i => if i=1 then toE (V 0) else 0
  refine ⟨L,⟨1,by decide,by decide,by simpa [L] using hn⟩,?_,?_,?_⟩
  · intro i hi
    unfold L
    split
    · rw [base_degree]
      exact (hV.bounds 0).1.trans (by decide)
    simp
  · intro i hi
    unfold L
    split
    · subst i
      have hw : Raw.index (V 0) ≤ 46 := (hV.bounds 0).2.trans (by decide)
      rw [←base_index (E:=E)] at hw
      exact fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw
    exact fun _ ha => False.elim (by simp at ha)
  intro z hz
  apply sum_eq_zero
  intro i hi
  unfold L
  split <;> simp [h.vanishes z hz]

end Pine71.Contact
end
end UnitBasinMotion

section UnitReserveTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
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
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_mid (mini : Supply f.labels y 540 235 540 (compactRow k f.labels y 540) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 128)
    (hs₀ : (occupancy 540 235 b u 0 0 0 540:ℚ) < compactSum) (hwide : 188 ≤ MidsRate b u)
    (he : MidLicensed 144500 63000 b u r t z n (graphFee 270) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (MidsRate b u) (MidvRate u) := ht.speed
  have high : MidvRate u = 76 ∨ 95 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hb : 2*(b-1) ≤ MidsRate b u := by unfold MidsRate;omega
  have hb' : MidsRate b u ≤ 588 := by
    have := h.small
    unfold MidsRate MidvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117820 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (MidsRate b u) (MidvRate u) 270 g.d y S := Or.inl ⟨le_rfl,by omega⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced (by decide : 108 ≤ 270) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hwide (Or.inr high) hb' (by omega)
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def reserveGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (reserveGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold reserveGate;dsimp only;infer_instance

theorem reserveGate.sound (hg : reserveGate b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def reserveWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 295 ∧ 0 < D.eps ∧
    reserveGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    reserveGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (reserveWindow D u r t z n f) := by
  unfold reserveWindow;dsimp only;infer_instance

theorem reserveWindow.sound (h : reserveWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv



def extraWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 500 ≤ D.first then
    u ≤ 128 ∧ compactI D.lo u ∧ 188 ≤ MidsRate D.lo u ∧
      reserveWindow { D with first := D.first-500 } u W.r W.t W.z (W.price u) (graphFee 270)
  else testI W false u D

instance : Decidable (extraWindow W u D) := by unfold extraWindow;infer_instance

theorem extraWindow.sound (h : extraWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold extraWindow at h
  split at h
  · obtain ⟨hb,hc,hs,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (by unfold MidsRate at hs ⊢;omega)
      (he.sound hu hl hh)
  exact testI.sound h hu hl hh

def extraCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ extraWindow W u D) && extraCover W u v (D.hi+1) L

theorem extraCover.sound {L : List Window} (hc : extraCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [extraCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [extraCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def extraScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => extraCover W i (limitA W a) (lowerI W false i) L &&
    extraScan W a v (i+1) M

theorem extraScan.sound {M : List (List Window)} (h : extraScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [extraScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [extraScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact extraCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def extraTrim (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && extraScan W a v 3 M

theorem extraTrim.sound {M : List (List Window)} (h : extraTrim W a v M = true) :
    Trimmed W a v := by
  simp only [extraTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤295 at hb
    change u+W.t≤128 at ht
    have hh : u-3 < 126 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  exact fun _ _ hu => extraScan.sound hs hu hu

def extraTax (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && extraScan W a v 3 M

theorem extraTax.sound {M : List (List Window)} (h : extraTax W a v M = true) :
    Taxed W a v := by
  simp only [extraTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨hc,hp,?_⟩
  exact fun _ _ hu => extraScan.sound hs hu hu

end Pine71.Tests
end
end UnitReserveTrial

section UnitBasinTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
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
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_high (mini : Supply f.labels y 540 235 540 (compactRow k f.labels y 540) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 128)
    (hs₀ : (occupancy 540 235 b u 0 0 0 540:ℚ) < compactSum) (hex : ∃ V, Pole.Extra g.d y f.labels V 49)
    (mode : ∃ F G q, WideBounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
        q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3))
    (he : ShelfLicensed 144500 63000 b u r t z n (graphFee 122) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine ShelfLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  obtain ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩ := mode
  have he : Speeds B l (ShelfsRate b u) (ShelfvRate u) := ht.speed
  have high : 201 ≤ ShelfvRate u := by unfold ShelfvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117820 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (ShelfsRate b u) (ShelfvRate u) 122 g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    refine Or.inr ⟨by unfold ShelfsRate;decide,49,by decide,?_,hex⟩
    unfold ShelfvRate
    split <;> decide
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_wider (by decide : 108 ≤ 122) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (by unfold ShelfsRate;decide) (Or.inr (by omega)) (by unfold ShelfsRate;decide)
      (h.toTypeCap.model ht.toRoom).law
      (Or.inr ⟨X₀,Y₀,q,hb,hg,hG,hq,by unfold ShelfsRate;decide,high,fun z hz => hlaw z (h.inside (hS hz))⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hb.curves hj he (by unfold ShelfsRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def Shelfhv (b u s : ℕ) :=
  let v := ShelfvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Shelfmv (b u s a w : ℕ) :=
  let v := ShelfvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Shelfhv_eq (hs : 33*ShelfvRate u ≤ s) (b : ℕ) : (Shelfhv b u s:ℚ) = ShelfcostH b u s := by
  have he : 220*u*ShelfvRate u ≤ 120*b*ShelfvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*ShelfvRate u),Nat.zero_le (b*ShelfvRate u)]
  unfold Shelfhv ShelfcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Shelfmv_eq (hs : 33*ShelfvRate u ≤ s) (b a w : ℕ) :
    (Shelfmv b u s a w:ℚ) = ShelfcostM b u s a w := by
  have he : 220*u*w*ShelfvRate u ≤ 20*ShelfvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*ShelfvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*ShelfvRate u)]
  unfold Shelfmv ShelfcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def deepGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Shelfmv b u s b u
  let c := Shelfmv b u s r t
  let y := Shelfmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*ShelfvRate u ≤ s ∧ 9120 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*ShelfvRate u ∧
    117820*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Shelfhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (deepGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold deepGate;dsimp only;infer_instance

theorem deepGate.sound (hg : deepGate b u r t z n m L₀ s f κ ε p q j) :
    ShelfGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Shelfhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Shelfmv_eq hs]
    exact_mod_cast hk
  · rw [←Shelfmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Shelfhv_eq hs,←Shelfmv_eq hs,←Shelfmv_eq hs,←Shelfmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Shelfhv b u s) (Shelfmv b u s b u) (Shelfmv b u s r t)
      (↑(Shelfmv b u s 144503 63003+ε+z*Shelfmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def deepWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Shelfmv D.lo u D.left D.lo u) (Shelfmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := ShelfvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 295 ∧ 0 < D.eps ∧
    deepGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    deepGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (deepWindow D u r t z n f) := by
  unfold deepWindow;dsimp only;infer_instance

theorem deepWindow.sound (h : deepWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Shelfhv : b ≤ D.hi) :
    ShelfLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact ShelfLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Shelfhv



def highWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 1000 ≤ D.first then
    u ≤ 128 ∧ compactI D.lo u ∧
      deepWindow { D with first := D.first-1000 } u W.r W.t W.z (W.price u) (graphFee 122)
  else extraWindow W u D

instance : Decidable (highWindow W u D) := by unfold highWindow;infer_instance

theorem highWindow.sound (h : highWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold highWindow at h
  split at h
  · obtain ⟨hb,hc,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_high (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (basin_extra ρ fam fit g) (basin_motion ρ fam fit g)
      (he.sound hu hl hh)
  exact extraWindow.sound h hu hl hh

def highCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ highWindow W u D) && highCover W u v (D.hi+1) L

theorem highCover.sound {L : List Window} (hc : highCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [highCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [highCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def highScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => highCover W i (limitA W a) (lowerI W false i) L &&
    highScan W a v (i+1) M

theorem highScan.sound {M : List (List Window)} (h : highScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [highScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [highScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact highCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def highTrim (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && highScan W a v 3 M

theorem highTrim.sound {M : List (List Window)} (h : highTrim W a v M = true) :
    Trimmed W a v := by
  simp only [highTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤295 at hb
    change u+W.t≤128 at ht
    have hh : u-3 < 126 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  exact fun _ _ hu => highScan.sound hs hu hu

def highTax (W : Trial) (a v : ℕ) (M : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && highScan W a v 3 M

theorem highTax.sound {M : List (List Window)} (h : highTax W a v M = true) :
    Taxed W a v := by
  simp only [highTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hp⟩,hs⟩ := h
  refine ⟨hc,hp,?_⟩
  exact fun _ _ hu => highScan.sound hs hu hu

end Pine71.Tests
end
end UnitBasinTrial

