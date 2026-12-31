import Mathlib.Data.Nat.Prime.Factorial
import ProximityPrize.SubmissionLower.QuadShoreArcJet
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionLower.QuadThinTags
import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadArrowDPair
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F : Poly k} {w : Rect} {ι : Type}

def atTime (ξ : k) : Poly k →+* Wide k := MvPolynomial.map (Polynomial.evalRingHom ξ)

theorem time_bound (ξ : k) (P : Poly k) (i : Fin 4) : degreeOf i (atTime ξ P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro m hm
  apply monomial_le_degreeOf
  by_contra h
  apply mem_support_iff.mp hm
  rw [atTime,coeff_map,notMem_support_iff.mp h,map_zero]

def point (ξ : k) (y : Polynomial k) (s t : k) : Wide k →ₐ[k] k :=
  aeval ![y.eval ξ,y.derivative.eval ξ,s,t]

theorem time_value (ξ : k) (y : Polynomial k) (s t : k) (P : Poly k) :
    point ξ y s t (atTime ξ P)=(track y s t P).eval ξ := by
  have h : (point ξ y s t).toRingHom.comp (atTime ξ) =
      (Polynomial.evalRingHom ξ).comp (track y s t) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [point,track,atTime]
    intro i
    fin_cases i <;> simp [point,track,atTime]
  exact DFunLike.congr_fun h P

variable [CharP k 2130706433]

theorem Level.covers {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k} {ξ : k}
    (h : Level w F) (he : ∀z∈Γ, track (g z) (S z) (T z) F=0)
    (hn : ∀z∈Γ, (track (g z) (S z) (T z) (disc F)).eval ξ ≠ 0) :
    Covers (Generic.Budget.fast (levels k w h.pos)) Γ
      (fun z => point ξ (g z) (S z) (T z)) (fun z => Polynomial.taylor ξ (g z)) := by
  intro n hn'
  let d := atTime ξ (disc F)
  let P (j : ℕ) := C (j.factorial:k)⁻¹*d^(n-j)*atTime ξ (jet F j)
  refine ⟨d^n,P,?_,?_,?_⟩
  · apply mem_room.mpr
    intro i
    have := h.pos i
    apply (degreeOf_pow_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.disc_size i)
    apply (Nat.mul_le_mul_left n hm).trans
    change _ ≤ w i*(2*(n+1))
    rw [show n*(2*w i)=w i*(2*n) by ring]
    gcongr <;>omega
  · intro j hj
    apply mem_room.mpr
    intro i
    apply (degreeOf_mul_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.disc_size i)
    have h₁ := (degreeOf_C_mul_le (d^(n-j)) i (j.factorial:k)⁻¹).trans
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hm))
    have h₂ := (time_bound ξ (jet F j) i).trans (h.jet_size j i)
    apply (Nat.add_le_add h₁ h₂).trans
    change _ ≤ w i*(2*(n+1))
    rw [show w i*(2*(n+1))=(n-j)*(2*w i)+w i*(2*j)+2*w i by
      conv_lhs => rw [←Nat.sub_add_cancel hj]
      ring]
    have := h.pos i
    omega
  intro z hz
  refine ⟨?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (by rw [show d = _ from rfl,time_value]; exact hn z hz)
  intro j hj
  have hp : (j.factorial:k)≠0 := by
    have hprime : Nat.Prime 2130706433 :=
      (CharP.char_is_prime_or_zero k 2130706433).resolve_right Dp
    exact fun he => (show j<2130706433 by omega).not_ge
      (hprime.dvd_factorial.mp ((CharP.cast_eq_zero_iff k 2130706433 _).mp he))
  have hh : ((Polynomial.derivative^[j]) (g z)).eval ξ =
      (j.factorial:k)*(Polynomial.taylor ξ (g z)).coeff j := by
    rw [←Polynomial.factorial_smul_hasseDeriv, Polynomial.taylor_coeff]
    simp [nsmul_eq_mul]
  dsimp only [P,d]
  rw [map_mul,map_mul,map_pow,map_pow,show point ξ (g z) (S z) (T z)
    (C (j.factorial:k)⁻¹)=(j.factorial:k)⁻¹ from (point ..).commutes _,time_value,time_value,
    jet_at (he z hz) h.vel,Polynomial.eval_mul,Polynomial.eval_pow,hh]
  conv_rhs => rw [←Nat.sub_add_cancel hj,pow_add]
  field_simp
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {F G : Poly k} {R L : Type} [CommRing R] [CommRing L]
  [Algebra R L] {A B : R}

private theorem stable (M : Submonoid R) [IsLocalization M L]
    [IsDomain R] [UniqueFactorizationMonoid R]
    (hm : Function.Injective (algebraMap R L)) (h : IsRelPrime A B) :
    IsRelPrime (algebraMap R L A) (algebraMap R L B) := by
  intro z hz hz'
  let m := algebraMap R L
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M z
  change z*m (b:R)=m a at hab
  have hb : IsUnit (m (b:R)) := IsLocalization.map_units L b
  have hdiv {c : R} (hc : z ∣ m c) : ∃ d : M, a ∣ c*(d:R) := by
    have h' : m a ∣ m c := by rw [←hab];exact ((mul_dvd_mul_left z (hb.dvd : m (b:R) ∣ 1)).trans (by simpa using hc) : z*m (b:R) ∣ m c)
    obtain ⟨w,hw⟩ := h'
    obtain ⟨⟨p,q⟩,hpq⟩ := IsLocalization.surj M w
    refine ⟨q,p,hm ?_⟩
    change m (c*(q:R))=m (a*p)
    change w*m (q:R)=m p at hpq
    rw [map_mul,hw,map_mul,←hpq,mul_assoc]
  obtain ⟨d,hd⟩ := hdiv hz
  obtain ⟨e,he⟩ := hdiv hz'
  obtain ⟨u,v,hu,hv,hf⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hdv : u ∣ B*(e:R) := (show u ∣ a from ⟨v,hf⟩).trans he
  obtain ⟨r,s,hr,hs,hh⟩ := exists_dvd_and_dvd_of_dvd_mul hdv
  have hr' : IsUnit (m r) := (h ((show r ∣ u from ⟨s,hh⟩).trans hu) hr).map m
  have hv' : IsUnit (m v) := isUnit_of_dvd_unit (map_dvd m hv) (IsLocalization.map_units L d)
  have hs' : IsUnit (m s) := isUnit_of_dvd_unit (map_dvd m hs) (IsLocalization.map_units L e)
  have ha : IsUnit (m a) := by rw [hf,hh,map_mul,map_mul];exact (hr'.mul hs').mul hv'
  exact isUnit_of_dvd_unit ⟨_,hab.symm⟩ ha

attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "κ" => algebraMap (Polynomial k) E

theorem stable_map (h : IsRelPrime F G) :
    IsRelPrime (MvPolynomial.map κ F) (MvPolynomial.map κ G) := by
  have hi : Function.Injective (MvPolynomial.map (σ:=Fin 4) κ) :=
    MvPolynomial.map_injective κ (IsFractionRing.injective ..)
  have hn : Function.Injective (algebraMap (Poly k) (Wide E)) := by
    rw [MvPolynomial.algebraMap_def];exact hi
  have hr := stable ((Polynomial k)⁰.map (C (σ:=Fin 4))) hn h
  rwa [MvPolynomial.algebraMap_def] at hr
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer
open scoped Classical nonZeroDivisors
variable {k E : Type} [Field k] [Field E] {F G : Poly k} {w : Rect}
  {ι α : Type} {I : Finset α} {Γ : Finset ι} {site value : α → k}
  {g : ι → Polynomial k}

local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def changeField (e : k →+* E) : Poly k →+* Poly E :=
  MvPolynomial.map (Polynomial.mapRingHom e)
theorem lift_width (e : k →+* E) (F : Poly k) (i : Fin 4) :
    degreeOf i (changeField e F) ≤ degreeOf i F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  apply monomial_le_degreeOf
  by_contra h
  apply mem_support_iff.mp hm
  rw [changeField,coeff_map,notMem_support_iff.mp h,map_zero]

theorem lift_track (e : k →+* E) (y : Polynomial k) (s t : k) (F : Poly k) :
    track (y.map e) (e s) (e t) (changeField e F)=(track y s t F).map e := by
  have hh : (track (y.map e) (e s) (e t)).comp (changeField e) =
      (Polynomial.mapRingHom e).comp (track y s t) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [changeField,track]
    intro i
    fin_cases i <;> simp [changeField,track,Polynomial.derivative_map]
  exact DFunLike.congr_fun hh F

theorem lift_disc (e : k →+* E) (F : Poly k) : disc (changeField e F)=changeField e (disc F) := by
  simp only [disc,changeField,pderiv_map,map_mul,map_pow,map_sub,map_ofNat]

theorem Level.lift (h : Level w F) (e : k →+* E) : Level w (changeField e F) :=
  ⟨h.pos,(lift_width ..).trans h.vel,fun i hi => (lift_width ..).trans (h.rest i hi)⟩

theorem coord_lift (p : Polynomial k →+* E) (g : Polynomial k) :
    (g.map (p.comp pc)).eval (p px)=p g := by
  have hh : (Polynomial.evalRingHom (p px)).comp (Polynomial.mapRingHom (p.comp pc))=p := by
    apply Polynomial.ringHom_ext
    · intro a;simp
    simp
  exact DFunLike.congr_fun hh g

theorem time_lift (p : Polynomial k →+* E) (F : Poly k) :
    atTime (p px) (changeField (p.comp pc) F)=MvPolynomial.map p F := by
  have hh : (atTime (p px)).comp (changeField (p.comp pc))=MvPolynomial.map (σ:=Fin 4) p := by
    apply MvPolynomial.ringHom_ext
    · intro g; simp [atTime,changeField,coord_lift]
    intro i; simp [atTime,changeField]
  exact DFunLike.congr_fun hh F

private theorem time_chart (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    {ξ : k} (hξ : ∀ i∈I,site i≠ξ) :
    Chart Γ (fun z => Polynomial.taylor ξ (g z)) I (fun i => site i-ξ) value := by
  refine ⟨hN,?_,?_,fun i h => sub_ne_zero.mpr (hξ i h),?_,?_⟩
  · intro z hz
    simpa only [Polynomial.taylor_eval_sub] using hA z hz
  · intro i hi j hj e
    exact hs hi hj (sub_left_inj.mp e)
  · intro z hz w hw e
    exact hi hz hw (Polynomial.taylor_injective _ e)
  intro z hz
  rw [Polynomial.natDegree_taylor]
  exact hd z hz

theorem lifted_chart (p : Polynomial k →+* E) (hp : Function.Injective p)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162) :
    Chart Γ (fun z => Polynomial.taylor (p px) ((g z).map (p.comp pc))) I
      (fun i => (p.comp pc) (site i)-p px) (fun i => (p.comp pc) (value i)) := by
  let e := p.comp pc
  apply time_chart hN
  · intro z hz
    refine (hA z hz).trans (card_le_card ?_)
    intro i hi'
    obtain ⟨hu,hv⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨hu,by rw [Polynomial.eval_map_apply,hv]⟩
  · exact e.injective.injOn.comp hs (fun _ _ => Set.mem_univ _)
  · exact (Polynomial.map_injective e e.injective).injOn.comp hi (fun _ _ => Set.mem_univ _)
  · exact fun z hz => (Polynomial.natDegree_map_le ..).trans (hd z hz)
  intro i hi h
  exact Polynomial.X_ne_C _ (hp (show p px=p (pc (site i)) from h.symm))
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] [CharP k 2130706433] {F G : Poly k} {a r u : Rect}
  {ι α : Type} {I : Finset α} {Γ : Finset ι} {site value : α → k}
  {g : ι → Polynomial k} {S T : ι → k}

local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

theorem transfer (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (h : Level a F) (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G)
    (hF : ∀ i, degreeOf i F≤r i) (hG : ∀ i, degreeOf i G≤u i)
    (he : ∀z∈Γ, track (g z) (S z) (T z) F=0)
    (hn : ∀z∈Γ, track (g z) (S z) (T z) (disc F) ≠ 0)
    (he' : ∀z∈Γ, track (g z) (S z) (T z) G=0) :
    Γ.card ≤ 2*(2*194310)^2*mix a r u := by
  let E := FractionRing (Polynomial k)
  let p := algebraMap (Polynomial k) E
  let e := p.comp pc
  have hp : Function.Injective p := IsFractionRing.injective ..
  letI : CharP E 2130706433 := charP_of_injective_ringHom e.injective _
  let ξ := p px
  let y : ι → Polynomial E := fun z => (g z).map e
  let s := e ∘ S
  let t := e ∘ T
  have hev (P : Poly k) (z : ι) : track (y z) (s z) (t z) (changeField e P) =
      (track (g z) (S z) (T z) P).map e := lift_track ..
  have he₁ (z) (hz : z∈Γ) : track (y z) (s z) (t z) (changeField e F) = 0 := by
    rw [hev,he z hz,Polynomial.map_zero]
  have hn₁ (z) (hz : z∈Γ) :
      (track (y z) (s z) (t z) (disc (changeField e F))).eval ξ ≠ 0 := by
    rw [lift_disc,hev,show ξ=p px from rfl]
    exact (coord_lift p _).symm ▸ ((map_ne_zero_iff p hp).mpr (hn z hz))
  have hchart := lifted_chart p hp hN hA hs hi hd
  have hP (P : Poly k) : atTime ξ (changeField e P)=MvPolynomial.map p P := time_lift p P
  have hne {P : Poly k} (h₀ : P≠0) : atTime ξ (changeField e P)≠0 := by
    rw [hP]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective p hp)).mpr h₀
  have hrel : IsRelPrime (atTime ξ (changeField e F)) (atTime ξ (changeField e G)) := by
    rw [hP,hP]
    exact stable_map hr
  exact project a h.pos r u (hne hf) (hne hg) hrel
    (fun i => (time_bound ..).trans ((lift_width ..).trans (hF i)))
    (fun i => (time_bound ..).trans ((lift_width ..).trans (hG i)))
    hchart.hN hchart.hA hchart.overlap hchart.hs hchart.hz hchart.hd hchart.hi
    ((h.lift e).covers he₁ hn₁)
    (fun z hz => by rw [time_value,he₁ z hz,Polynomial.eval_zero])
    (fun z hz => by rw [time_value,hev,he' z hz,Polynomial.map_zero,Polynomial.eval_zero])

def bound (δ D B L : ℕ) := 2*(2*194310)^2*(4*D+3*δ*B+8*δ*L)
def four (δ b L : ℕ) : Rect := ![δ,b,L,L]

theorem narrow_force (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (δ D B L : ℕ) (hδ : 1≤δ) (hf : Prime F)
    (hF : ∀ i, degreeOf i F≤four δ 2 1 i) (hG : ∀ i, degreeOf i G≤four D B L i)
    (he : ∀z∈Γ, track (g z) (S z) (T z) F=0)
    (hn : ∀z∈Γ, track (g z) (S z) (T z) (disc F) ≠ 0)
    (he' : ∀z∈Γ, track (g z) (S z) (T z) G=0)
    (hl : bound δ D B L < Γ.card) : F ∣ G := by
  by_contra h
  have hp : Level (four δ 1 1) F := by
    refine ⟨?_,hF 1,?_⟩
    · intro i
      fin_cases i <;>simp [four,hδ] <;>omega
    intro i hi
    fin_cases i <;>first | exact hF _ | exact False.elim (hi rfl)
  have hg : G≠0 := fun he => h (by rw [he];exact dvd_zero _)
  have hc := transfer hN hA hs hi hd hp hf.ne_zero hg
    (hf.irreducible.isRelPrime_iff_not_dvd.mpr h) hF hG he hn he'
  exact hl.not_ge (hc.trans (le_of_eq (by simp [bound,four,mix];ring)))
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
noncomputable section
namespace Aster71.Plane.Cramer.Circle
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}

open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X


open Aster71.Plane.Cubic.Grid.Arc
def VariableBound {κ : Type} (I : Finset κ) (μ : κ→ℕ) (card H δ : ℕ) (ok : (κ→ℕ) → ℕ → Prop) : Prop :=
  ∀ (D B L a M : ℕ) (n : κ → ℕ), (∀ i∈I,n i≤M) →  δ≤D → 2≤B → 1≤L → B-2≤D-δ → B≤D →
    bound δ D B L < card → ok n a →
    H * cells (D-δ) (B-2) (L-1) +
      132162 * degrees (D-δ) (B-2) (L-1) +
      a * (cells D B L - cells (D-δ) (B-2) (L-1)) +
      (∑ i∈I, toll (D-δ) (B-2) (L-1) (n i-μ i)) ≤
      132162 * degrees D B L + (∑i∈I,toll D B L (n i))

theorem four_bound {F : Poly k} (hF : ∀u∈F.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    ∀i,degreeOf i F≤Aster71.Plane.Cubic.Grid.Arc.four D B L i := by
  intro i
  refine degreeOf_le_iff.mpr fun e he => ?_
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hF e he
  fin_cases i
  · exact (Nat.le_add_right _ _).trans h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem step_bounded [CharP k 2130706433] {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hi : Set.InjOn g ↑Γ)
    (hp : 1≤δ) (hf : Prime F)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=2) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hn : ∀z∈Γ, track (g z) (S z) (T z) (disc F) ≠ 0) : VariableBound I μ Γ.card (altitude 132162 F) δ (fun n a => ∀ z∈Γ, a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i), n i) := by
  intro D B L a M n hm hd hb hl h₁ h₂ hq hit
  have hF := four_bound ((size_iff F δ 2 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩)
  have he := step_charge Γ g S T F δ D B L I site value μ 132162 a M n hm hd hb hl hf.ne_zero
    hδ hV hS hT hμ hs hdeg hit hv (fun G hw hw' =>
      narrow_force hN hA hs hi hdeg δ D B L hp hf hF (four_bound hw) hv hn hw' hq)
  simp only [card_formula D B L h₂,card_formula _ _ (L-1) h₁,weight_formula D B L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D B L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he



end Aster71.Plane.Cramer.Circle
end
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

private theorem coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

def Surface (F : Poly k) : Prop := ∀ i, degreeOf i F ≤ four 171 2 1 i
def Short (A : Four k) : Prop := degreeOf 1 A≤171 ∧ degreeOf 2 A≤1 ∧ degreeOf 3 A≤1
def lead (F : Poly k) : Four k := (velocity k F).leadingCoeff

theorem Surface.factors (h : Surface (F*G)) (hf : F≠0) (hg : G≠0) :
    Surface F ∧ Surface G := by
  constructor <;> intro i <;> have he := h i <;> rw [degreeOf_mul_eq hf hg] at he <;> omega

private theorem short_coeff' (h : Surface F) (n : ℕ) (i : Fin 4) (hi : i≠0) :
    degreeOf i ((velocity k F).coeff n) ≤ if i=1 then 171 else 1 := by
  rw [coeff_formula]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun u hu => ?_
  split
  · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ hi).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    have h₀ : u 0 ≤ 171 := (monomial_le_degreeOf _ hu).trans (h 0)
    have h₂ : u 2 ≤ 1 := (monomial_le_degreeOf _ hu).trans (h 2)
    have h₃ : u 3 ≤ 1 := (monomial_le_degreeOf _ hu).trans (h 3)
    fin_cases i <;> simp [degreeOf_X] at * <;> omega
  simp

theorem Surface.short (h : Surface F) (n : ℕ) : Short ((velocity k F).coeff n) :=
  ⟨short_coeff' h n 1 Dp,short_coeff' h n 2 Dp,short_coeff' h n 3 Dp⟩

theorem Surface.lead_short (h : Surface F) : Short (lead F) := h.short _

theorem lead_ne (hf : F≠0) : lead F≠0 :=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (velocity k).injective).mpr hf)
theorem lead_mul (F G : Poly k) : lead (F*G)=lead F*lead G := by
  simp [lead,Polynomial.leadingCoeff_mul]

theorem veldeg (F : Poly k) : (velocity k F).natDegree=degreeOf 1 F := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_formula]
    exact sum_eq_zero fun u hu => if_neg (ne_of_gt ((monomial_le_degreeOf _ hu).trans_lt hn))
  let P := velocity k F
  have he := Polynomial.as_sum_range_C_mul_X_pow P
  have hh : (velocity k).symm P=F := (velocity k).symm_apply_apply _
  change degreeOf 1 F≤P.natDegree
  rw [←hh,he,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn => ?_)
  rw [map_mul,from_C,map_pow,from_X]
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degree_embed _ 1) (degreeOf_pow_le ..)).trans ?_)
  simpa [degreeOf_X,←he] using (Nat.le_of_lt_succ (mem_range.mp hn))

theorem vel_zero (h : degreeOf 1 F=0) : F=embed k (lead F) := by
  apply (velocity k).injective
  rw [show velocity k (embed k (lead F))=pc (lead F) from forward_embed _]
  have hv := (veldeg F).trans h
  exact (Polynomial.eq_C_of_natDegree_eq_zero hv).trans (by rw [lead,Polynomial.leadingCoeff,hv])

theorem track_zero (h : degreeOf 1 F=0) (q : Polynomial k) (s t : k) :
    track q s t F=applyTo q s t (lead F) := by
  rw [show track q s t F=track q s t (embed k (lead F)) from congrArg _ (vel_zero h)]
  exact eval_embed ..

theorem vel_deriv (F : Poly k) :
    velocity k (pderiv 1 F)=(velocity k F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [velocity_C]
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | mul_X p i h => fin_cases i <;> simp [pderiv_mul,pderiv_X,velocity_X,Polynomial.derivative_mul,h] <;> ring

theorem lead_linear (h : degreeOf 1 F=1) :
    pderiv 1 F=embed k (lead F) := by
  have hv := (veldeg F).trans h
  apply (velocity k).injective
  rw [vel_deriv,show velocity k (embed k (lead F))=pc (lead F) from forward_embed _]
  have he := Polynomial.as_sum_range_C_mul_X_pow (velocity k F)
  rw [hv] at he
  rw [lead,Polynomial.leadingCoeff,hv]
  conv_lhs => rw [he]
  simp [Finset.sum_range_succ,Polynomial.derivative_mul]

theorem lead_quad [CharP k 2130706433] (hf : F≠0) (h : degreeOf 1 F=2) :
    degreeOf 1 (pderiv 1 F)=1 ∧ lead (pderiv 1 F)=2*lead F := by
  have hv := (veldeg F).trans h
  have htwo : (2:k) ≠ 0 := by
    have h' := (CharP.cast_eq_zero_iff k 2130706433 2)
    simpa only [Nat.cast_ofNat,not_iff_not,show ¬2130706433 ∣ 2 by decide] using
      mt h'.mp (show ¬2130706433 ∣ 2 by decide)
  have hn : (2:Four k)≠0 := by simpa only [map_ofNat] using (map_ne_zero_iff (C : k →+* Four k) (C_injective _ _)).mpr htwo
  have hh : ((velocity k (pderiv 1 F)).coeff 1)=2*lead F := by
    rw [vel_deriv,Polynomial.coeff_derivative,lead,Polynomial.leadingCoeff,hv]
    norm_num [mul_comm]
  have hd := part_bound F 1 1
  simp [h] at hd
  have he : (velocity k (pderiv 1 F)).natDegree=1 := by
    apply le_antisymm ((veldeg _).le.trans hd)
    exact Polynomial.le_natDegree_of_ne_zero (hh ▸ mul_ne_zero hn (lead_ne hf))
  exact ⟨(veldeg _).symm.trans he,by rw [lead,Polynomial.leadingCoeff,he,hh]⟩

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

structure Sample (Γ : Finset k) (g : k → Polynomial k)
    (I : Finset α) (site value : α → k) : Prop where
  size : I.card ≤ 262144
  hits : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card
  sites : Set.InjOn site ↑I
  inj : Set.InjOn g ↑Γ
  degrees : ∀ z∈Γ,(g z).natDegree ≤ 132162

theorem Sample.trim (h : Sample Γ g I site value) {Δ : Finset k} (hs : Δ⊆Γ) :
    Sample Δ g I site value :=
  ⟨h.size,fun z hz => h.hits z (hs hz),h.sites,h.inj.mono (fun _ hz => hs hz),
    fun z hz => h.degrees z (hs hz)⟩

theorem Sample.marks (h : Sample Γ g I site value) (z) (hz : z∈Γ) :
    178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card :=
  le_trans (by decide : 178304≤178305) (h.hits z hz)

def Runs (Γ : Finset k) (g : k → Polynomial k) (S T : k → k) (F : Poly k) : Prop :=
  ∀ z∈Γ,track (g z) (S z) (T z) F=0

def Live (Γ : Finset k) (g : k → Polynomial k) (S T : k → k) (F : Poly k) : Prop :=
  ∀ z∈Γ,applyTo (g z) (S z) (T z) (lead F)≠0

def Smooth (Γ : Finset k) (g : k → Polynomial k) (S T : k → k) (F : Poly k) : Prop :=
  ∀ z∈Γ,track (g z) (S z) (T z) (disc F)≠0

theorem Runs.trim (h : Runs Γ g S T F) {Δ : Finset k} (hs : Δ⊆Γ) :
    Runs Δ g S T F := fun z hz => h z (hs hz)
theorem Live.trim (h : Live Γ g S T F) {Δ : Finset k} (hs : Δ⊆Γ) :
    Live Δ g S T F := fun z hz => h z (hs hz)
theorem Smooth.trim (h : Smooth Γ g S T F) {Δ : Finset k} (hs : Δ⊆Γ) :
    Smooth Δ g S T F := fun z hz => h z (hs hz)

theorem Live.factors (h : Live Γ g S T (F*G)) :
    Live Γ g S T F ∧ Live Γ g S T G := by
  constructor <;> intro z hz e <;> apply h z hz <;> simp [lead_mul,e]

theorem Surface.level (h : Surface F) : Level (four 171 1 1) F := by
  refine ⟨?_,h 1,?_⟩
  · intro i
    fin_cases i <;> decide
  intro i hi
  fin_cases i <;> first | exact h _ | exact False.elim (hi rfl)

theorem Surface.part (h : Surface F) : Surface (pderiv 1 F) := by
  intro i
  have := part_bound F i 1
  have := h i
  omega

theorem Runs.regular (h : Runs Γ g S T F) (hd : degreeOf 1 F=1) (hl : Live Γ g S T F) :
    Smooth Γ g S T F := by
  intro z hz
  have h' : track (g z) (S z) (T z) (pderiv 1 F)=applyTo (g z) (S z) (T z) (lead F) := by
    rw [lead_linear hd]; exact eval_embed ..
  simp only [disc,map_sub,map_pow,map_mul,h z hz,mul_zero,zero_mul,sub_zero,h']
  exact pow_ne_zero _ (hl z hz)

theorem degree_dvd (h : F ∣ G) (hg : G≠0) (i : Fin 4) : degreeOf i F≤degreeOf i G := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨hf,hh⟩ := mul_ne_zero_iff.mp hg
  rw [degreeOf_mul_eq hf hh]
  exact Nat.le_add_right _ _

variable [CharP k 2130706433]

theorem singular_bound (h : Sample Γ g I site value) (hf : Prime F) (hs : Surface F)
    (hd : degreeOf 1 F=2) (he : Runs Γ g S T F) (hl : Live Γ g S T F)
    (hz : Runs Γ g S T (pderiv 1 F)) :
    Γ.card≤800000000000000 := by
  obtain ⟨h₁,h₂⟩ := lead_quad hf.ne_zero hd
  have hn : pderiv 1 F≠0 := by intro hz; simp [hz] at h₁
  have ht : (2:Polynomial k)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 2).mp Dp
  have hv : Live Γ g S T (pderiv 1 F) := by
    intro z h
    rw [h₂,map_mul,map_ofNat]
    exact mul_ne_zero ht (hl z h)
  have hr : IsRelPrime F (pderiv 1 F) := by
    apply hf.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hc
    have := degree_dvd hc hn 1
    omega
  have hw : ∀ i,degreeOf i (pderiv 1 F)≤four 171 1 1 i := by
    intro i
    by_cases hi : i=1
    · subst i;exact h₁.le
    exact hs.part.level.rest i hi
  exact le_trans (transfer h.size h.marks h.sites h.inj h.degrees hs.part.level hn hf.ne_zero
    hr.symm hw hs hz (hz.regular h₁ hv) he) Dp

theorem smooth_set (h : Sample Γ g I site value) (hf : Prime F) (hs : Surface F)
    (hd : degreeOf 1 F=2) (he : Runs Γ g S T F) (hl : Live Γ g S T F) :
    ∃ Δ⊆Γ,Γ.card≤Δ.card+800000000000000 ∧ Smooth Δ g S T F := by
  let p := fun z => track (g z) (S z) (T z) (pderiv 1 F)≠0
  have hs₁ := filter_subset p Γ
  have hs₂ := filter_subset (fun z => ¬p z) Γ
  refine ⟨Γ.filter p,hs₁,?_,?_⟩
  · have hb := singular_bound (h.trim hs₂) hf hs hd (he.trim hs₂) (hl.trim hs₂)
      (fun z hz => not_not.mp (mem_filter.mp hz).2)
    exact (card_filter_add_card_filter_not p).symm.le.trans (Nat.add_le_add_left hb _)
  intro z hz
  simp only [disc,map_sub,map_pow,map_mul,he z (hs₁ hz),mul_zero,zero_mul,sub_zero]
  exact pow_ne_zero _ (mem_filter.mp hz).2

end Aster71.Plane.Cubic.Grid.Arc
end
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

private theorem track_ignore {i : Fin 4} {q : Polynomial k} {s t s' t' : k}
    (hi : i=2 ∨ i=3)
    (h : degreeOf i F=0) (hs : i≠2 → s=s') (ht : i≠3 → t=t') :
    track q s t F=track q s' t' F := by
  conv_lhs => rw [F.as_sum,map_sum]
  conv_rhs => rw [F.as_sum,map_sum]
  refine sum_congr rfl fun u hu => ?_
  have hv := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hu).trans h.le)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro j; simp),Fin.prod_univ_four]
  rcases hi with rfl|rfl
  · simp [track,hv,ht Dp]
  simp [track,hv,hs Dp]

variable [CharP k 2130706433]

theorem missing_axis_bound (h : Sample Γ g I site value) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F) (hl : Smooth Γ g S T F) {i : Fin 4} (hi : i=2 ∨ i=3)
    (hz : degreeOf i F=0) : Γ.card ≤ 230000000000000 := by
  let S' := if i=2 then (0:k → k) else S
  let T' := if i=3 then (0:k → k) else T
  have ho : Runs Γ g S' T' F := by
    intro z zΓ
    rw [track_ignore (s':=S z) (t':=T z) hi hz (fun hi => by simp [S',hi]) (fun hi => by simp [T',hi])]
    exact he z zΓ
  have hu : Smooth Γ g S' T' F := by
    have h' : degreeOf i (disc F)=0 := Nat.eq_zero_of_le_zero ((disc_general F i).trans (by simp [hz]))
    intro z zΓ
    rw [track_ignore (s':=S z) (t':=T z) hi h' (fun hi => by simp [S',hi]) (fun hi => by simp [T',hi])]
    exact hl z zΓ
  have hp : Prime («X» i : Poly k) := prime_X
  have hr : IsRelPrime («X» i : Poly k) F := by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hh
    have := degree_dvd hh hf i
    simpa [degreeOf_X,hz] using this
  have hg : Runs Γ g S' T' («X» i) := by
    intro z hz
    rcases hi with rfl|rfl <;> simp [S',T',track]
  have hw : ∀ j,degreeOf j («X» i : Poly k) ≤ (fun j => if j=i then 1 else 0) j := by
    intro j
    simp [degreeOf_X,eq_comm]
  refine le_trans (transfer h.size h.marks h.sites h.inj h.degrees hs.level hf hp.ne_zero
    hr.symm hs hw ho hu hg) ?_
  rcases hi with rfl|rfl <;> decide

theorem full_axes (h : Sample Γ g I site value) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F) (hl : Smooth Γ g S T F) (hc : 230000000000000 < Γ.card) :
    degreeOf 2 F=1 ∧ degreeOf 3 F=1 := by
  have h₀ (i) (hi : i=2 ∨ i=3) : degreeOf i F≠0 := fun e =>
    hc.not_ge (missing_axis_bound h hf hs he hl hi e)
  have h₂ : degreeOf 2 F≤1 := hs 2
  have h₃ : degreeOf 3 F≤1 := hs 3
  exact ⟨by have := h₀ 2 (.inl rfl);omega,by have := h₀ 3 (.inr rfl);omega⟩

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)

theorem StablePair.finish [Infinite k] [CharP k 2130706433]
    {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    (h : StablePair A B) (hcap : Closed k)
    (he : ∀ z∈Γ, Solves (g z) z (σ z) (A,B))
    (hl : 45200000000000000 ≤ Γ.card)
    {α : Type} {I : Finset α} {site value : α → k}
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162) : False := by
  have hr : ∀ z∈Γ,applyTo (g z) z (σ z) B ≠ 0 := fun z hz => (he z hz).1
  obtain ⟨ξ,hξ,hB,_⟩ := Cubic.Grid.Generic.good_point I site (S:=id) (T:=σ)
    hr (one_ne_zero : (1:Form k)≠0)
  obtain ⟨U,V,R,W,hU,hR,⟨A₀,hA₀,ha⟩,⟨B₀,hB₀,hb⟩⟩ := h ξ
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Ω,hΩ,h₂,hw⟩ := physical_prune Λ σ.injective hR.1
  have hle := hΩ.trans hΛ
  have hbig : 45180000000000000 ≤ Ω.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨ht,F,G,hn,hF,hG,hsum⟩ := freeze_exact (Finset.card_pos.mp (show 0<Ω.card by omega))
    (value:=value) (σ:=σ) hN (fun z hz => hA z (hle hz)) hs (hg.mono (fun _ hz => hle hz))
    (fun z hz => hd z (hle hz)) hξ hA₀ hB₀ ha hb (fun z hz => he z (hle hz))
    (fun z hz => hB z (hle hz)) (fun z hz => hu z (hΩ hz)) hw
  obtain ⟨Δ,hΔ,hhigh,P,Q,hq,hcop,hp,hq',he',hr'⟩ := ht.reduce hbig hn hF hG hsum
  have hh := hΔ.trans hle
  exact hcap (Γ:=Δ) (g:=g) (S:=tag U V) (T:=fun z => tag R W (σ z))
    (I:=I) (site:=site) (value:=value) (A:=P) (B:=Q)
      ⟨hhigh,hN,fun z hz => hA z (hh hz),hs,hg.mono (fun _ hz => hh hz),
        fun z hz => hd z (hh hz),hq,hcop,⟨hp.1.trans Dp,hp.2⟩,⟨hq'.1.trans Dp,hq'.2⟩,he',hr'⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)

open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}

theorem Firm.residual_bound [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i∈I, ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣
      tube (site i) (value i) (law A B)) :
    Residual I μ (altitude 132162 (law A B)) δ := by
  have hit (z) (hz : z∈Γ) : 178304 ≤
      (I.filter fun i => (g z).eval (site i)=value i).card :=
    le_trans (by decide : 178304≤178305) (h.hits z hz)
  obtain ⟨hs,ht⟩ := law_axes h.size hit h.sites h.inj h.degrees S T A B h.num.2 h.den.2
    h.num.1 h.den.1 h.equation h.reg h.large
  refine Cramer.residual Γ g S T (law A B) δ I site value μ (law_ne h.live)
    ((law_weight h.num.2 h.den.2 h.live).trans hδ.symm) (law_degree h.num.2 h.den.2 h.live)
    hs ht hμ h.sites h.degrees h.hits (fun z hz => law_eval (h.equation z hz)) ?_
  intro D b L q hq hlim hy hst
  apply Cramer.force h.size hit h.sites h.inj h.degrees S T A B δ h.num.2 h.den.2
    (by omega) (by omega) h.equation h.reg h.live h.reduced D b L q hq hy hst
  rw [mul_assoc 24 δ q]
  have := h.large
  omega

theorem Firm.limit [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    ∃ μ : α → ℕ, 3≤δ ∧ δ≤13 ∧ Residual I μ (altitude 132162 (law A B)) δ ∧
      δ^2*132162+(∑i∈I,(μ i^2-μ i-1)) ≤ (2*δ-1)*altitude 132162 (law A B) ∧
      δ*132162≤altitude 132162 (law A B) ∧
      (∀ i∈I,μ i≤δ+1) ∧
      (∀ i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hr := h.residual_bound (μ:=μ) hδ (fun i _ => (hμ i).2)
  obtain ⟨ha,hb⟩ := contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites
    (fun i _ => (hμ i).1)
  obtain ⟨hh,hn⟩ := resultant_altitude h.live hδ 132162
  have hc : δ^2*132162+(∑i∈I,(μ i^2-μ i-1)) ≤ (2*δ-1)*altitude 132162 (law A B) := by
    rw [add_comm]
    exact (Nat.add_le_add_right ha _).trans hh
  refine ⟨μ,?_,?_,hr,hc,hn,hb,fun i _ => (hμ i).1⟩
  · by_contra! ht
    have hb' : polar k B≠0 := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    have he : (polar k B).natDegree+1≤δ := by rw [polar_natDegree]; omega
    have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
      fun _ hu _ hv e => h.sites hu hv ((incl k).injective e)
    exact small_center (A:=polar k A) (value:=fun i => incl k (value i))
      h.size hr (by omega) he hb' (leading_altitude A h.live 132162) hs
      (fun i _ => center_contact_pow (hμ i).1)
  by_contra! hx
  have h₁ := h.num.1
  have h₂ := h.den.1
  exact residual_exclude h.size hx (by omega) hr hc hn

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def LineBound (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k},
    Sample Γ g I site value → 45000000000000000≤Γ.card → B≠0 → IsRelPrime A B →
    Short A → Short B →
    (∀ z∈Γ,applyTo (g z) (S z) (T z) A=applyTo (g z) (S z) (T z) B*(g z).derivative) →
    (∀ z∈Γ,applyTo (g z) (S z) (T z) B≠0) → False

theorem Short.factor {D A : Four k} (h : Short (D*A)) (hd : D≠0) : Short A := by
  by_cases ha : A=0
  · simp [Short,ha]
  unfold Short at *
  rw [degreeOf_mul_eq hd ha,degreeOf_mul_eq hd ha,degreeOf_mul_eq hd ha] at h
  omega

theorem linear_is_law (hd : degreeOf 1 F=1) :
    F=law (-((velocity k F).coeff 0)) (lead F) := by
  have hv := (veldeg F).trans hd
  apply (velocity k).injective
  rw [law,RingEquiv.apply_symm_apply,lead,Polynomial.leadingCoeff,hv]
  have he := Polynomial.as_sum_range_C_mul_X_pow (velocity k F)
  rw [hv] at he
  simpa [sum_range_succ,add_comm,sub_eq_add_neg] using he

theorem linear_exclude (hb : LineBound k) (h : Sample Γ g I site value)
    (hc : 45000000000000000≤Γ.card) (hf : F≠0) (hs : Surface F)
    (hd : degreeOf 1 F=1) (he : Runs Γ g S T F) (hl : Live Γ g S T F) : False := by
  let A := -((velocity k F).coeff 0)
  have ha : Short A := by simp only [A,Short,degreeOf_neg]; exact hs.short 0
  have he' (z) (hz : z∈Γ) : applyTo (g z) (S z) (T z) A=
      applyTo (g z) (S z) (T z) (lead F)*(g z).derivative := by
    have he₁ := he z hz
    rw [linear_is_law hd,law_eq,track,map_sub,map_mul,eval_embed,eval_X,eval_embed] at he₁
    exact (sub_eq_zero.mp he₁).symm
  have hn := lead_ne hf
  obtain ⟨R,U,D,hcop,hR,hU⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A (lead F) hn
  have hne : D*U≠0 := hU.symm ▸ hn
  have hv (z) (hz : z∈Γ) : applyTo (g z) (S z) (T z) D*
      applyTo (g z) (S z) (T z) U≠0 := by
    rw [←map_mul,hU];exact hl z hz
  have hsR : Short (D*R) := hR.symm ▸ ha
  have hsU : Short (D*U) := hU.symm ▸ hs.lead_short
  refine hb (S:=S) (T:=T) h hc (right_ne_zero_of_mul hne) hcop
    (hsR.factor (left_ne_zero_of_mul hne)) (hsU.factor (left_ne_zero_of_mul hne)) ?_
    (fun z hz => right_ne_zero_of_mul (hv z hz))
  intro z hz
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hv z hz))
  rw [←mul_assoc,←map_mul,←map_mul,hU,hR]
  exact he' z hz

theorem positive_prime (hf : F≠0) (hv : 0 < degreeOf 1 F) :
    ∃ P : Poly k, Prime P ∧ 0 < degreeOf 1 P ∧ P ∣ F := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ f hu =>
    have h := degree_dvd (show f ∣ 1 from hu.dvd) one_ne_zero 1
    simp at h
    omega
  | h₃ f p hl hp ih =>
    by_cases h : 0 < degreeOf 1 p
    · exact ⟨p,hp,h,dvd_mul_right ..⟩
    rw [degreeOf_mul_eq hp.ne_zero hl] at hv
    obtain ⟨P,hP,hd,hdv⟩ := ih hl (by omega)
    exact ⟨P,hP,hd,dvd_mul_of_dvd_right hdv _⟩

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

structure Scene (Γ : Finset k) (g : k → Polynomial k) (S T : k → k)
    (I : Finset α) (site value : α → k) (F : Poly k) : Prop extends Sample Γ g I site value where
  count : 45000000000000000 ≤ Γ.card
  prime : Prime F
  bounds : Surface F
  velocity : degreeOf 1 F=2
  first : degreeOf 2 F=1
  second : degreeOf 3 F=1
  equation : Runs Γ g S T F
  regular : Live Γ g S T F
  smooth : Smooth Γ g S T F

variable [CharP k 2130706433]

private theorem split_exclude (hb : LineBound k) (h : Sample Γ g I site value)
    (hc : 45820000000000000 ≤ Γ.card) (hf : F≠0) (hg : G≠0) (hs : Surface (F*G))
    (hd : degreeOf 1 F=1) (hd' : degreeOf 1 G=1)
    (he : Runs Γ g S T (F*G)) (hl : Live Γ g S T (F*G)) : False := by
  let p := fun z => track (g z) (S z) (T z) F=0
  let Δ := Γ.filter p
  let Ω := Γ.filter (fun z => ¬p z)
  have hΔ : Δ⊆Γ := filter_subset ..
  have hΩ : Ω⊆Γ := filter_subset ..
  have hr : Runs Δ g S T F := fun z hz => (mem_filter.mp hz).2
  have ht : Runs Ω g S T G := by
    intro z hz
    have hv := he z (hΩ hz)
    rw [map_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (mem_filter.mp hz).2
  obtain ⟨hF,hG⟩ := hs.factors hf hg
  obtain ⟨hL,hR⟩ := hl.factors
  by_cases h₁ : 45000000000000000 ≤ Δ.card
  · exact linear_exclude hb (h.trim hΔ) h₁ hf hF hd hr (hL.trim hΔ)
  by_cases h₂ : 45000000000000000 ≤ Ω.card
  · exact linear_exclude hb (h.trim hΩ) h₂ hg hG hd' ht (hR.trim hΩ)
  have hh : Δ.card+Ω.card=Γ.card := card_filter_add_card_filter_not p
  have h₃ := (full_axes (h.trim hΔ) hf hF hr (hr.regular hd (hL.trim hΔ)) (by omega)).1
  have h₄ := (full_axes (h.trim hΩ) hg hG ht (ht.regular hd' (hR.trim hΩ)) (by omega)).1
  have hs' : degreeOf 2 (F*G)≤1 := hs 2
  rw [degreeOf_mul_eq hf hg,h₃,h₄] at hs'
  omega

theorem reduce_scene (hb : LineBound k) (h : Sample Γ g I site value)
    (hc : 45820000000000000 ≤ Γ.card) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F) (hl : Live Γ g S T F) :
    ∃ Δ⊆Γ,∃ P : Poly k, P∣F ∧ Scene Δ g S T I site value P := by
  have hr : 0 < degreeOf 1 F := by
    by_contra! hx
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Γ.card by omega)
    exact hl z hz ((track_zero (Nat.eq_zero_of_le_zero hx) ..).symm.trans (he z hz))
  obtain ⟨P,hP,hv,G,rfl⟩ := positive_prime hf hr
  have hG := right_ne_zero_of_mul hf
  obtain ⟨hsP,hsG⟩ := hs.factors hP.ne_zero hG
  obtain ⟨hlP,hlG⟩ := hl.factors
  have hu : degreeOf 1 (P*G)≤2 := hs 1
  rw [degreeOf_mul_eq hP.ne_zero hG] at hu
  by_cases hx : degreeOf 1 G=0
  · have hpe : Runs Γ g S T P := by
      intro z hz
      have hv := he z hz
      rw [map_mul,track_zero hx] at hv
      exact (mul_eq_zero.mp hv).resolve_right (hlG z hz)
    by_cases h2 : degreeOf 1 P=2
    · obtain ⟨Δ,hΔ,hcΔ,hn⟩ := smooth_set h hP hsP h2 hpe hlP
      obtain ⟨h₁,h₂⟩ := full_axes (h.trim hΔ) hP.ne_zero hsP (hpe.trim hΔ) hn (by omega)
      exact ⟨Δ,hΔ,P,dvd_mul_right ..,h.trim hΔ,by omega,hP,hsP,h2,h₁,h₂,hpe.trim hΔ,hlP.trim hΔ,hn⟩
    exact (linear_exclude hb h (by omega) hP.ne_zero hsP (by omega) hpe hlP).elim
  exact (split_exclude hb h hc hP.ne_zero hG hs (by omega) (by omega) he hl).elim

theorem thin_scene (hb : LineBound k) (h : Sample Γ g I site value)
    (hc : 46920000000000000 ≤ Γ.card) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F)
    (ht : ∀ Δ ⊆ Γ,∀ A : Four k,A≠0 → Short A →
      (∀ z∈Δ,applyTo (g z) (S z) (T z) A=0) → Δ.card≤1100000000000000) :
    ∃ Δ⊆Γ,∃ P : Poly k, P∣F ∧ Scene Δ g S T I site value P := by
  let p := fun z => applyTo (g z) (S z) (T z) (lead F)≠0
  have hΔ := filter_subset p Γ
  have hl : Live (Γ.filter p) g S T F := fun z hz => (mem_filter.mp hz).2
  have hb' := ht _ (filter_subset (fun z => ¬p z) Γ) _ (lead_ne hf) hs.lead_short
    (fun z hz => not_not.mp (mem_filter.mp hz).2)
  have hcnt := card_filter_add_card_filter_not (s:=Γ) p
  obtain ⟨Ω,hΩ,h'⟩ := reduce_scene hb (h.trim hΔ) (by omega) hf hs (he.trim hΔ) hl
  exact ⟨Ω,hΩ.trans hΔ,h'⟩

end Aster71.Plane.Cubic.Grid.Arc
end
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def conic (H : Fin 3 → Four k) : Poly k :=
  ∑ j : Fin 3,embed k (H j) * «X» 1^j.val

theorem conic_ne {H : Fin 3 → Four k} (h : ∃ b,H b≠0) : conic H≠0 := by
  obtain ⟨b,hb⟩ := h
  intro he
  have ht := congrArg (fun G => (velocity k G).coeff b.val) he
  have hv (A : Four k) : velocity k (embed k A)=pc A := forward_embed _
  fin_cases b <;> simp [conic,Fin.sum_univ_three,velocity_X,hv,Polynomial.coeff_C_mul_X_pow] at ht <;>
    contradiction

theorem conic_size {H : Fin 3 → Four k} (h : ∀ b,Short (H b)) : Surface (conic H) := by
  intro i
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun j _ => ?_)
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degree_embed _ i) (degreeOf_pow_le ..)).trans ?_)
  obtain ⟨h₁,h₂,h₃⟩ := h j
  have := j.isLt
  fin_cases i <;> simp [four,degreeOf_X] <;> omega

theorem conic_runs {H : Fin 3 → Four k}
    (h : ∀z∈Γ,∑ j : Fin 3,applyTo (g z) (S z) (T z) (H j)*(g z).derivative^j.val=0) :
    Runs Γ g S T (conic H) := by
  intro z hz
  simpa only [track,conic,map_sum,map_mul,eval_embed,map_pow,eval_X,Matrix.cons_val_one,Matrix.cons_val_zero]
    using h z hz

theorem Scene.total_bounds (h : Scene Γ g S T I site value F) :
    2≤weightedTotalDegree total F ∧ weightedTotalDegree total F≤173 := by
  have h₀ : degreeOf 0 F≤171 := h.bounds 0
  constructor
  · rw [←h.velocity]
    apply degreeOf_le_iff.mpr
    intro e he
    exact (Nat.le_add_left _ _).trans ((total_eq e).ge.trans (le_weightedTotalDegree _ he))
  refine Finset.sup_le fun u hu => ?_
  rw [total_eq]
  exact Nat.add_le_add ((monomial_le_degreeOf _ hu).trans h₀) ((monomial_le_degreeOf _ hu).trans h.velocity.le)

theorem min_altitude (F : Poly k) (N : ℕ) :
    N*weightedTotalDegree total F ≤ altitude N F := by
  by_cases h : F=0
  · simp [h,weightedTotalDegree,altitude]
  obtain ⟨u,hu,h'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr h) (Finsupp.weight total)
  rw [show weightedTotalDegree total F=Finsupp.weight total u from h',total_eq]
  exact (Nat.le_add_left ..).trans (Finset.le_sup
    (f:=fun u => (F.coeff u).natDegree+N*(u 0+u 1)) hu)

theorem Scene.costs [CharP k 2130706433] (h : Scene Γ g S T I site value F) :
    ∃ μ : α → ℕ,
      (∀ i, C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F ∧
        ¬ C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F) ∧
      Circle.VariableBound I μ Γ.card (altitude 132162 F) (weightedTotalDegree total F)
        (fun n a => ∀ z∈Γ,a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i) := by
  obtain ⟨μ,hμ⟩ := tube_powers site value h.prime.ne_zero
  exact ⟨μ,hμ,Circle.step_bounded Γ g S T F _ I site value μ h.size h.marks h.inj
    (le_trans (by decide : 1≤2) h.total_bounds.1) h.prime rfl h.velocity h.first h.second
    (fun i _ => (hμ i).2) h.sites h.degrees h.equation h.smooth⟩

theorem obtain_scene [CharP k 2130706433] {H : Fin 3 → Four k} (hb : LineBound k)
    (h : Sample Γ g I site value) (hc : 46920000000000000 ≤ Γ.card)
    (ht : ∀ Δ ⊆ Γ,∀ A : Four k,A≠0 → Short A →
      (∀ z∈Δ,applyTo (g z) (S z) (T z) A=0) → Δ.card≤1100000000000000)
    (hf : ∃ b,H b≠0) (hs : ∀ b,Short (H b))
    (he : ∀z∈Γ,∑ j : Fin 3,applyTo (g z) (S z) (T z) (H j)*(g z).derivative^j.val=0) :
    ∃ Δ⊆Γ,∃ P : Poly k, P∣conic H ∧ Scene Δ g S T I site value P :=
  thin_scene hb h hc (conic_ne hf) (conic_size hs) (conic_runs he) ht

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

/-- Dimension bound for the sum of two images when a short band of
coefficients determines the first coordinate in the kernel. -/
theorem meet {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {Δ : Finset ι} (hΔ : Δ⊆Γ) (a b : ι → Polynomial k)
    (ha : ∀ u∈U,(fun z : ↥Γ => a z.val * u z)∈W)
    (hb : ∀ v∈V,(fun z : ↥Γ => b z.val * v z)∈W)
    (hn : ∀ z∈Γ,b z ≠ 0)
    (hd : ∀ u∈U,(∀ z : ↥Δ,u ⟨z.val,hΔ z.property⟩=0) → u=0)
    (hp : ∀ u∈U,∀ v∈V,(∀ z : ↥Γ,a z.val*u z=b z.val*v z) →
       ∀ z : ↥Γ, u z≠0 → n≤(u z).natDegree ∧ (u z).natDegree≤R) :
    finrank k U + finrank k V ≤ finrank k W + Δ.card*(R+1-n) := by
  let J : (U × V) →ₗ[k] W :=
    { toFun := fun t => ⟨_, W.sub_mem (ha _ t.1.property) (hb _ t.2.property)⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext z
        change a z.val * (s.1.val z + t.1.val z) - b z.val * (s.2.val z + t.2.val z) =
          (a z.val*s.1.val z-b z.val*s.2.val z)+(a z.val*t.1.val z-b z.val*t.2.val z)
        ring
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext z
        change a z.val * (c • t.1.val z) - b z.val * (c • t.2.val z) =
          c • (a z.val*t.1.val z-b z.val*t.2.val z)
        rw [smul_sub,mul_smul_comm,mul_smul_comm] }
  let T : LinearMap.ker J →ₗ[k] ((↥Δ × Fin (R+1-n)) → k) :=
    { toFun := fun f i => (f.val.1.val ⟨i.1.val,hΔ i.1.property⟩).coeff (n+i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have he (z : ↥Γ) : a z.val*f.val.1.val z=b z.val*f.val.2.val z :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp f.property)) z)
    have hu : f.val.1.val = 0 := by
      apply hd _ f.val.1.property
      intro z
      let z' : ↥Γ := ⟨z.val,hΔ z.property⟩
      change f.val.1.val z' = 0
      by_contra hn₀
      obtain ⟨hl,hr⟩ := hp _ f.val.1.property _ f.val.2.property he z' hn₀
      let i : Fin (R+1-n) := ⟨(f.val.1.val z').natDegree-n,by omega⟩
      have h := congrFun hf (z,i)
      change (f.val.1.val z').coeff (n+((f.val.1.val z').natDegree-n)) = 0 at h
      rw [Nat.add_sub_of_le hl] at h
      exact Polynomial.leadingCoeff_ne_zero.mpr hn₀ h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hu) (Subtype.ext ?_)
    funext z
    apply mul_left_cancel₀ (hn z.val z.property)
    rw [← he,hu,Pi.zero_apply]
    simp
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] at hh
  rw [← Module.finrank_prod,← J.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_le _) hh


end Sieve
end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Data.compare (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {k₀ t : ℕ} (hR : N*D≤R) (hv₀ : N*(D+p)≤r)
    {f : Polynomial k} (hf : ∀ i∈I,f.eval (site i)=value i)
    (hq : R+altitude N (pivot f^p) ≤ t)
    (hq' : r+k₀*I.card≤t)
    (hu : Represents g S T I site value N R D B L (n+k₀) U)
    (hv : Represents g S T I site value N r (D+p) B L (n+p) V)
    (hw : Represents g S T I site value N t (D+p) B L (n+k₀+p) W) :
    finrank k U + finrank k V ≤ finrank k W + gap δ e D B L*(R+1-(k₀*I.card+n*A)) := by
  obtain ⟨Δ,hΔ,hd,_,hh⟩ := h.picked w
  refine le_trans (meet (U:=U) (V:=V) (W:=W) (R:=R) (n:=k₀*I.card+n*A) hΔ
    (fun z => (g z-f)^p) (fun _ => mesh I site k₀) ?_ ?_ (fun _ _ => mesh_ne I site k₀) ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  · intro u hU
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot f^p,hG.raise p hf hq,?_⟩
    intro z
    rw [he]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,he⟩ := (hv _).mp hV
    have ht := hG.shift k₀ hq' hv₀
    rw [add_right_comm] at ht
    refine (hw _).mpr ⟨C (mesh I site k₀)*G,ht,?_⟩
    intro z
    rw [he]
    simp [see]
  · intro u hU hx
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    have hz := hh G hG.1 (fun z hz => (he ⟨z,hΔ hz⟩).symm.trans (hx ⟨z,hz⟩))
    exact funext fun z => (he z).trans (hz _ z.property)
  intro u hU v hV he z hn
  obtain ⟨G,hG,eq⟩ := (hu _).mp hU
  constructor
  · exact hG.read_ge h.inj (S z.val) (T z.val) (g z.val) f hf (hit _ z.property) p
      (eq z) ⟨v z,he z⟩ hn
  rw [eq z]
  exact hG.read_le hR _ _ _ (h.height _ z.property)


end Sieve
end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Data.compute (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F D B L)
    (n R : ℕ) (hr : N*D+altitude N F+I.card*n ≤ R) :
    ∃ U : Space Γ k, Module.Finite k U ∧ Represents g S T I site value N R D B L n U ∧
       finrank k U + N*degrees D B L + I.card*toll D B L n =
        gap δ e D B L*(R+1) + altitude N F*cells (D-δ) (B-e) (L-1) +
        N*degrees (D-δ) (B-e) (L-1) + (∑ i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) := by
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  obtain ⟨V,hV,hv,dv⟩ := sections I site value h.inj D B L N n R (fun _ => n)
    (fun _ _ => le_rfl) (by omega)
  obtain ⟨W,hW,hw,dw⟩ := sections I site value h.inj (D-δ) (B-e) (L-1) N n
    (R-altitude N F) (fun i => n-μ i) (fun _ _ => Nat.sub_le _ _) (by omega)
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  let J : V →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by intro f g;funext z;exact read_add _ _ _ _ _
      map_smul' := by intro c f;funext z;exact read_smul _ _ _ c _ }
  have je (f : V) (z : ↥Γ) : J f z = see g S T (pack f.val) z.val := rfl
  have op (f : V) : Fits I site value N R D B L n (pack f.val) := by
    obtain ⟨h₁,h₂⟩ := (hv _).mp f.property
    exact ⟨pack_support _,(altitude_pack _ _ _ (by omega)).mpr h₁,h₂⟩
  refine ⟨LinearMap.range J,inferInstance,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨pack u.val,op u,je u⟩
    rintro ⟨G,⟨hG,h₀,h₁⟩,he⟩
    let a := fun z : Col D B L => G.coeff (key z)
    have hga : pack a=G := unpack_eq G hG
    have ha : a∈V := by
      apply (hv a).mpr
      rw [← altitude_pack _ N R (by omega),hga]
      exact ⟨h₀,h₁⟩
    refine ⟨⟨a,ha⟩,?_⟩
    funext z
    rw [je,he]
    exact congrArg (fun m => see g S T m z.val) hga
  have hj : finrank k (LinearMap.ker J) ≤ finrank k W := by
    refine sieve_kernel w.d w.b w.l h.ne h.weight h.velocity h.fst h.snd h.upper
      (show N*D+altitude N F≤R by omega) (fun f => (hv f).mp) hw J ?_
    intro f he
    exact hc _ (pack_support _) (fun z hz => (je f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  have hm : finrank k W ≤ finrank k (LinearMap.ker J) := by
    obtain ⟨L₀,inj,prod⟩ := sieve_pack F δ D B L w.d w.b w.l h.ne h.size
    have lin (f : W) : L₀ f.val ∈ V := by
      obtain ⟨h₁,h₂⟩ := (hw _).mp f.property
      apply (hv _).mpr
      rw [← altitude_pack _ N R (by omega),prod]
      constructor
      · have hh := (altitude_pack f.val N (R-altitude N F) (by omega)).mpr h₁
        exact (altitude_product (le_refl (altitude N F)) hh).trans (by omega)
      intro i hi
      rw [map_mul]
      exact dvd_trans (pow_dvd_pow _ (show n≤μ i+(n-μ i) by omega))
        (by rw [pow_add];exact mul_dvd_mul (h.lower i hi) (h₂ i hi))
    let J₀ : W →ₗ[k] V := ((L₀.restrictScalars k).comp W.subtype).codRestrict V lin
    have lk (f : W) : J₀ f∈LinearMap.ker J := by
      apply LinearMap.mem_ker.mpr
      funext z
      rw [je]
      change see g S T (pack (L₀ f.val)) z.val=0
      rw [prod]
      have he := h.zero z.val z.property
      unfold see at *
      rw [map_mul,he,zero_mul]
    have hi : Function.Injective (J₀.codRestrict _ lk) :=
      fun _ _ he => Subtype.ext (inj (congrArg Subtype.val (congrArg Subtype.val he)))
    exact LinearMap.finrank_le_finrank_of_injective hi
  rw [Finset.sum_const,smul_eq_mul] at dv
  simp only [card_formula D B L w.outer,card_formula _ _ (L-1) w.inner,
    weight_formula D B L w.outer,weight_formula _ _ (L-1) w.inner,
    price_formula D B L _ w.outer,price_formula _ _ (L-1) _ w.inner] at dv dw
  change finrank k V + N*degrees D B L + I.card*toll D B L n = cells D B L*(R+1) at dv
  change finrank k W + N*degrees (D-δ) (B-e) (L-1) +
    (∑i∈I,toll (D-δ) (B-e) (L-1) (n-μ i)) =
    cells (D-δ) (B-e) (L-1)*(R-altitude N F+1) at dw
  have hh := LinearMap.finrank_range_add_finrank_ker J
  rw [le_antisymm hj hm] at hh
  have gg := (h.picked w).choose_spec.2.2.1
  have hp := Nat.sub_add_cancel gg
  have cq := congrArg (fun a => a*(R+1)) hp
  have cw := congrArg (fun a => cells (D-δ) (B-e) (L-1)*a)
    (show R-altitude N F+1+altitude N F=R+1 by omega)
  unfold gap
  rw [add_mul] at cq
  rw [mul_add _ _ (altitude N F),mul_comm _ (altitude N F)] at cw
  omega


end Sieve
end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

private theorem sieve_numbers {x y z g f R r m b p₀ a c d e t i j h u s : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (ht : x+y ≤ z+g*(R+1-(m+b))) :
    c+d+(m+b)*g+s+(j+h) ≤ a+i+m*f+e+p₀ := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

theorem Data.sieve (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (n k₀ : ℕ) :
    altitude N F*cells (D-δ) (B-e) (L-1) + N*degrees (D-δ) (B-e) (L-1) +
    (k₀*I.card+n*A)*gap δ e D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-1) (n+p-μ i))) ≤
    N*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ e (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n+k₀+p-μ i)) := by
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*D+altitude N F+I.card*(n+k₀)+(k₀*I.card+n*A)
  let r := R+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(n+p)
  have hr : N*D+altitude N F+I.card*(n+k₀) ≤ R := by unfold R;omega
  have ht : N*(D+p)+altitude N F+I.card*(n+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(n+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm n k₀,Nat.mul_add I.card (n+p),mul_comm k₀]
    omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down _ _ hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc _ _ ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc _ _ hu
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  have gg := h.compare w hit (by omega : N*D≤R) (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl u v z
  rw [Finset.sum_add_distrib]
  rw [add_assoc (gap _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  exact sieve_numbers (by unfold R;omega : k₀*I.card+n*A≤R) du dv dw gg


end Sieve
end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}
def rebate (δ D B L n k p u : ℕ) :=
  (k*gap δ 1 (D+p) B L + toll D B L (n+k) + toll (D+p) B L (n+p)
      + toll (D+p-δ) (B-1) (L-1) (n+k+p-u)) -
    (k*gap δ 1 D B L + toll (D+p) B L (n+k+p)
      + (toll (D-δ) (B-1) (L-1) (n+k-u) + toll (D+p-δ) (B-1) (L-1) (n+p-u)))

def PoleFee (δ D B L n k p : ℕ) :=
  let fee := (Finset.univ : Finset (Fin 15)).sup fun u => rebate δ D B L n k p u.val
  132162*degrees D B L + 262144*fee <
    δ*132162*cells (D-δ) (B-1) (L-1) + 132162*degrees (D-δ) (B-1) (L-1) +
    n*178305*gap δ 1 D B L

instance (δ D B L n k p : ℕ) : Decidable (PoleFee δ D B L n k p) := by unfold PoleFee; infer_instance


private def check (δ : ℕ) : Bool :=
  decide (PoleFee δ 185 155 3640 89 360 360)
theorem easy {δ : ℕ} (hl : 9≤δ) (hu : δ≤13) :
    PoleFee δ 185 155 3640 89 360 360 := by
  have chk : ∀ i : Fin 5, check (i.val+9)=true := by decide +kernel
  have hv := chk ⟨δ-9,by omega⟩
  rw [show (⟨δ-9,by omega⟩:Fin 5).val+9=δ by simp;omega] at hv
  exact of_decide_eq_true hv

private theorem rebate_exclude {H C R k n U V W «X» «Y» D δ E : ℕ} {p q : κ → ℕ}
    (hcard : I.card≤262144) (hH : δ*132162 ≤ H)
    (h₀ : H*C + R + (k*I.card+n*178305)*U + I.card*V + (∑ i∈I,p i) ≤
      W + I.card*«X» + k*I.card*«Y» + I.card*D + (∑ i∈I,q i))
    (h₁ : ∀ i∈I,k*«Y»+«X»+D+q i-(k*U+V+p i) ≤ E)
    (h₂ : W+262144*E < δ*132162*C + R+n*178305*U) : False := by
  have h₃ : (∑i∈I,(k*«Y»+«X»+D+q i)) ≤ ∑i∈I,(k*U+V+p i+E) :=
    sum_le_sum (fun i hi => by have := h₁ i hi;omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h₃
  rw [add_mul,show k*I.card*U=I.card*(k*U) by ring,
    show k*I.card*«Y»=I.card*(k*«Y») by ring] at h₀
  have h₄ := Nat.mul_le_mul_right C hH
  have h₅ := Nat.mul_le_mul_right E hcard
  omega

private theorem rebate_le (r : ℕ → ℕ) (u : ℕ) (hu : u≤14) :
    r u ≤
      (Finset.univ : Finset (Fin 15)).sup fun v => r v.val :=
  Finset.le_sup (f:=fun v : Fin 15 => r v.val)
    (mem_univ (⟨u,Nat.lt_succ_of_le hu⟩ : Fin 15))

theorem PoleFee.exclude {δ D B L n k₀ p H : ℕ} (h : PoleFee δ D B L n k₀ p)
    (hsize : I.card≤262144) (hH : δ*132162 ≤ H)
    (hμ : ∀ i∈I, μ i≤14)
    (hc : H*cells (D-δ) (B-1) (L-1) + 132162*degrees (D-δ) (B-1) (L-1) +
    (k₀*I.card+n*178305)*gap δ 1 D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-1) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-1) (L-1) (n+p-μ i))) ≤
    132162*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ 1 (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-1) (L-1) (n+k₀+p-μ i))) : False := by
  unfold PoleFee at h
  refine rebate_exclude (I:=I) (k:=k₀) (n:=n)
    (H:=H) (δ:=δ) (C:=cells (D-δ) (B-1) (L-1))
    (R:=132162*degrees (D-δ) (B-1) (L-1)) (U:=gap δ 1 D B L)
    (V:=toll (D+p) B L (n+k₀+p)) (W:=132162*degrees D B L)
    («X»:=toll D B L (n+k₀)) («Y»:=gap δ 1 (D+p) B L)
    (D:=toll (D+p) B L (n+p))
    (p:=fun i => toll (D-δ) (B-1) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-1) (L-1) (n+p-μ i))
    (q:=fun i => toll (D+p-δ) (B-1) (L-1) (n+k₀+p-μ i))
    (E:=(Finset.univ : Finset (Fin 15)).sup fun u => rebate δ D B L n k₀ p u.val)
    hsize hH hc ?_ h
  intro i hi
  exact rebate_le (rebate δ D B L n k₀ p) (μ i) (hμ i hi)



end Sieve
end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical

variable {K : Type} [Field K] {B A : K[X][X]} {j m : ℕ}

private theorem step_fee_at {m b : ℕ} {P Q : K[X][X]} (hq : Koala29.Contact.Syl.ordinary Q (m-1))
    (hp : 0<m → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (m-1+2)) :
    «X»^(first_fee b m) ∣ Q.coeff b := by
  unfold first_fee
  split
  · simp
  rename_i h
  by_cases ht : 1≤m-1-b
  · rw [max_eq_right ht]
    exact hq b
  rw [max_eq_left (by omega),pow_one]
  have he := hp (by omega) (b+1)
  rw [coeff_sub,coeff_C_mul,coeff_X_mul] at he
  have hm : («X» : K[X]) ∣ «X»*(P.coeff (b+1)) - Q.coeff b :=
    (dvd_pow_self _ (by omega : m-1+2-(b+1) ≠ 0)).trans he
  simpa using dvd_sub (dvd_mul_right «X» (P.coeff (b+1))) hm

private theorem step_fee_moved (α r : K) (m : ℕ) (h : Koala29.Contact.Syl.ordinary (moved α r B) (m-1))
    (hh : 0<m → Koala29.Contact.Syl.ordinary (C «X» * moved α r A - «X» * moved α r B) (m-1+2)) :
    («X»-C α)^(first_fee B.natDegree m) ∣ B.leadingCoeff := by
  have he := step_fee_at (b:=B.natDegree) h hh
  have hd : (moved α r B).coeff B.natDegree = taylor α B.leadingCoeff := by
    have hd : (B.map (taylorAlgHom α).toRingHom).natDegree = B.natDegree :=
      natDegree_map_eq_of_injective (f:=(taylorAlgHom α).toRingHom) (taylor_injective α) B
    rw [moved_def,← hd,coeff_taylor_natDegree,leadingCoeff,hd,coeff_map]
    rfl
  rw [hd] at he
  obtain ⟨p,hp⟩ := he
  refine ⟨taylor (-α) p,?_⟩
  have hz := congrArg (taylor (-α)) hp
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,sub_eq_add_neg] using hz

theorem shift_coeff (h : B.natDegree = j+1) (p : K[X]) :
    (taylor p B).coeff j = B.coeff j + (↑(j+1 : ℕ) : K[X])*B.coeff (j+1)*p := by
  have he : hasseDeriv j B = C (B.coeff j) + C ((↑(j+1 : ℕ) : K[X])*B.coeff (j+1))*«X» := by
    apply Polynomial.ext;intro i
    rw [hasseDeriv_coeff,coeff_add]
    match i with
    | 0 => simp
    | 1 => rw [Nat.add_comm 1,Nat.choose_succ_self_right]; simp
    | i+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (p:=B) (by omega : B.natDegree < i+2+j)]
      rw [coeff_C_mul,coeff_X,coeff_C];simp
  rw [taylor_coeff,he,eval_add,eval_mul,eval_C,eval_C,eval_X]

def sight (B : K[X][X]) (j : ℕ) (p : K[X]) : K[X] :=
  B.coeff j + (↑(j+1 : ℕ) : K[X])*B.coeff (j+1)*p

theorem sight_inj (hb : B.natDegree=j+1) (hc : (↑(j+1:ℕ):K)≠0) :
    Function.Injective (sight B j) := by
  have hc' : (↑(j+1:ℕ) : K[X])≠0 := by
    simpa using (map_ne_zero_iff C (C_injective (R:=K))).mpr hc
  have hx : B.coeff (j+1) ≠ 0 := by
    rw [←hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hb)
  intro p q hp
  exact mul_left_cancel₀ (mul_ne_zero hc' hx) (add_left_cancel hp)

theorem shift_dvd {Q : K[X]} {a : K} {e : ℕ} (h : «X»^e ∣ taylor a Q) :
    («X»-C a)^e ∣ Q := by
  obtain ⟨p,hp⟩ := h
  refine ⟨taylor (-a) p,?_⟩
  have hz := congrArg (taylor (-a)) hp
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,sub_eq_add_neg] using hz

theorem first_mono (j m : ℕ) :
    first_fee (j+1) m ≤ first_fee j m ∧ first_fee j m ≤ first_fee (j+1) m+1 := by
  unfold first_fee
  split_ifs <;> omega

theorem sight_fee (a r : K) (g : K[X]) (hb : B.natDegree=j+1)
    (hc : Koala29.Contact.Syl.ordinary (moved a r B) (m-1))
    (hs : 0<m → Koala29.Contact.Syl.ordinary (C «X» * moved a r A - «X» * moved a r B) (m-1+2)) :
    («X»-C a)^(if g.eval a=r then first_fee j m else first_fee (j+1) m) ∣ sight B j g := by
  have he : («X»-C a)^(first_fee j m) ∣ sight B j (C r) := by
    apply shift_dvd
    have hz := step_fee_at (b:=j) hc hs
    rw [moved_def,shift_coeff (j:=j) (by
      rw [natDegree_map_eq_of_injective (taylor_injective a),hb]),coeff_map,coeff_map] at hz
    unfold sight
    rw [map_add,taylor_mul,taylor_mul,taylor_C]
    have hnat : taylor a (j : K[X])=↑j := map_natCast (taylorAlgHom a) j
    simpa [hnat] using hz
  have hd : («X»-C a)^(first_fee (j+1) m) ∣ B.coeff (j+1) := by
    have he := step_fee_moved a r m hc hs
    rwa [leadingCoeff,hb] at he
  have hle := first_mono j m
  rw [show sight B j g = sight B j (C r) +
        («X»-C a)^0*((↑(j+1:ℕ):K[X]) * (B.coeff (j+1)*(g-C r))) by unfold sight; ring]
  rw [pow_zero,one_mul]
  split
  · rename_i hg
    have hh : «X»-C a ∣ g-C r := by rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,hg,sub_self]
    exact dvd_add he (dvd_mul_of_dvd_right ((pow_dvd_pow _ hle.2).trans
      (by rw [pow_succ];exact mul_dvd_mul hd hh)) _)
  · exact dvd_add ((pow_dvd_pow _ hle.1).trans he)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)


theorem sight_total {ι : Type} {I : Finset ι} (site val : ι → K) (μ : ι → ℕ)
    (g : K[X]) (hb : B.natDegree=j+1) (hs : Set.InjOn site ↑I)
    (hc : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (val i) B) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary
        (C «X» * moved (site i) (val i) A - «X» * moved (site i) (val i) B)
        (μ i-1+2))) (h : sight B j g ≠ 0) :
    (∑ i∈I, first_fee (j+1) (μ i)) +
      (∑ i∈I.filter (fun i => g.eval (site i)=val i),
        (first_fee j (μ i)-first_fee (j+1) (μ i))) ≤ (sight B j g).natDegree := by
  let e (i : ι) := if g.eval (site i)=val i then first_fee j (μ i) else first_fee (j+1) (μ i)
  have hx : (∏ i∈I,(«X»-C (site i))^(e i)) ∣ sight B j g := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi =>
      sight_fee (site i) (val i) g hb (hc i hi).1 (hc i hi).2
    intro i hi l hl hn
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K))
      (show site i ≠ site l from fun eq => hn (hs hi hl eq))
    exact hu.pow
  have ht := natDegree_le_of_dvd hx h
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at ht
  rw [sum_filter,←sum_add_distrib]
  apply le_trans _ ht
  refine sum_le_sum fun i _ => ?_
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have := first_mono j (μ i)
  unfold e
  split <;> omega

end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}

open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {κ ι : Type}
private theorem step_lower (J : Finset κ) (site : κ → k)
    (hs : Set.InjOn site ↑J) (n : κ → ℕ) {P : Polynomial k} (hP : P ≠ 0)
    (h : ∀ i ∈ J, (px-pc (site i))^(n i) ∣ P) : (∑ i∈J,n i) ≤ P.natDegree := by
  have hv : (∏ i ∈ J, (px-pc (site i))^(n i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow,Nat.mul_comm] using hh

/-- Retain only the coefficients from degree m up. Any nonzero polynomial
in a coordinate of the given subspace has a nonzero leading coefficient there. -/
private theorem step_band {Δ : Finset ι} (U : Submodule k (↥Δ → Polynomial k))
    (R m : ℕ) (h : ∀ f ∈ U, ∀ z, f z ≠ 0 → m ≤ (f z).natDegree ∧ (f z).natDegree ≤ R) :
    finrank k U ≤ Δ.card*(R+1-m) := by
  let T : U →ₗ[k] ((↥Δ × Fin (R+1-m)) → k) :=
    { toFun := fun f i => (f.val i.1).coeff (m + i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    funext z
    change f.val z = 0
    by_contra hn
    obtain ⟨hl,hu⟩ := h f.val f.property z hn
    let i : Fin (R+1-m) := ⟨(f.val z).natDegree-m,by omega⟩
    have he := congrFun hf (z,i)
    change (f.val z).coeff (m+((f.val z).natDegree-m)) = 0 at he
    rw [Nat.add_sub_of_le hl] at he
    exact Polynomial.leadingCoeff_ne_zero.mpr hn he
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem step_image (Δ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L N A R : ℕ) (n : κ → ℕ) (hs : Set.InjOn site ↑I)
    (hdeg : ∀ z∈Δ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Δ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (ha : A ≤ R) (U : Submodule k (Col D B L→Polynomial k)) [Module.Finite k U]
    (hu : ∀ f∈U, (∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) ∧
      ∀ i∈I, C (px-pc (site i)) ^ (n i) ∣ tube (site i) (value i) (pack f)) :
    ∃ E : U →ₗ[k] (↥Δ→Polynomial k),
      (∀ f z, E f z = eval ![g z.val,(g z.val).derivative,pc (S z.val),pc (T z.val)] (pack f.val)) ∧
      finrank k (LinearMap.range E) ≤ Δ.card * (R+1-A) := by
  let E : U →ₗ[k] (↥Δ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by
        intro f g
        funext z
        exact read_add _ _ _ _ _
      map_smul' := by
        intro c f
        funext z
        exact read_smul _ _ _ c _ }
  refine ⟨E,fun f z => rfl,step_band _ _ _ ?_⟩
  rintro _ ⟨f,rfl⟩ z hn
  obtain ⟨hf,hc⟩ := hu f.val f.property
  refine ⟨?_,read_degree _ _ _ _ (hdeg z.val z.property) hf⟩
  refine (hit z.val z.property).trans
    (step_lower _ site (hs.mono (filter_subset _ _)) n hn ?_)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact tube_eval (S z.val) (T z.val) he (hc i hi)


private theorem step_via {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup V] [Module k M] [Module k M'] [Module k V]
    {U : Submodule k M} {U' : Submodule k M'} [Module.Finite k U']
    (E : U →ₗ[k] V) (J : M' →ₗ[k] M)
    (h : ∀ f:U, E f = 0 → ∃ g∈U', J g = f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  let W := J.comp U'.subtype
  let T := U.subtype.comp (LinearMap.ker E).subtype
  have hi : Function.Injective T := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range T ≤ LinearMap.range W := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,e⟩ := h f.val (LinearMap.mem_ker.mp f.property)
    exact ⟨⟨g,hg⟩,e⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans
    ((Submodule.finrank_mono he).trans (LinearMap.finrank_range_le W))

theorem step_kernel {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R : ℕ} {n : κ → ℕ} {F : Poly k}
    (hd:δ≤D) (hb:1≤B) (hl:1≤L) (hf:F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-1) (L-1)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n i-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ 1 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := mul_pack F δ D B L hd hb hl hf hw
  apply step_via E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (divide_size hf hδ hV hS hT hs)
  refine ⟨fun e => G.coeff (key e),?_,?_⟩
  · have hh := hu f.val f.property
    apply (hu' _).mpr
    constructor
    · have hx := (altitude_pack f.val N R (by omega)).mpr hh.1
      rw [hg] at hx
      rw [← altitude_pack,eq]
      · exact divide_height _ _ hf hx
      · exact (Nat.mul_le_mul_left N (Nat.sub_le _ _)).trans (by omega)
    · intro i hi
      rw [eq]
      apply divide_tube _ _ _ _ (hμ i hi)
      rw [← hg]
      exact hh.2 i hi
  · apply pack_inj
    change pack (H _) = pack f.val
    rw [hH,eq,hg]


end Aster71.Plane.Cramer
end
end
set_option maxHeartbeats 1600000
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}

open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

private theorem step_arith {C K u v W «Z» P Q R H r t : ℕ} (hc : r+K ≤ C)
    (hh : H ≤ R) (ht : t ≤ R)
    (hu : u+W+P=C*(R+1)) (hv : v+«Z»+Q=K*(R-H+1))
    (he : u ≤ r*(R+1-t)+v) :
    H*K+«Z»+t*(C-K)+Q ≤ W+P := by
  have hmul := Nat.mul_le_mul_right (R+1-t) (show r ≤ C-K by omega)
  have h₁ := congrArg (fun x => (C-K)*x) (show R+1-t+t=R+1 by omega)
  have h₂ := congrArg (fun x => K*x) (show R-H+1+H=R+1 by omega)
  have h₃ := congrArg (fun x => x*(R+1)) (show C-K+K=C by omega)
  rw [mul_add _ _ t,mul_comm _ t] at h₁
  rw [mul_add _ _ H,mul_comm _ H] at h₂
  rw [add_mul] at h₃
  omega

theorem step_charge {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ D B L : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (N A M : ℕ) (n : κ → ℕ) (hm : ∀ i∈I,n i≤M) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Γ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) :
    altitude N F * Fintype.card (Col (D-δ) (B-1) (L-1)) +
      N * (∑ e : Col (D-δ) (B-1) (L-1), (e.val.1.1 + e.val.1.2)) +
      A * (Fintype.card (Col D B L)-Fintype.card (Col (D-δ) (B-1) (L-1))) +
      (∑ i∈I,∑ e : Col (D-δ) (B-1) (L-1), (n i-μ i-wt (B-1) e.val)) ≤
      N * (∑ e : Col D B L, (e.val.1.1 + e.val.1.2)) +
      (∑ i∈I, ∑ e : Col D B L, (n i-wt B e.val)) := by
  let R := N*D+altitude N F+I.card*M+A
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left N (Nat.sub_le D δ)
  obtain ⟨U,hU,hu,du⟩ := sections I site value hs D B L N M R n hm (by unfold R; omega)
  obtain ⟨U',hU',hu',du'⟩ := sections I site value hs (D-δ) (B-1) (L-1) N M
    (R-altitude N F) (fun i => n i-μ i)
    (fun i hi => (Nat.sub_le _ _).trans (hm i hi)) (by unfold R; omega)
  letI : Module.Finite k U := hU
  letI : Module.Finite k U' := hU'
  have hw := (size_iff F δ 1 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨Δ,hΔ,hc,hdet⟩ := rows_pick Γ g S T F δ D B L hd hb hl hf hw hv
  obtain ⟨E,hE,himage⟩ := step_image Δ g S T I site value D B L N A R n hs
    (fun z hz => hdeg z (hΔ hz)) (fun z hz => hit z (hΔ hz))
    (by unfold R; omega) U (fun f => (hu f).mp)
  have hker := step_kernel (n:=n) hd hb hl hf hδ hV hS hT hμ (show N*D+altitude N F ≤ R by
    unfold R; omega) (fun f => (hu f).mp) hu' E (by
      intro f he
      apply hvan _ (pack_support _)
      apply hdet
      intro z hz
      exact (hE f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  apply step_arith hc (by unfold R; omega) (by unfold R; omega) du du'
  rw [← LinearMap.finrank_range_add_finrank_ker E]
  exact Nat.add_le_add himage hker

def VariableBound {κ : Type} (I : Finset κ) (μ : κ→ℕ) (H δ : ℕ) (ok : (κ→ℕ) → ℕ → Prop) : Prop :=
  ∀ (D B L q a M : ℕ) (n : κ → ℕ), (∀ i∈I,n i≤M) →  δ≤D → 1≤B → 1≤L → B-1≤D-δ → B≤D →
    0<q → δ*q≤49500 → D+B*δ≤δ*q → L+B≤q → ok n a →
    H * cells (D-δ) (B-1) (L-1) +
      132162 * degrees (D-δ) (B-1) (L-1) +
      a * (cells D B L - cells (D-δ) (B-1) (L-1)) +
      (∑ i∈I, toll (D-δ) (B-1) (L-1) (n i-μ i)) ≤
      132162 * degrees D B L + (∑i∈I,toll D B L (n i))

theorem step_bounded {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ D B L q : ℕ, 0<q → δ*q≤49500 → D+B*δ≤δ*q → L+B≤q →
      ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) : VariableBound I μ (altitude 132162 F) δ (fun n a => ∀ z∈Γ, a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i), n i) := by
  intro D B L q a M n hm hd hb hl h₁ h₂ hq hq' hy hs' hit
  have he := step_charge Γ g S T F δ D B L I site value μ 132162 a M n hm hd hb hl hf
    hδ hV hS hT hμ hs hdeg hit hv (hvan D B L q hq hq' hy hs')
  simp only [card_formula D B L h₂,card_formula _ _ (L-1) h₁,weight_formula D B L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D B L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he


end Aster71.Plane.Cramer
end
end
section
set_option maxRecDepth 16000
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer
open Finset
open scoped Classical

def notch (j n l i : ℕ) := n-l*(first_fee j i - first_fee (j+1) i)

structure StepsQuote (j δ D B L q n l «X» : ℕ) : Prop where
  fit : δ≤D ∧ 1≤B ∧ 1≤L ∧ B-1≤D-δ ∧ B≤D ∧ 0<q ∧ δ*q≤49500 ∧ D+B*δ≤δ*q ∧ L+B≤q
  margin : let K := cells (D-δ) (B-1) (L-1)
           let r := cells D B L - K
           l*r≤K ∧
           132162*degrees D B L + 262144*«X» <
             132162*degrees (D-δ) (B-1) (L-1) + 132162*(j+1)*(l*r) +
             132162*(j+2)*(K-l*r) + n*178305*r
  local_bound : ∀ i : ℕ, i ≤ δ+1 →
     toll D B L (notch j n l i) ≤
       toll (D-δ) (B-1) (L-1) (notch j n l i-i) + first_fee (j+1) i * cells (D-δ) (B-1) (L-1) + «X»

private theorem step_numbers {K r H base m t «X» u v l a J N W W' : ℕ}
    (h0 : m*l + t ≤ a+l*H)
    (h1 : base+u≤H) (h2 : v≤J + u*K + 262144*«X»)
    (h3 : H*K+W'+a*r+J ≤ W+v)
    (hl : l*r≤K)
    (hw : W+262144*«X» < W'+N*(l*r)+base*(K-l*r)+t*r)
    (hm : m=N+u) : False := by
  have h4 : N*(l*r) + u*(l*r) + t*r ≤ a*r + H*(l*r) := by
    rw [hm] at h0
    simpa only [add_mul,mul_assoc,mul_left_comm l H] using Nat.mul_le_mul_right r h0
  have h5 := Nat.mul_le_mul_right (K-l*r) h1
  have he (L : ℕ) : L*(l*r)+L*(K-l*r) = L*K := by rw [←mul_add,Nat.add_sub_of_le hl]
  rw [add_mul] at h5
  have := he H
  have := he u
  omega

theorem StepsQuote.close {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
    {H j δ D B L q n l «X» : ℕ}
    (p : StepsQuote j δ D B L q n l «X») (J : ι → Finset κ)
    (hI : I.card≤262144) (hμ : ∀ i∈I, μ i≤δ+1)
    (hs : VariableBound I μ H δ (fun w a => ∀ z∈Γ, a ≤ ∑ i∈J z, w i))
    (hc : 132162*(j+2) + (∑i∈I,first_fee (j+1) (μ i)) ≤ H)
    (hm : ∀ z∈Γ, 178305≤(J z).card)
    (hu : ∀ z∈Γ, 132162*(j+1) + (∑i∈I,first_fee (j+1) (μ i)) +
        (∑i∈J z, (first_fee j (μ i) - first_fee (j+1) (μ i))) ≤ H) : False := by
  let w (i : κ) := notch j n l (μ i)
  let u := ∑i∈I,first_fee (j+1) (μ i)
  let m := 132162*(j+1)+u
  let a := m*l+n*178305-l*H
  obtain ⟨hd,hb,hl,hw,hbd,hq,hq',hy,ht⟩ := p.fit
  have h : ∀ z∈Γ, a ≤ ∑i∈J z, w i := by
    intro z hz
    have ha := Nat.mul_le_mul_left n (hm z hz)
    have hs := Nat.mul_le_mul_left l (hu z hz)
    rw [mul_add,mul_sum] at hs
    have hp : n*(J z).card ≤ (∑i∈J z,w i) +
        ∑i∈J z,l*(first_fee j (μ i)-first_fee (j+1) (μ i)) := by
      rw [mul_comm,←smul_eq_mul,←sum_const,←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      unfold w notch
      omega
    unfold a m u
    rw [mul_comm _ l]
    omega
  have hpay := hs D B L q a n w (fun i _ => Nat.sub_le _ _) hd hb hl hw hbd hq hq' hy ht h
  have hv := Finset.sum_le_sum (s:=I) fun i hi => p.local_bound (μ i) (hμ i hi)
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,sum_const,smul_eq_mul] at hv
  have hv' := hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right «X» hI) _)
  exact step_numbers (t:=n*178305) (m:=m) (a:=a) (l:=l)
    (by unfold a;omega) hc hv' hpay p.margin.1 p.margin.2 rfl

set_option maxHeartbeats 4000000 in
theorem quote_one : StepsQuote 0 3 422 115 16385 16500 294 54 9629246066200 := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro i hi
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem quote_two : StepsQuote 1 3 482 123 16377 16500 320 47 19141553129920 := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro i hi
    interval_cases i <;> decide +kernel

private theorem ground_change (D B L n m a : ℕ) (hb : B≤D) (ha : n≤m+a) :
    toll D B L n ≤ a*cells D B L + toll D B L m := by
  unfold toll cells
  rw [←card_formula D B L hb,←price_formula D B L n hb,←price_formula D B L m hb,
    mul_comm a,show Fintype.card (Col D B L) * a = ∑ _ : Col D B L, a by simp,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by omega

private theorem ground_floor (D B L n b u : ℕ) (h : B≤D) :
    floor_fee D B L n b ≤ first_fee b u * cells D B L + toll D B L (n-u) := by
  unfold floor_fee first_fee
  split
  · exact (min_le_left ..).trans (ground_change D B L _ _ _ h (by omega))
  · refine (min_le_right ..).trans ?_
    have hm := ground_change D B L (n-(b+2)) (n-u) (u-(b+2)) h (by omega)
    rw [show max 1 (u-1-b)=u-(b+2)+1 by omega,add_mul,one_mul]
    omega

private theorem ground_arg {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H δ b : ℕ}
    (hN : I.card ≤ 262144) (hres : Residual I μ H δ)
    (hcost : (b+1)*132162 + (∑ i∈I, first_fee b (μ i)) ≤ H)
    (D B L n q : ℕ) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hw : B-1≤D-δ)
    (hbd : B≤D) (hq : 0<q) (hq' : δ*q≤49500) (hy : D+B*δ≤δ*q) (ht : L+B≤q)
    (hp : 132162*degrees D B L + 262144*(toll D B L n-floor_fee (D-δ) (B-1) (L-1) n b) <
      (b+1)*132162*cells (D-δ) (B-1) (L-1) +
      132162*degrees (D-δ) (B-1) (L-1) +
      n*178305*(cells D B L-cells (D-δ) (B-1) (L-1))) : False := by
  have hc := hres D B L n q hd hb hl hw hbd hq hq' hy ht
  have hf := Finset.sum_le_sum (s:=I) fun i _ => ground_floor _ _ (L-1) n b (μ i) hw
  rw [sum_const,smul_eq_mul,sum_add_distrib,← Finset.sum_mul] at hf
  have hg := Nat.mul_le_mul_right (cells (D-δ) (B-1) (L-1)) hcost
  rw [add_mul] at hg
  let c := floor_fee (D-δ) (B-1) (L-1) n b
  have he : I.card * toll D B L n ≤ I.card*c+262144*(toll D B L n-c) := by
    calc
      _ ≤ I.card*(c+(toll D B L n-c)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _
  unfold c at he
  omega


theorem ground_three {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H : ℕ}
    (hN : I.card≤262144) (hres : Residual I μ H 3)
    (hc : (0+1)*132162 + (∑ i∈I, first_fee 0 (μ i)) ≤ H) : False := by
  apply ground_arg hN hres hc 376 85 16415 286 16500 <;> decide +kernel

end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}

theorem Firm.variable_bound [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i∈I, ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣
      tube (site i) (value i) (law A B))
    (Δ : Finset k) (hd : Δ ⊆ Γ) (hc : Γ.card ≤ Δ.card+1) :
    VariableBound I μ (altitude 132162 (law A B)) δ (fun w a => ∀ z∈Δ,
        a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i), w i) := by
  have hit (z) (hz : z∈Γ) : 178304 ≤
      (I.filter fun i => (g z).eval (site i)=value i).card :=
    le_trans (by decide : 178304≤178305) (h.hits z hz)
  obtain ⟨hs,ht⟩ := law_axes h.size hit h.sites h.inj h.degrees S T A B h.num.2 h.den.2
    h.num.1 h.den.1 h.equation h.reg h.large
  refine step_bounded Δ g S T (law A B) δ I site value μ (law_ne h.live)
    ((law_weight h.num.2 h.den.2 h.live).trans hδ.symm) (law_degree h.num.2 h.den.2 h.live)
    hs ht hμ h.sites (fun z hz => h.degrees z (hd hz)) (fun z hz => law_eval (h.equation z (hd hz))) ?_
  intro D b L q hq hlim hy hst
  apply Cramer.force h.size (fun z hz => hit z (hd hz)) h.sites
    (h.inj.mono fun _ hz => hd hz) (fun z hz => h.degrees z (hd hz)) S T A B δ h.num.2 h.den.2
    (by omega) (by omega) (fun z hz => h.equation z (hd hz)) (fun z hz => h.reg z (hd hz))
    h.live h.reduced D b L q hq hy hst
  rw [mul_assoc 24 δ q]
  have := h.large
  omega

theorem sight_height (A : Form k) (hB : B≠0) {j : ℕ} (hb : (polar k B).natDegree=j+1)
    (p : (Frozen k)[X]) (hg : p.natDegree≤132162) :
    (sight (polar k B) j p).natDegree + 132162*(j+1) ≤ altitude 132162 (law A B) := by
  have hh := leading_altitude A hB 132162
  rw [leadingCoeff,hb] at hh
  have hx : ((polar k B).coeff j).natDegree + (j+1)*132162 ≤ altitude 132162 (law A B) := by
    by_cases h : (polar k B).coeff j=0
    · rw [h,natDegree_zero];omega
    have he : (velocity k (law A B)).coeff 1=B := by simp [law]
    have hx := polar_height (law A B) 132162 1 j (by rwa [he])
    rwa [he] at hx
  unfold sight
  apply le_trans (Nat.add_le_add_right (natDegree_add_le ..) _)
  have hp := @Polynomial.natDegree_mul_le _ _ ((↑(j+1:ℕ):(Frozen k)[X])*(polar k B).coeff (j+1)) p
  have hl := @Polynomial.natDegree_mul_le _ _ (↑(j+1:ℕ):(Frozen k)[X]) ((polar k B).coeff (j+1))
  rw [natDegree_natCast,zero_add] at hl
  rw [← max_add_add_right]
  refine max_le ?_ ?_
  · rw [mul_comm 132162]; exact hx
  · refine le_trans (Nat.add_le_add_right (hp.trans (Nat.add_le_add hl hg)) _) ?_
    rw [add_assoc,add_comm 132162,← Nat.mul_succ]
    exact hh

open Koala29.Contact.Syl
theorem Firm.steps [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    {j D V L q n l M : ℕ} (p : StepsQuote j δ D V L q n l M)
    (hb : (polar k B).natDegree=j+1)
    (hc : (↑(j+1:ℕ):k)≠0) : False := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have h₀ := fun i (_ : i∈I) => (hμ i).1
  have hn : polar k B≠0 := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  have hsites : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hu _ hv e => h.sites hu hv ((incl k).injective e)
  have hcenter := fun i hi => center_contact_pow (h₀ i hi)
  have lev := fee_bound hn hsites hcenter
  have hlead := leading_altitude A h.live 132162
  rw [hb] at lev hlead
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites h₀).2
  let J := fun z => I.filter (fun i => (g z).eval (site i)=value i)
  let G := fun z => (g z).map (incl k)
  let Δ := Γ.filter fun z => sight (polar k B) j (G z) ≠ 0
  have hd : Δ ⊆ Γ := filter_subset .. 
  have hcnt : Γ.card ≤ Δ.card+1 := by
    have hcc : (Γ.filter fun z => ¬sight (polar k B) j (G z) ≠ 0).card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
      exact h.inj h₁ h₃ (Polynomial.map_injective _ (incl k).injective
        (sight_inj hb (by simpa using (map_ne_zero_iff _ (incl k).injective).mpr hc)
          ((not_not.mp h₂).trans (not_not.mp h₄).symm)))
    have hsum := card_filter_add_card_filter_not (s:=Γ) (fun z => sight (polar k B) j (G z) ≠ 0)
    unfold Δ
    omega
  refine p.close J h.size hu (h.variable_bound hδ (fun i hi => (hμ i).2) Δ hd hcnt)
    (by omega) (fun z hz => h.hits z (hd hz)) ?_
  intro z hz
  have hdg : (G z).natDegree ≤ 132162 := (natDegree_map_le ..).trans (h.degrees z (hd hz))
  have he := sight_total (fun i => incl k (site i)) (fun i => incl k (value i)) μ (G z) hb
    hsites (fun i hi => (hcenter i hi).2) (mem_filter.mp hz).2
  simp only [G,eval_map_apply,(incl k).injective.eq_iff] at he
  have ht := sight_height A h.live hb (G z) hdg
  rw [add_assoc]
  exact (Nat.add_le_add_left he _).trans (by rwa [add_comm] at ht)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ}

theorem Firm.no_three [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : 3=max (degreeOf 1 A) (degreeOf 1 B+1)) : False := by
  have hd : (polar k B).natDegree+1 ≤ 3 := by rw [polar_natDegree]; omega
  have hc : (↑(1+1:ℕ) : k)≠0 := fun he => (by
    have := (CharP.cast_eq_zero_iff k 2130706433 (1+1)).mp he
    exact (by decide : ¬2130706433 ∣ 1+1) this)
  rcases (show (polar k B).natDegree=0 ∨ (polar k B).natDegree=1 ∨
      (polar k B).natDegree=2 by omega) with he|he|he
  · obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
    have hp : polar k B≠0 := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
      fun _ hu _ hv e => h.sites hu hv ((incl k).injective e)
    have hfee := fee_bound (A:=polar k A) (μ:=μ) (value:=fun i => incl k (value i)) hp hs
      (fun i _ => center_contact_pow (hμ i).1)
    have hlead := leading_altitude A h.live 132162
    rw [he] at hfee hlead
    exact ground_three h.size (h.residual_bound (μ:=μ) hδ (fun i _ => (hμ i).2)) (by omega)
  · exact h.steps hδ quote_one he (by simp)
  · exact h.steps hδ quote_two he hc

theorem Firm.range_four [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    4≤δ ∧ δ≤13 := by
  obtain ⟨_,hl,hu,_⟩ := h.limit hδ
  exact ⟨by by_contra hn; exact h.no_three (by omega),hu⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)

open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}

open Cramer.Sieve
theorem Firm.sieve_data [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B)) :
    Data Γ g S T I site value (law A B) δ 1 132162 μ ∧
      ∀ D b L q : ℕ, 0<q → δ*q≤49500 → D+b*δ≤δ*q → L+b≤q → 
        Cuts Γ g S T (law A B) D b L := by
  have hit (z) (hz : z∈Γ) : 178304 ≤
      (I.filter fun i => (g z).eval (site i)=value i).card :=
    le_trans (by decide : 178304≤178305) (h.hits z hz)
  obtain ⟨hs,ht⟩ := law_axes h.size hit h.sites h.inj h.degrees S T A B h.num.2 h.den.2
    h.num.1 h.den.1 h.equation h.reg h.large
  refine ⟨⟨law_ne h.live,
    ((law_weight h.num.2 h.den.2 h.live).trans hδ.symm),law_degree h.num.2 h.den.2 h.live,
    hs,ht,(fun i _ => (hμ i).1),(fun i _ => (hμ i).2),h.sites,h.degrees,
    fun z hz => law_eval (h.equation z hz)⟩,?_⟩
  intro D b L q hq hlim hy hst
  apply Cramer.force h.size hit h.sites h.inj h.degrees S T A B δ h.num.2 h.den.2
    (by omega) (by omega) h.equation h.reg h.live h.reduced D b L q hq hy hst
  rw [mul_assoc 24 δ q]
  have := h.large
  omega


theorem Firm.range_eight [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    4≤δ ∧ δ≤8 := by
  obtain ⟨hl,hu⟩ := h.range_four hδ
  refine ⟨hl,?_⟩
  by_contra! hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  obtain ⟨hh,hc⟩ := h.sieve_data (μ:=μ) hδ hμ
  have hb := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites
    (fun i _ => (hμ i).1)).2
  have w : Room δ 1 185 155 3640 := ⟨by omega, by decide, by decide, by omega, by decide⟩
  exact (Sieve.easy hn hu).exclude (μ:=μ) h.size (resultant_altitude h.live hδ 132162).2
    (fun i hi => (hb i hi).trans (by omega)) (hh.sieve (p:=360) w
      (hc (185+360) 155 3640 3795 Dp (by omega) (by omega) Dp) h.hits 89 360)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1350000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def turn (k : Type) [Field k] : Poly k →+* Poly k :=
  eval₂Hom (Polynomial.eval₂RingHom (C.comp pc) («X» 0)) ![«X» 1,C px,«X» 2,«X» 3]

theorem turn_cycle (P : Poly k) : turn k (turn k (turn k P))=P := by
  have h : (turn k).comp ((turn k).comp (turn k))=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have he : ((turn k).comp ((turn k).comp (turn k))).comp C=C := by
        apply Polynomial.ringHom_ext
        · intro b; simp [turn]
        simp [turn]
      exact DFunLike.congr_fun he a
    intro i;fin_cases i <;> simp [turn]
  exact DFunLike.congr_fun h P

theorem turn_rel (h : IsRelPrime F G) : IsRelPrime (turn k F) (turn k G) := by
  intro x hx hy
  have h₁ := map_dvd ((turn k).comp (turn k)) hx
  have h₂ := map_dvd ((turn k).comp (turn k)) hy
  simp only [RingHom.comp_apply,turn_cycle] at h₁ h₂
  simpa only [turn_cycle] using (h h₁ h₂).map (turn k)

variable {E : Type} [Field E]
def atSpeed (e : k →+* E) (ξ : E) : Poly k →+* Four E :=
  eval₂Hom (Polynomial.eval₂RingHom (C.comp e) («X» 0)) ![«X» 1,C ξ,«X» 2,«X» 3]

theorem speed_embed (e : k →+* E) (ξ : E) (A : Four k) :
    atSpeed e ξ (embed k A)=MvPolynomial.map e A := by
  have h : (atSpeed e ξ).comp (embed k)=MvPolynomial.map e := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [embed,atSpeed]
    intro i;fin_cases i <;> simp [embed,atSpeed]
  exact DFunLike.congr_fun h A

variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "κ" => algebraMap (Polynomial k) E

theorem atSpeed_turn : atSpeed ((κ).comp pc) (κ px)=(MvPolynomial.map κ).comp (turn k) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h : (atSpeed ((κ).comp pc) (κ px)).comp C=((MvPolynomial.map κ).comp (turn k)).comp C := by
      apply Polynomial.ringHom_ext
      · intro b; simp [atSpeed,turn]
      simp [atSpeed,turn]
    exact DFunLike.congr_fun h a
  intro i;fin_cases i <;> simp [atSpeed,turn]

theorem atSpeed_injective : Function.Injective (atSpeed ((κ).comp pc) (κ px)) := by
  rw [atSpeed_turn]
  have hi : Function.Injective (turn k) := by
    intro P Q h
    simpa only [turn_cycle] using congrArg (fun x => turn k (turn k x)) h
  exact (MvPolynomial.map_injective _ (IsFractionRing.injective ..)).comp hi

theorem atSpeed_prime (h : IsRelPrime F G) :
    IsRelPrime (atSpeed ((κ).comp pc) (κ px) F) (atSpeed ((κ).comp pc) (κ px) G) := by
  rw [atSpeed_turn]
  exact stable_map (turn_rel h)

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1350000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {E : Type} [Field E]
def splitLine (e : k →+* E) (ξ : E) (F : Poly k) : Poly E :=
  changeField e (2*F-«X» 1*pderiv 1 F) + C (pc ξ) * changeField e (pderiv 1 F)
def start (e : k →+* E) (ξ : E) (F : Poly k) : Four E :=
  -atSpeed e ξ (2*F-«X» 1*pderiv 1 F)
def finish (e : k →+* E) (ξ : E) (F : Poly k) : Four E :=
  atSpeed e ξ (pderiv 1 F)

theorem lift_embed (e : k →+* E) (A : Four k) :
    changeField e (embed k A)=embed E (MvPolynomial.map e A) := by
  have h : (changeField e).comp (embed k)=(embed E).comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [embed,changeField]
    intro i;fin_cases i <;> simp [embed,changeField]
  exact DFunLike.congr_fun h A

theorem split_law (e : k →+* E) (ξ : E) (hd : degreeOf 1 F=2) :
    splitLine e ξ F=law (start e ξ F) (finish e ξ F) := by
  let A := (velocity k F).coeff 0
  let B := (velocity k F).coeff 1
  let D := (velocity k F).coeff 2
  have hF : F=embed k A+embed k B*«X» 1+embed k D*«X» 1^2 := by
    have h := Polynomial.as_sum_range_C_mul_X_pow (velocity k F)
    rw [veldeg F,hd] at h
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
      pow_one,map_add,map_mul,map_pow,from_C,from_X,RingEquiv.symm_apply_apply] using
        congrArg (velocity k).symm h
  have h₀ (P : Four k) : pderiv 1 (embed k P)=0 :=
    part_static (Nat.eq_zero_of_le_zero (degree_embed P 1))
  have h₁ : pderiv 1 F=embed k B+2*embed k D*«X» 1 := by
    rw [hF]
    simp [pderiv_mul,h₀,pderiv_X,pderiv_pow] <;> ring
  have hs : atSpeed e ξ («X» 1)=C ξ := by simp [atSpeed]
  have hx : changeField e («X» 1)=«X» 1 := by simp [changeField]
  have he : embed E (C ξ)=C (pc ξ) := by simp [embed]
  rw [splitLine,law_eq,start,finish,h₁,hF]
  simp only [map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat,speed_embed,lift_embed,hs,hx,he]
  ring

variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "κ" => algebraMap (Polynomial k) E
local notation "ι" => RingHom.comp κ pc

theorem split_reduced [CharP k 2130706433] (hp : Prime F) (hd : degreeOf 1 F=2) :
    IsRelPrime (start ι (κ px) F) (finish ι (κ px) F) ∧ finish ι (κ px) F≠0 := by
  have h₁ := (lead_quad hp.ne_zero hd).1
  have hu : pderiv 1 F≠0 := by intro h;simp [h] at h₁
  have hr : IsRelPrime F (pderiv 1 F) := by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have := degree_dvd h hu 1
    omega
  have ht : (2:Polynomial k)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 2).mp Dp
  have hi : IsUnit (2:k) := isUnit_iff_ne_zero.mpr (by
    intro h;apply ht;simpa only [map_zero,map_ofNat] using congrArg pc h)
  have h₂ : IsUnit (2:Poly k) := by
    simpa only [RingHom.comp_apply,map_ofNat] using hi.map (C.comp pc : k →+* Poly k)
  have hr' : IsRelPrime (2*F-«X» 1*pderiv 1 F) (pderiv 1 F) := by
    rw [show 2*F-«X» 1*pderiv 1 F=2*F+(pderiv 1 F)*(-«X» 1) by ring]
    exact (h₂.isRelPrime_left.mul_left hr).add_mul_left_left (-«X» 1)
  exact ⟨(atSpeed_prime (E:=E) hr').neg_left,
    (map_ne_zero_iff _ (atSpeed_injective (E:=E))).mpr hu⟩

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1350000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {E : Type} [Field E] {s r : k} {j : ℕ}

theorem tube_chain (s r : k) (F : Poly k) :
    C (px-pc s)*tube s r (pderiv 1 F)=
      C (px-pc s)*pderiv 1 (tube s r F)-pderiv 0 (tube s r F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [tube]
  | add P Q hp hq =>
    simp only [map_add] at *
    linear_combination hp+hq
  | mul_X P i hp =>
    have h₁ : C (px-pc s)*tube s r (pderiv 1 («X» i))=
        C (px-pc s)*pderiv 1 (tube s r («X» i))-pderiv 0 (tube s r («X» i)) := by
      fin_cases i <;> simp [tube,pderiv_X,pderiv_mul,pderiv_pow] <;> ring
    simp only [pderiv_mul,map_add,map_mul]
    linear_combination tube s r («X» i)*hp + tube s r P*h₁

theorem tube_part (h : C (px-pc s)^j ∣ tube s r F) :
    C (px-pc s)^(j-1) ∣ tube s r (pderiv 1 F) := by
  have hh (i : Fin 4) : C (px-pc s)^j ∣ pderiv i (tube s r F) := by
    obtain ⟨P,hP⟩ := h
    refine ⟨pderiv i P,?_⟩
    rw [hP,←map_pow,pderiv_C_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one]
    have hn : (C (px-pc s) : Poly k)≠0 := C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero s)
    apply (mul_dvd_mul_iff_left hn).mp
    rw [←pow_succ',tube_chain]
    exact dvd_sub (dvd_mul_of_dvd_right (hh 1) _) (hh 0)

theorem change_tube (e : k →+* E) (s r : k) (F : Poly k) :
    changeField e (tube s r F)=tube (e s) (e r) (changeField e F) := by
  have h : (changeField e).comp (tube s r)=(tube (e s) (e r)).comp (changeField e) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [tube,changeField]
    intro i;fin_cases i <;> simp [tube,changeField]
  exact DFunLike.congr_fun h F

theorem lift_power (e : k →+* E) (h : C (px-pc s)^j ∣ tube s r F) :
    C (px-pc (e s))^j ∣ tube (e s) (e r) (changeField e F) := by
  rw [←change_tube]
  simpa [changeField] using map_dvd (changeField e) h

theorem split_power (e : k →+* E) (ξ : E) (hd : degreeOf 1 F=2)
    (h : C (px-pc s)^j ∣ tube s r F) :
    C (px-pc (e s))^(j-1) ∣ tube (e s) (e r) (law (start e ξ F) (finish e ξ F)) := by
  rw [←split_law e ξ hd]
  unfold splitLine
  conv_rhs => simp only [map_add,map_mul,map_sub]
  have hp := lift_power e (tube_part h)
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (lift_power e h)) _) (dvd_mul_of_dvd_right hp _))
    (dvd_mul_of_dvd_right hp _)

end Aster71.Plane.Cubic.Grid.Arc
end
end
set_option maxHeartbeats 1350000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {E : Type} [Field E]

theorem term_alt (N : ℕ) {m : Fin 4 →₀ ℕ} (hm : m∈F.support) :
    (F.coeff m).natDegree+N*(m 0+m 1) ≤ altitude N F :=
  Finset.le_sup (f:=fun m => (F.coeff m).natDegree+N*(m 0+m 1)) hm

theorem alt_sum (F G : Poly k) (N : ℕ) :
    altitude N (F+G) ≤ max (altitude N F) (altitude N G) := by
  refine Finset.sup_le fun m hm => ?_
  by_cases hf : F.coeff m=0
  · have hg : m∈G.support := mem_support_iff.mpr (by
      simpa only [MvPolynomial.coeff_add,hf,zero_add] using mem_support_iff.mp hm)
    rw [MvPolynomial.coeff_add,hf,zero_add]
    exact le_max_of_le_right (term_alt N hg)
  by_cases hg : G.coeff m=0
  · rw [MvPolynomial.coeff_add,hg,add_zero]
    exact le_max_of_le_left (term_alt N (mem_support_iff.mpr hf))
  have h₁ := term_alt N (mem_support_iff.mpr hf)
  have h₂ := term_alt N (mem_support_iff.mpr hg)
  rw [MvPolynomial.coeff_add]
  have := Polynomial.natDegree_add_le (F.coeff m) (G.coeff m)
  omega

theorem alt_neg (F : Poly k) (N : ℕ) : altitude N (-F) ≤ altitude N F := by
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.coeff_neg,Polynomial.natDegree_neg]
  exact term_alt N (by simpa using hm)

theorem alt_mul (F G : Poly k) (N : ℕ) :
    altitude N (F*G) ≤ altitude N F + altitude N G := by
  by_cases hf : F=0
  · simp [hf,altitude]
  by_cases hg : G=0
  · simp [hg,altitude]
  exact (altitude_mul hf hg N).le

theorem alt_part (hd : degreeOf 1 F=2) [CharP k 2130706433] (N : ℕ) :
    altitude N (pderiv 1 F)+N ≤ altitude N F := by
  have hf : F≠0 := by intro h;simp [h] at hd
  have hn : pderiv 1 F≠0 := by
    have h := (lead_quad hf hd).1
    intro hz; simp [hz] at h
  obtain ⟨m,hm,hh⟩ := (pderiv 1 F).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun m => ((pderiv 1 F).coeff m).natDegree+N*(m 0+m 1))
  have hv : m + Finsupp.single 1 1 ∈ F.support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have h := term_alt N hv
  have hl : ((pderiv 1 F).coeff m).natDegree ≤ (F.coeff (m + Finsupp.single 1 1)).natDegree := by
    rw [coeff_pderiv]
    exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  simp [Finsupp.single_apply,Nat.mul_add] at h
  rw [altitude,hh,Nat.mul_add]
  omega

theorem alt_lift (e : k →+* E) (N : ℕ) (F : Poly k) :
    altitude N (changeField e F) ≤ altitude N F := by
  refine Finset.sup_le fun m hm => ?_
  have h : m∈F.support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [changeField,coeff_map,notMem_support_iff.mp h,map_zero])
  rw [changeField,coeff_map]
  exact (Nat.add_le_add (Polynomial.natDegree_map_le ..) le_rfl).trans (term_alt N h)

theorem split_altitude [CharP k 2130706433] (e : k →+* E) (ξ : E)
    (hd : degreeOf 1 F=2) (N : ℕ) : altitude N (splitLine e ξ F)≤altitude N F := by
  have h := alt_part hd N
  unfold splitLine
  apply (alt_sum ..).trans
  apply max_le
  · apply (alt_lift ..).trans
    rw [sub_eq_add_neg,two_mul]
    apply (alt_sum ..).trans
    apply max_le ((alt_sum ..).trans (max_self _).le)
    apply (alt_neg ..).trans
    apply (alt_mul ..).trans
    have hx : altitude N («X» 1 : Poly k) = N := by simp [altitude,support_X,coeff_X,Finsupp.single_apply]
    omega
  apply (alt_mul ..).trans
  have hx : altitude N (C (pc ξ) : Poly E) = 0 := by
    by_cases hn : ξ=0
    · simp [hn,altitude]
    simp [altitude,support_C,hn]
  have := alt_lift e N (pderiv 1 F)
  omega

theorem alt_shift (F : Poly k) (N : ℕ) :
    altitude N F ≤ altitude 0 F+N*weightedTotalDegree total F := by
  refine Finset.sup_le fun m hm => ?_
  exact Nat.add_le_add (by simpa using term_alt 0 hm)
    (Nat.mul_le_mul_left N ((total_eq m).ge.trans (le_weightedTotalDegree _ hm)))

theorem split_weight [CharP k 2130706433] (e : k →+* E) (ξ : E)
    (hd : degreeOf 1 F=2) :
    weightedTotalDegree total (splitLine e ξ F) ≤ weightedTotalDegree total F := by
  let N := altitude 0 F+1
  by_contra! h
  have h₁ := (min_altitude (splitLine e ξ F) N).trans
    ((split_altitude e ξ hd N).trans (alt_shift F N))
  have h₂ := Nat.mul_le_mul_left N (show weightedTotalDegree total F+1 ≤
    weightedTotalDegree total (splitLine e ξ F) from h)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  unfold N at *
  omega

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor
open Finset MvPolynomial Free Simple
variable {k ι : Type} [Field k]

/-- The zeroth entry in the denominator table accounts for the rational change of origin. -/
def slot (i m j : ℕ) := if j=i then m else 0
def bill (n : ℕ) := slot 0 (15*n) + full n
def hold (n : ℕ) := slot 0 (15*n) + deferAt n n

theorem price_mono {m n : ℕ} (h : m≤n) : bill m ≤ bill n := by
  unfold bill
  refine add_le_add ?_ (full_mono h)
  intro j
  simp only [slot]
  split <;> omega

theorem price_add (m n : ℕ) : bill m + bill n ≤ bill (m+n) := by
  intro j
  simp only [bill,Pi.add_apply,slot,full]
  have h : m/j+n/j≤(m+n)/j := Nat.div_add_div_le_add_div
  split <;> omega

theorem hold_add {m n q : ℕ} (ha : m<n) (hb : q<n) (h : m+q=n) :
    bill m + bill q ≤ hold n := by
  unfold bill hold
  rw [←deferAt_lt ha,←deferAt_lt hb,add_add_add_comm]
  apply add_le_add
  · intro j
    simp only [slot,Pi.add_apply]
    split <;>omega
  · simpa only [h] using deferAt_add n m q

theorem hold_step {i e n : ℕ} (hi : 0 < i) (he : e≤15) (hn : i≤n) :
    slot 0 e + bill (n-i) ≤ hold n := by
  unfold bill hold
  rw [←add_assoc, ←deferAt_lt (by omega : n-i<n)]
  apply add_le_add
  · intro j
    simp only [slot,Pi.add_apply]
    split <;>omega
  · intro j; unfold deferAt; split; exact le_rfl; exact Nat.div_le_div_right (Nat.sub_le ..)

variable {t : Table ι k} {n : ℕ} {F G : ι → Polynomial k}
theorem single (t : Table ι k) {j n : ℕ} (hj : j∈t.J) (U : PairPoly k)
    (hU : ∀i, degreeOf i U ≤ n) :
    t.Can (slot j n) (fun z => eval (t.x z) U / eval (t.x z) (t.factor j)^n) := by
  refine ⟨U,fun i => ?_,fun z hz => ?_⟩
  · simpa [Table.bill,slot,hj] using hU i
  have h : t.den (slot j n) = t.factor j ^ n := by
    rw [Table.den,Finset.prod_eq_single_of_mem j hj]
    · simp [slot]
    · intro i hi hn
      simp [slot,hn]
  rw [h,map_pow,mul_div_cancel₀ _ (pow_ne_zero _ (t.live z hz j hj))]

def Fit (t : Table ι k) (n : ℕ) (F : ι → Polynomial k) : Prop :=
    ∀ i<n, t.Can (bill i) (fun z => (F z).coeff i)

theorem Fit.mul (hf : Fit t n F) (hg : Fit t n G) :
    Fit t n (fun z => F z * G z) := by
  intro i hi
  simp only [Polynomial.coeff_mul]
  refine Table.can_sum (F:=fun (u : ℕ×ℕ) z => (F z).coeff u.1*(G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  apply ((hf u.1 (by omega)).mul (hg u.2 (by omega))).raise
  rw [←he]
  exact price_add _ _

theorem Fit.sub (hf : Fit t n F) (hg : Fit t n G) :
    Fit t n (fun z => F z - G z) := by
  intro i hi
  apply ((hf i hi).add ((hg i hi).scale (-1))).like
  intro z _
  rw [Polynomial.coeff_sub]
  ring

theorem Fit.const (P : Polynomial k) : Fit t n (fun _ => P) :=
  fun i _ => t.const _ (P.coeff i)

theorem Fit.pow (hf : Fit t n F) (j : ℕ) : Fit t n (fun z => F z ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using (Fit.const (t:=t) (n:=n) 1)
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem Fit.theta (hf : Fit t n F) : Fit t n (fun z => Euler.theta (F z)) := by
  intro i hi
  simpa only [theta_coeff] using (hf i hi).scale (i:k)

theorem Fit.quadratic (hf : Fit t n F) (hg : Fit t n G)
    (hF : ∀z∈t.labels,(F z).coeff 0 = 0) (hG : ∀z∈t.labels,(G z).coeff 0=0) :
    t.Can (hold n) (fun z => (F z * G z).coeff n) := by
  simp only [Polynomial.coeff_mul]
  refine Table.can_sum (F:=fun (u : ℕ×ℕ) z => (F z).coeff u.1*(G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases hl : u.1=0
  · exact (t.zero _).like fun z hz => by rw [hl,hF _ hz,zero_mul]
  by_cases hr : u.2=0
  · exact (t.zero _).like fun z hz => by rw [hr,hG _ hz,mul_zero]
  exact ((hf u.1 (by omega)).mul (hg u.2 (by omega))).raise
    (hold_add (by omega) (by omega) he)

theorem Fit.shift (hf : Fit t n F) {i e : ℕ} (hi : 0 < i) (he : e≤15)
    (h₀ : 0∈t.J) {b : PairPoly k} (hb : ∀j, degreeOf j b ≤ 1) :
    t.Can (hold n) (fun z => (-eval (t.x z) b / eval (t.x z) (t.factor 0))^e *
      (Polynomial.X^i * F z).coeff n) := by
  by_cases h : i≤n
  · have hpow := single t (n:=e) h₀ ((-b)^e) (fun j => (degreeOf_pow_le ..).trans (by
      rw [degreeOf_neg]
      simpa only [mul_one] using Nat.mul_le_mul_left e (hb j)))
    apply ((hpow.mul (hf (n-i) (by omega))).raise (hold_step hi he h)).like
    intro z _
    rw [map_pow,map_neg,div_pow,Polynomial.coeff_X_pow_mul',if_pos h]
  exact (t.zero _).like fun z _ => by rw [Polynomial.coeff_X_pow_mul',if_neg h,mul_zero]

theorem divide {f : ι → k} (hf : t.Can (hold n) f) (hn : 0<n) (hj : n∈t.J)
    {U : PairPoly k} (hU : ∀i, degreeOf i U ≤ 1) :
    t.Can (bill n) (fun z => eval (t.x z) U * f z / eval (t.x z) (t.factor n)) := by
  have h := (single t hj U hU).mul hf
  rw [show slot n 1+hold n=bill n by
    unfold hold bill; rw [split_factor hn]; change slot n 1 + _ = _ + (_ + slot n 1); ac_rfl] at h
  apply h.like
  intro z _
  rw [pow_one,div_mul_eq_mul_div]

theorem total_bill {n : ℕ} (h : n≤132162) :
    ∑j∈range 132163, bill n j ≤ 28*n := by
  have w (j : ℕ) : full n j = (if j=1 then n else 0) + Koala29.Harmonic.weight j n := by
    rcases j with _ | (_ | j) <;> simp [full,Koala29.Harmonic.weight]
  simp only [bill,Pi.add_apply,slot,w,Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp only [Finset.mem_range,show 0<132163 by decide,show 1<132163 by decide,ite_true]
  have hle := Koala29.Harmonic.cost_le h
  change 15*n+(n+Koala29.Harmonic.cost n)≤_
  omega

end Aster71.Plane.QuadTaylor.Euler.Tensor
end
end
section
section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor
open Finset MvPolynomial Free Simple
variable {k : Type} [Field k]

def high (P : Four k) := (bounds P).filter (fun u => 0 < u.1)
theorem high_pos {P : Four k} {u : ℕ × ℕ} (hu : u∈high P) : 0 < u.1 :=
  (mem_filter.mp hu).2

private theorem degree {P : Four k} {m : ℕ} (hd : degreeOf 1 P ≤ m)
    {u : ℕ × ℕ} (hu : u∈bounds P) : u.2≤m := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact (monomial_le_degreeOf 1 hv).trans hd

open Polynomial in
private theorem layer {P : Four k} {m : ℕ}
    (hm : 1≤m) (hd : degreeOf 1 P ≤ m) {a b : PairPoly k}
    (h0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick P 0 j = (if j=m-1 then a else 0)+(if j=m then b else 0))
    (s t : k) (f : Polynomial k) :
    applyTo f s t P =
      (∑ u∈high P, Polynomial.C (MvPolynomial.eval ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P u.1 u.2)) *
        (Polynomial.X^u.1*f^u.2)) +
      (Polynomial.C (MvPolynomial.eval ![s,t] a)*f^(m-1)+Polynomial.C (MvPolynomial.eval ![s,t] b)*f^m) := by
  let z : Finset (ℕ×ℕ) := ({0}:Finset ℕ) ×ˢ range (m+1)
  have h : bounds P ⊆ high P ∪ z := by
    intro u hu
    by_cases hx : 0 < u.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hx⟩)
    exact mem_union_right _ (mem_product.mpr
      ⟨mem_singleton.mpr (by omega),mem_range.mpr (Nat.lt_succ_of_le (degree hd hu))⟩)
  have hs : Disjoint (high P) z := by
    refine disjoint_left.mpr fun u hu hv => ?_
    have hx := high_pos hu
    have hy := mem_singleton.mp (mem_product.mp hv).1
    omega
  rw [collect _ _ _ _ h,sum_union hs]
  congr 1
  simp only [z,sum_product,sum_singleton,pow_zero,one_mul,h0,map_add,add_mul,sum_add_distrib]
  rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega : m-1<m+1)),
      sum_eq_single_of_mem m (mem_range.mpr (by omega : m<m+1))]
  · simp
  · intro i _ hi
    simp [hi]
  · intro i _ hi
    simp [hi]

def upper (P : Four k) (m : ℕ) (s t τ : k) («Z» : Polynomial k) :=
  ∑ u∈high P, Polynomial.C (eval ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P u.1 u.2)) *
    (Polynomial.C (τ^(m-u.2)) * (Polynomial.X^u.1 * «Z»^u.2))

private theorem scale_layer {P : Four k} {m : ℕ}
    (hm : 1≤m) (hd : degreeOf 1 P ≤ m) {a b : PairPoly k}
    (h0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick P 0 j = (if j=m-1 then a else 0)+(if j=m then b else 0))
    (s t τ : k) (f : Polynomial k) :
    Polynomial.C (τ^m) * applyTo f s t P =
      upper P m s t τ (Polynomial.C τ * f) +
      (Polynomial.C (τ * eval ![s,t] a) * (Polynomial.C τ*f)^(m-1) +
        Polynomial.C (eval ![s,t] b) * (Polynomial.C τ*f)^m) := by
  rw [layer hm hd h0,mul_add,Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    have hh := Nat.sub_add_cancel (degree hd (mem_filter.mp hu).1)
    have ht : Polynomial.C (τ^m) = Polynomial.C (τ^(m-u.2)) * (Polynomial.C τ)^u.2 := by
      rw [←map_pow,←map_mul,←pow_add,hh]
    rw [ht,mul_pow]
    ring
  · have ht : Polynomial.C (τ^m) = Polynomial.C τ * (Polynomial.C τ)^(m-1) := by
      rw [←map_pow,←map_mul,←pow_succ',Nat.sub_add_cancel hm]
    rw [mul_pow,mul_pow,map_mul]
    rw [map_pow] at ht ⊢
    nth_rw 1 [ht]
    conv_lhs => skip
    linear_combination (Polynomial.C (eval ![s,t] b) * f^m) * (-ht)

theorem normalize {D N : Four k} {d : ℕ} (hd₂ : 2≤d)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    {a b c : PairPoly k}
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    {s t τ : k} (ht : τ * eval ![s,t] a = -eval ![s,t] b) {f «Z» : Polynomial k}
    (hZ : «Z» = Polynomial.C τ * f) :
    Polynomial.C (τ^d) * (applyTo f s t D * theta f - applyTo f s t N) =
      (upper D (d-1) s t τ «Z» +
        (Polynomial.C (eval ![s,t] c) * «Z»^(d-1) - Polynomial.C (eval ![s,t] b) * «Z»^(d-2))) *
          theta «Z» -
        (upper N d s t τ «Z» + Polynomial.C (eval ![s,t] b)*«Z»^(d-1)*(«Z»-1)) := by
  have hs := scale_layer (m:=d-1) (a:=a) (b:=c) (P:=D) (by omega) (by omega)
    (by simpa only [Nat.sub_sub] using hD0) s t τ f
  have hr := scale_layer (m:=d) (a:=a) (b:=b) (P:=N) (by omega) hN hN0 s t τ f
  rw [←hZ,ht,Nat.sub_sub] at hs
  rw [←hZ,ht] at hr
  have hz : theta «Z» = Polynomial.C τ * theta f := by
    rw [hZ,theta,theta,Polynomial.derivative_C_mul]
    ring
  have hpow : Polynomial.C (τ^d) = Polynomial.C (τ^(d-1)) * Polynomial.C τ := by
    rw [←map_mul,←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [mul_sub,←mul_assoc,hr]
  conv_lhs => lhs; lhs; lhs; rw [hpow]
  rw [show Polynomial.C (τ^(d-1))*Polynomial.C τ*applyTo f s t D*theta f =
        (Polynomial.C (τ^(d-1))*applyTo f s t D)*theta «Z» by rw [hz];ring,hs]
  rw [map_neg,show «Z»^d=«Z»^(d-1)*«Z» by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  ring
end Aster71.Plane.QuadTaylor.Euler.Tensor
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor
open Finset MvPolynomial Free Simple
variable {k ι : Type} [Field k]

def part (n r : ℕ) («Z» W : Polynomial k) := ((«Z»^r-1)*W).coeff n

theorem read_step {n d : ℕ} (hn : 0<n)
    {b c : k} {U V «Z» : Polynomial k}
    (he : ((U + (Polynomial.C c * «Z»^(d-1) - Polynomial.C b * «Z»^(d-2))) * theta «Z» -
        (V + Polynomial.C b*«Z»^(d-1)*(«Z»-1))).coeff n = 0) :
    (((n:k)+1)*b-(n:k)*c) * «Z».coeff n =
      (U * theta «Z»).coeff n - (V * 1).coeff n +
      c * part n (d-1) «Z» (theta «Z») - b * part n (d-2) «Z» (theta «Z») -
      b * part n (d-1) «Z» («Z»-1) := by
  have h (j : ℕ) (F : Polynomial k) :
      («Z»^j * F).coeff n = part n j «Z» F + F.coeff n := by
    rw [part,←Polynomial.coeff_add]
    congr 1
    ring
  rw [add_mul,sub_mul,mul_assoc (Polynomial.C c),
    mul_assoc (Polynomial.C b),mul_assoc (Polynomial.C b)] at he
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,h,theta_coeff,
    Polynomial.coeff_one,if_neg (Nat.ne_of_gt hn)] at he
  rw [mul_one]
  linear_combination -he

variable {t : Table ι k} {n : ℕ} {«Z» W : ι → Polynomial k}
theorem Fit.part (hZ : Fit t n «Z») (hW : Fit t n W)
    (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1) (h₀ : ∀z∈t.labels,(W z).coeff 0=0) (j : ℕ) :
    t.Can (hold n) (fun z => Tensor.part n j («Z» z) (W z)) := by
  refine ((hZ.pow j).sub (Fit.const 1)).quadratic hW ?_ h₀
  intro z hz
  change Polynomial.constantCoeff («Z» z^j-1)=0
  simp only [map_sub,map_pow,map_one,show Polynomial.constantCoeff («Z» z)=1 from h₁ z hz,one_pow,sub_self]

theorem Fit.upper (hZ : Fit t n «Z») (hW : Fit t n W)
    {P : Four k} (hP : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) {m : ℕ} (hm : m≤15)
    (h₀ : 0∈t.J) {b : PairPoly k} (hb : ∀i, degreeOf i b ≤ 1) (hn : 0<n) (hj : n∈t.J) :
    t.Can (bill n) (fun z =>
      (Tensor.upper P m (t.x z 0) (t.x z 1) (-eval (t.x z) b / eval (t.x z) (t.factor 0))
        («Z» z) * W z).coeff n / eval (t.x z) (t.factor n)) := by
  simp only [Tensor.upper,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.sum_div]
  refine Table.can_sum (F:= fun (u : ℕ×ℕ) z =>
    (Polynomial.C (eval ![t.x z 0,t.x z 1] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P u.1 u.2)) *
      (Polynomial.C ((-eval (t.x z) b / eval (t.x z) (t.factor 0))^(m-u.2)) *
        (Polynomial.X^u.1 * («Z» z)^u.2)) * W z).coeff n / eval (t.x z) (t.factor n)) ?_
  intro u hu
  have h := ((hZ.pow u.2).mul hW).shift (high_pos hu) (e:=m-u.2) (by omega) h₀ hb
  apply (divide h hn hj (pick_bound hP u.1 u.2)).like
  intro z _
  have hx : ![t.x z 0,t.x z 1] = t.x z := by funext i; fin_cases i <;> rfl
  rw [hx,mul_assoc,mul_assoc,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]

theorem diff {f g : ι → k} (hf : t.Can (bill n) f) (hg : t.Can (bill n) g) :
    t.Can (bill n) (fun z => f z - g z) := by
  apply (hf.add (hg.scale (-1))).like
  intro z _
  ring

theorem solve_step (hZ : Fit t n «Z») (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1)
    {D N : Four k} {d : ℕ} (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hd₁₅ : d≤15)
    {b c : PairPoly k} (hb : ∀i,degreeOf i b ≤ 1) (hc : ∀i,degreeOf i c ≤ 1)
    (h₀ : 0∈t.J) (hp : 0<n) (hj : n∈t.J)
    (he : ∀z∈t.labels, let s := t.x z 0; let u := t.x z 1
      let τ := -eval (t.x z) b / eval (t.x z) (t.factor 0)
      eval (t.x z) (t.factor n) * («Z» z).coeff n =
        (upper D (d-1) s u τ («Z» z) * theta («Z» z)).coeff n -
          (upper N d s u τ («Z» z) * 1).coeff n +
        eval (t.x z) c * part n (d-1) («Z» z) (theta («Z» z)) -
        eval (t.x z) b * part n (d-2) («Z» z) (theta («Z» z)) -
        eval (t.x z) b * part n (d-1) («Z» z) («Z» z-1)) :
    t.Can (bill n) (fun z => («Z» z).coeff n) := by
  have hD := hZ.upper hZ.theta hd (m:=d-1) (by omega) h₀ hb hp hj
  have hN := hZ.upper (Fit.const 1) hn hd₁₅ h₀ hb hp hj
  have hθ (z : ι) (_ : z∈t.labels) : (theta («Z» z)).coeff 0=0 := by simp [theta_coeff]
  have hq (z : ι) (hz : z∈t.labels) : («Z» z-1).coeff 0=0 := by simp [h₁ z hz]
  have hu := divide (hZ.part hZ.theta h₁ hθ (d-1)) hp hj hc
  have hv := divide (hZ.part hZ.theta h₁ hθ (d-2)) hp hj hb
  have hw := divide (hZ.part (hZ.sub (Fit.const 1)) h₁ hq (d-1)) hp hj hb
  apply (diff (diff ((diff hD hN).add hu) hv) hw).like
  intro z hz
  rw [←sub_div,←add_div,←sub_div,←sub_div]
  exact ((eq_div_iff (t.live z hz n hj)).mpr ((mul_comm ..).trans (he z hz)))

end Aster71.Plane.QuadTaylor.Euler.Tensor
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F G : Wide k} {ι α : Type}
    {I : Finset α} {Γ : Finset ι} {site value : α → k}
    {g : ι → Polynomial k} {ψ : ι → Wide k →ₐ[k] k}


def amplify (a : Rect) (j : ℕ) : Rect := fun i => if i=3 then 1 else a i*j

theorem amplify_pos (a : Rect) (ha : ∀i,0<a i) (j : ℕ) (hj : 1≤j) :
    ∀i,0<amplify a j i := by
  intro i
  unfold amplify
  split
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos (ha i) hj

def stride (k : Type) [Field k] (a : Rect) (ha : ∀i, 0<a i) (j : ℕ) (hj : 1≤j) :
    Filtered k (Wide k) where
  W n := room k (fun i => if i=3 then n/j else a i*n)
  finite n := room_finite _
  mono := by
    intro n m h F hF
    refine mem_room.mpr ((mem_room.mp hF).trans fun i => ?_)
    dsimp only
    split
    · exact Nat.div_le_div_right h
    · exact Nat.mul_le_mul_left _ h
  one := mem_room.mpr fun i => by simp [sizes]
  mul := by
    intro n m F G hF hG
    refine mem_room.mpr fun i => (degreeOf_mul_le ..).trans
      ((Nat.add_le_add (mem_room.mp hF i) (mem_room.mp hG i)).trans ?_)
    split
    · rw [Nat.le_div_iff_mul_le hj, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    · exact (Nat.mul_add ..).ge
  all F := by
    refine ⟨univ.sup (sizes F)*j,1,isUnit_one,?_⟩
    rw [one_mul]
    refine mem_room.mpr fun i => (le_sup (mem_univ i)).trans ?_
    dsimp only
    split
    · rw [Nat.mul_div_cancel _ hj]
    · exact (Nat.le_mul_of_pos_right _ hj).trans (Nat.le_mul_of_pos_left _ (ha i))

theorem stride_at (k : Type) [Field k] (a : Rect) (ha : ∀i, 0<a i) (j : ℕ) (hj : 1≤j) (m : ℕ) :
    (stride k a ha j hj).W (m*j) = room k (fun i => amplify a j i*m) := by
  change room k (fun i => if i=3 then m*j/j else a i*(m*j)) = _
  congr 1
  funext i
  unfold amplify
  split
  · rw [Nat.mul_div_cancel _ hj, one_mul]
  · ring

theorem stride_var (a : Rect) (ha : ∀i, 0<a i) (j : ℕ) (hj : 1≤j) (hj' : j≤132162) (i : Fin 4) :
    «X» i ∈ (stride k a ha j hj).W 194310 := by
  refine mem_room.mpr fun q => ?_
  have h := ha q
  have ht : 1≤194310/j := by rw [Nat.le_div_iff_mul_le hj,one_mul];omega
  dsimp [sizes]
  rw [degreeOf_X]
  split <;> split <;> omega

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F G : Wide k} {ι α : Type}
    {I : Finset α} {Γ : Finset ι} {site value : α → k}
    {g : ι → Polynomial k} {ψ : ι → Wide k →ₐ[k] k}

private theorem sq_limit {A B c : ℕ} (h : ∀n, A*n^2 ≤ B*(n+c)^2) : A≤B := by
  apply cube_limit (c:=c)
  intro n
  rw [show 3=2+1 from rfl,pow_succ n 2,pow_succ (n+c) 2]
  rw [←mul_assoc,←mul_assoc B]
  exact Nat.mul_le_mul (h n) (Nat.le_add_right ..)

private theorem mix_bound_j (a : Rect) (ha : ∀ i, 0<a i) (j : ℕ) (hj : 1≤j) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (C : ℕ) (hl : Lower (stride k a ha j hj) (Ideal.span {F,G}) Γ 2 C) :
    Γ.card*j^2≤C*mix (amplify a j) r t := by
  obtain ⟨c,hc⟩ := hl
  let b := univ.sup (sizes F + sizes G)
  apply sq_limit (c:=b+c+1)
  intro n
  let m := n+b+c
  let v : Rect := fun i => amplify a j i * m
  let w : Rect := fun i => amplify a j i * (m+1)
  have hv : sizes F + sizes G ≤ v := by
    intro i
    apply le_trans (le_sup (mem_univ i) : (sizes F + sizes G) i ≤ b)
    exact le_trans (by unfold m;omega : b ≤ m) (Nat.le_mul_of_pos_left _ (amplify_pos a ha j hj i))
  have hw (i : Fin 4) : v i+1 ≤ w i := by
    unfold v w
    rw [mul_add (amplify a j i) m 1,mul_one]
    exact Nat.add_le_add_left (amplify_pos a ha j hj i) _
  have hwidth : (stride k a ha j hj).width (Ideal.span {F,G}) (m*j) ≤ mix w (sizes F) (sizes G) := by
    have h := width_box hv hr hf hg (stride k a ha j hj) (m*j) (stride_at k a ha j hj m)
    have hh := mix_bound _ _ _ _ hv hw
    omega
  calc
    Γ.card * j ^ 2 * n ^ 2 = Γ.card * (n*j)^2 := by ring
    _ ≤ C * (stride k a ha j hj).width (Ideal.span {F,G}) (n*j+c) := hc (n*j)
    _ ≤ C * (stride k a ha j hj).width (Ideal.span {F,G}) (m*j) := by
      apply Nat.mul_le_mul_left
      apply Filtered.width_mono
      unfold m
      nlinarith
    _ ≤ C * mix w r t := Nat.mul_le_mul_left _ (hwidth.trans (mix_mono hF hG))
    _ = C * mix (amplify a j) r t * (m+1)^2 := by unfold w mix;ring
    _ = _ := by rw [show m+1=n+(b+c+1) by unfold m;omega]

theorem project_j (a : Rect) (ha : ∀ i, 0<a i) (j : ℕ) (hj : 1≤j) (hj' : j≤132162) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (ho : ∀ z∈Γ, ∀ w∈Γ, z ≠ w →
      (I.filter fun i => (g z).eval (site i)=value i ∧ (g w).eval (site i)=value i).card ≤132162)
    (hs : Set.InjOn site ↑I) (hz : ∀i∈I, site i ≠ 0)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162) (hi : Set.InjOn g ↑Γ)
    (hp : Covers (Generic.Budget.fast (stride k a ha j hj)) Γ ψ g)
    (he : ∀ z∈Γ, ψ z F=0) (he' : ∀ z∈Γ, ψ z G=0) :
    Γ.card*j^2≤2*(2*194310)^2*mix (amplify a j) r t :=
  mix_bound_j a ha j hj r t hf hg hr hF hG _
    (pair hN hA ho (hp.inj hd hi) (hp.tests hd I site value hs hz) (stride_var a ha j hj hj') F G he he')

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor.Res
open Finset MvPolynomial Free Simple
variable {k ι : Type} [Field k]

/-- The free coefficient at one order is a third polynomial coordinate. -/
structure Stage (ι k : Type) [Field k] extends Table ι k where
  index : ℕ
  param : ι → k

inductive Stage.Track (t : Stage ι k) (a : ℕ → ℕ) : (ι → k) → Prop where
  | term {f : ι → k} (hf : t.toTable.Can a f) {i : ℕ} (hi : i≤a t.index) :
      t.Track a (fun z => f z * (t.param z)^i)
  | like {f g : ι → k} (hf : t.Track a f) (he : ∀ z∈t.labels,g z=f z) : t.Track a g
  | add {f g : ι → k} (hf : t.Track a f) (hg : t.Track a g) :
      t.Track a (fun z => f z + g z)

namespace Stage
variable {t : Stage ι k} {a b : ℕ → ℕ} {f g : ι → k}

theorem embed (h : t.toTable.Can a f) : t.Track a f :=
  (Track.term h (Nat.zero_le _)).like fun _ _ => by rw [pow_zero,mul_one]

theorem const (t : Stage ι k) (a : ℕ → ℕ) (c : k) :
    t.Track a (fun _ => c) := embed (t.toTable.const a c)

theorem zero (t : Stage ι k) (a : ℕ → ℕ) :
    t.Track a (fun _ => 0) := t.const a 0

theorem Track.raise (h : t.Track a f) (he : a≤b) : t.Track b f := by
  induction h with
  | term h hi => exact Track.term (h.raise he) (hi.trans (he _))
  | like _ hh ih => exact ih.like hh
  | add _ _ ih ig => exact ih.add ig

theorem Track.scale (h : t.Track a f) (c : k) : t.Track a (fun z => f z*c) := by
  induction h with
  | term h hi => exact (Track.term (h.scale c) hi).like fun z _ => by ring
  | like _ hh ih => exact ih.like fun z hz => by rw [hh z hz]
  | add _ _ ih ig => exact (ih.add ig).like fun z _ => by rw [add_mul]

theorem Track.mul (h : t.Track a f) (hg : t.Track b g) :
    t.Track (a+b) (fun z => f z*g z) := by
  induction h with
  | term h hi =>
    induction hg with
    | term g hj =>
      exact (Track.term (h.mul g) (Nat.add_le_add hi hj)).like fun _ _ => by rw [pow_add];ring
    | like _ hh ih => exact ih.like fun z hz => by rw [hh z hz]
    | add _ _ ih ig => exact (ih.add ig).like fun z _ => by rw [mul_add]
  | like _ hh ih => exact ih.like fun z hz => by rw [hh z hz]
  | add _ _ ih ig => exact (ih.add ig).like fun z _ => by rw [add_mul]

theorem track_sum {α : Type} {s : Finset α} {F : α → ι → k}
    (h : ∀ j∈s,t.Track a (F j)) : t.Track a (fun z => ∑ j∈s,F j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem free (t : Stage ι k) (hj : 0<t.index) : t.Track (bill t.index) t.param := by
  have h : 1 ≤ bill t.index t.index := by
    simp only [bill,Pi.add_apply,full,Nat.div_self hj]
    omega
  exact (Track.term (t.toTable.const _ 1) h).like fun z _ => by rw [one_mul,pow_one]

end Stage

theorem single (t : Stage ι k) {j n : ℕ} (hj : j∈t.J) (U : PairPoly k)
    (hU : ∀i, degreeOf i U ≤ n) :
    t.Track (slot j n) (fun z => eval (t.x z) U / eval (t.x z) (t.factor j)^n) :=
  Stage.embed (Tensor.single t.toTable hj U hU)

end Aster71.Plane.QuadTaylor.Euler.Tensor.Res
end
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor.Res
open Finset MvPolynomial Free Simple
open Aster71.Plane.Cubic.Grid.Arc
variable {k ι : Type} [Field k]

def axes : Fin 2 → Fin 4 := ![0,1]
theorem axes_inj : Function.Injective axes := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [axes]
def embed : PairPoly k →ₐ[k] Wide k := rename axes
def point (x : Fin 2 → k) (v : k) : Fin 4 → k := ![x 0,x 1,0,v]

theorem embed_read (x : Fin 2 → k) (v : k) (F : PairPoly k) :
    eval (point x v) (embed F) = eval x F := by
  rw [embed,eval_rename]
  have h : point x v ∘ axes = x := by funext i;fin_cases i <;>rfl
  rw [h]

theorem embed_size {F : PairPoly k} {m : ℕ} (hF : ∀i,degreeOf i F ≤ m) :
    sizes (embed F) ≤ ![m,m,0,0] := by
  intro i
  change degreeOf i (rename axes F) ≤ _
  by_cases hx : degreeOf i (rename axes F)=0
  · omega
  obtain ⟨j,_,rfl⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hx)
  rw [degreeOf_rename_of_injective axes_inj]
  have : ![m,m,0,0] (axes j) = m := by fin_cases j <;>rfl
  rw [this]
  exact hF j

theorem term_size {F : PairPoly k} {m j q : ℕ} (hF : ∀i,degreeOf i F ≤ m) (hj : j≤q) :
    sizes (embed F * «X» 3 ^ j) ≤ ![m,m,0,q] := by
  intro i
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (embed_size hF i)
    (degreeOf_pow_le ..)).trans ?_)
  fin_cases i <;> simp [degreeOf_X] <;> omega

theorem mul_size {P : Wide k} {F : PairPoly k} {m j : ℕ}
    (hP : sizes P ≤ ![m,m,0,j]) (hF : ∀i,degreeOf i F ≤ 1) :
    sizes (embed F * P) ≤ ![m+1,m+1,0,j] := by
  intro i
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (embed_size hF i) (hP i)).trans ?_)
  fin_cases i <;> simp <;> omega

theorem Stage.Track.represent {t : Stage ι k} {a : ℕ → ℕ} {f : ι → k}
    (h : t.Track a f) :
    ∃ P : Wide k, sizes P ≤ ![t.bill a,t.bill a,0,a t.index] ∧
      ∀ z∈t.labels,eval (point (t.x z) (t.param z)) P = eval (t.x z) (t.den a) * f z := by
  induction h with
  | @term f h i hi =>
    obtain ⟨P,hP,hv⟩ := h
    refine ⟨Res.embed P * «X» 3 ^ i,term_size hP hi,fun z hz => ?_⟩
    rw [map_mul,embed_read,map_pow,eval_X,hv z hz,mul_assoc]
    rfl
  | like _ hh ih =>
    obtain ⟨P,hP,hv⟩ := ih
    exact ⟨P,hP,fun z hz => by rw [hh z hz,hv z hz]⟩
  | add _ _ ih ig =>
    obtain ⟨P,hP,hv⟩ := ih
    obtain ⟨Q,hQ,hw⟩ := ig
    exact ⟨P+Q,fun i => (degreeOf_add_le ..).trans (max_le (hP i) (hQ i)),
      fun z hz => by rw [map_add,hv z hz,hw z hz,mul_add]⟩

end Aster71.Plane.QuadTaylor.Euler.Tensor.Res
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}

open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def MixedVariable {κ : Type} (I : Finset κ) (μ : κ→ℕ) (H δ : ℕ) (ok : (κ→ℕ) → ℕ → Prop) : Prop :=
  ∀ (D B L a M : ℕ) (n : κ → ℕ), (∀ i∈I,n i≤M) →  δ≤D → 1≤B → 1≤L → B-1≤D-δ → B≤D →
    D+B*δ+2*δ*(L+B)≤148980 → ok n a →
    H * cells (D-δ) (B-1) (L-1) +
      132162 * degrees (D-δ) (B-1) (L-1) +
      a * (cells D B L - cells (D-δ) (B-1) (L-1)) +
      (∑ i∈I, toll (D-δ) (B-1) (L-1) (n i-μ i)) ≤
      132162 * degrees D B L + (∑i∈I,toll D B L (n i))

theorem mixed_bounded {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ D B L : ℕ, D+B*δ+2*δ*(L+B)≤148980 →
      ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) : MixedVariable I μ (altitude 132162 F) δ (fun n a => ∀ z∈Γ, a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i), n i) := by
  intro D B L a M n hm hd hb hl h₁ h₂ hlim hit
  have he := step_charge Γ g S T F δ D B L I site value μ 132162 a M n hm hd hb hl hf
    hδ hV hS hT hμ hs hdeg hit hv (hvan D B L hlim)
  simp only [card_formula D B L h₂,card_formula _ _ (L-1) h₁,weight_formula D B L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D B L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he


end Aster71.Plane.Cramer
end
end
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

def margin (d p w v D b L n l x : ℕ) : Prop :=
  let K := cells (D-d) (b-1) (L-1)
  let R := cells D b L - K
  (d≤D ∧ 1≤b ∧ 1≤L ∧ b-1≤D-d ∧ b≤D ∧ D+b*d+2*d*(L+b)≤148980) ∧
    p*l*R≤v*K ∧ p*132162*degrees D b L + 262144*x <
      p*132162*degrees (D-d) (b-1) (L-1) + w*132162*K + p*(n*178305)*R

def ticket (d p D b L n l x u c t : ℕ) : Prop :=
  p*toll D b L (n-l*t) ≤
    p*toll (D-d) (b-1) (L-1) (n-l*t-u) + c*cells (D-d) (b-1) (L-1) + x

instance (d p w v D b L n l x : ℕ) : Decidable (margin d p w v D b L n l x) := by
  unfold margin
  infer_instance
instance (d p D b L n l x u c t : ℕ) : Decidable (ticket d p D b L n l x u c t) := by
  unfold ticket
  infer_instance

private theorem compare {a K R M t j u h g W W' : ℕ}
    (ha : t≤a+l*h) (hv : g+u+v*h≤p*H) (hc : p*M≤p*j+u*K+262144*x)
    (hp : H*K+W'+a*R+j≤W+M) (hz : p*l*R≤v*K)
    (hx : p*W+262144*x<p*W'+g*K+p*t*R) : False := by
  have h₁ := Nat.mul_le_mul_right K hv
  have h₂ := Nat.mul_le_mul_right R (Nat.mul_le_mul_left p ha)
  have h₃ := Nat.mul_le_mul_right h hz
  have h₄ := Nat.mul_le_mul_left p hp
  rw [mul_add p a] at h₂
  rw [add_mul,show p*(l*h)*R=p*l*R*h by ring] at h₂
  rw [add_mul,add_mul,show v*h*K=v*K*h by ring] at h₁
  simp only [mul_add,←mul_assoc] at h₄
  omega

theorem impossible (cost bias : κ → ℕ) {h : ℕ}
    (hI : I.card≤262144) (hm : ∀ z∈Γ,178305≤(J z).card)
    (hs : MixedVariable I μ H d (fun y a => ∀ z∈Γ, a≤∑ i∈J z,y i))
    (hp : margin d p w v D b L n l x)
    (hc : ∀i∈I,ticket d p D b L n l x (μ i) (cost i) (bias i))
    (hu : w*132162 + (∑i∈I,cost i) + v*h ≤ p*H)
    (hr : ∀z∈Γ,(∑i∈J z,bias i) ≤ h) : False := by
  let y (i : κ) := n-l*bias i
  let a := n*178305-l*h
  have hit (z) (hz : z∈Γ) : a ≤ ∑i∈J z,y i := by
    have ha := Nat.mul_le_mul_left n (hm z hz)
    have hb := Nat.mul_le_mul_left l (hr z hz)
    rw [mul_sum] at hb
    have hh : n*(J z).card ≤ (∑i∈J z,y i)+∑i∈J z,l*bias i := by
      rw [mul_comm,←smul_eq_mul,←sum_const,←sum_add_distrib]
      exact sum_le_sum fun i _ => by unfold y;omega
    unfold a
    omega
  obtain ⟨⟨hd,hb,hl,hk,hD,hmix⟩,hz,hp⟩ := hp
  have he := hs D b L a n y (fun _ _ => Nat.sub_le ..) hd hb hl hk hD hmix hit
  unfold ticket at hc
  have hv := Finset.sum_le_sum (s:=I) hc
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_mul,←mul_sum,←mul_sum] at hv
  rw [mul_assoc p 132162,mul_assoc p 132162] at hp
  exact compare (a:=a) (h:=h) (t:=n*178305) (l:=l) (by
    unfold a
    exact (show ∀ r s:ℕ, r≤r-s+s by omega) _ _) hu
    (hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right x hI) _)) he hz hp

end Aster71.Plane.Cramer.Directions
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

theorem pair_margin : margin 4 2 7 1 400 100 12275 226 0 14650885112202 := by decide +kernel

theorem pair_ticket (u : ℕ) (hu : u≤5) :
    ticket 4 2 400 100 12275 226 0 14650885112202 u
      (first_fee 3 u + first_fee 2 u) 0 := by
  interval_cases u <;>decide +kernel



theorem line_margin : margin 4 2 4 2 400 100 12275 325 49 21503854548602 := by decide +kernel

theorem line_ticket (u : ℕ) (hu : u≤5) (j : Bool) :
    ticket 4 2 400 100 12275 325 49 21503854548602 u
      (if j then first_fee 3 u + first_fee 1 u else first_fee 2 u + first_fee 0 u) j.toNat := by
  cases j <;> interval_cases u <;>decide +kernel

end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

structure Limits (I : Finset κ) (Γ : Finset ι) (J : ι → Finset κ) (μ : κ → ℕ) (d H : ℕ) : Prop where
  card : I.card≤262144
  freq : ∀ z∈Γ, 178305≤(J z).card
  cap : ∀ i∈I,μ i≤d+1
  charge : MixedVariable I μ H d (fun y a => ∀ z∈Γ, a≤∑ i∈J z,y i)

theorem Limits.no_pair (q : Limits I Γ J μ 4 H)
    (hu : 7*132162 + (∑ i∈I,(first_fee 3 (μ i) + first_fee 2 (μ i))) ≤ 2*H) : False :=
  impossible (μ:=μ) (h:=0) _ (fun _ => 0) q.card q.freq q.charge pair_margin
    (fun i hi => pair_ticket _ (q.cap i hi)) (by simpa only [mul_zero,add_zero] using hu)
    (by simp)


def direction_cost (u : ℕ) (t : Bool) :=
  if t then first_fee 3 u + first_fee 1 u else first_fee 2 u + first_fee 0 u

theorem Limits.no_line (q : Limits I Γ J μ 4 H) (t : κ → Bool) (h : ℕ)
    (hu : 4*132162 + (∑i∈I,direction_cost (μ i) (t i)) + 2*h ≤ 2*H)
    (hr : ∀ z∈Γ,(∑i∈J z,(t i).toNat)≤h) : False :=
  impossible (μ:=μ) (h:=h) (fun i => direction_cost (μ i) (t i)) (fun i => (t i).toNat)
    q.card q.freq q.charge line_margin (fun i hi => line_ticket _ (q.cap i hi) (t i)) hu hr

end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

def foot (u : ℕ) := first_fee 3 u + first_fee 1 u
def peak (u : ℕ) := first_fee 2 u + first_fee 0 u
def jump (u : ℕ) := peak u - foot u

theorem rise_margin : margin 4 2 4 1 1028 260 12115 790 63 123941631540090 := by decide +kernel
theorem rise_ticket (u : ℕ) (hu : u≤5) :
    ticket 4 2 1028 260 12115 790 63 123941631540090 u (foot u) (jump u) := by
  interval_cases u <;>decide +kernel

theorem Limits.no_rise (q : Limits I Γ J μ 4 H) (hΓ : Γ.Nonempty)
    (hu : ∀ z ∈ Γ, 4*132162 + (∑ i∈I,foot (μ i)) + (∑ i∈J z,jump (μ i)) ≤ 2*H) : False := by
  let h := 2*H - (4*132162 + (∑ i∈I,foot (μ i)))
  refine impossible (μ:=μ) (h:=h) (fun i => foot (μ i)) (fun i => jump (μ i))
    q.card q.freq q.charge rise_margin (fun i hi => rise_ticket _ (q.cap i hi)) ?_ ?_
  · obtain ⟨z,hz⟩ := hΓ
    have := hu z hz
    unfold h
    rw [one_mul,Nat.add_sub_of_le (by omega)]
  · intro z hz
    have := hu z hz
    unfold h
    omega

end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

structure Beam (I : Finset κ) (site val : κ → K) (μ : κ → ℕ) (H : ℕ) (P : K[X][X]) : Prop where
  deg : P.natDegree ≤ 3
  cap : ∀ j ≤ 3, (P.coeff j).natDegree + (j+1)*132162 ≤ H
  loc : ∀ i ∈ I, ∀ j, («X»-C (site i))^(first_fee j (μ i)) ∣ (taylor (C (val i)) P).coeff j

def crossAt (P Q : K[X][X]) (j l : ℕ) := P.coeff j * Q.coeff l - Q.coeff j * P.coeff l

theorem Beam.high (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    {j l : ℕ} (hj : j≤3) (hl : l≤3) :
    (crossAt P Q j l).natDegree + (j+l+2)*132162 ≤ 2*H := by
  have e := natDegree_sub_le (P.coeff j * Q.coeff l) (Q.coeff j * P.coeff l)
  have e₁ := natDegree_mul_le (p:=P.coeff j) (q:=Q.coeff l)
  have e₂ := natDegree_mul_le (p:=Q.coeff j) (q:=P.coeff l)
  have a := p'.cap j hj
  have b := q'.cap j hj
  have c := p'.cap l hl
  have d := q'.cap l hl
  unfold crossAt
  omega

theorem Beam.local_cross (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    {i : κ} (hi : i∈I) (j l : ℕ) :
    («X»-C (site i))^(first_fee j (μ i)+first_fee l (μ i)) ∣
    crossAt (taylor (C (val i)) P) (taylor (C (val i)) Q) j l := by
  rw [pow_add]
  exact dvd_sub (mul_dvd_mul (p'.loc i hi j) (q'.loc i hi l))
    (mul_dvd_mul (q'.loc i hi j) (p'.loc i hi l))

theorem shift_top (hp : P.natDegree ≤ 3) (r : K[X]) :
    (taylor r P).coeff 3 = P.coeff 3 := by
  by_cases hd : P.natDegree=3
  · rw [←hd,coeff_taylor_natDegree,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree<3),
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];omega)]

theorem shift_mid (hp : P.natDegree ≤ 3) (r : K[X]) :
    (taylor r P).coeff 2 = P.coeff 2 + 3*P.coeff 3*r := by
  by_cases hd : P.natDegree=3
  · rw [shift_coeff (j:=2) hd]
    norm_num
  rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree<3),mul_zero,zero_mul,add_zero]
  by_cases he : P.natDegree=2
  · rw [←he,coeff_taylor_natDegree,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree<2),
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];omega)]

theorem Beam.parallel (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    (hs : Set.InjOn site ↑I) (m : Limits I Γ J μ 4 H) : crossAt P Q 3 2 = 0 := by
  by_contra h
  apply m.no_pair
  have hb := p'.high q' (j:=3) (l:=2) le_rfl Dp
  have hn : (∑ i∈I,(first_fee 3 (μ i)+first_fee 2 (μ i))) ≤ (crossAt P Q 3 2).natDegree := by
    refine Sieve.product_bound hs h ?_
    intro i hi
    have hu := p'.local_cross q' hi 3 2
    convert hu using 1
    unfold crossAt
    rw [shift_top p'.deg,shift_top q'.deg,shift_mid p'.deg,shift_mid q'.deg]
    ring
  omega


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

def lever (P Q : K[X][X]) : K[X][X] :=
  C (crossAt P Q 2 0) + C (crossAt P Q 2 1 + 3*crossAt P Q 3 0) * «X» +
  C (3*crossAt P Q 3 1) * «X»^2 + C (2*crossAt P Q 3 2) * «X»^3

theorem cubic (hp : P.natDegree ≤ 3) (r : K[X]) :
    P.eval r = P.coeff 0 + P.coeff 1 * r + P.coeff 2 * r^2 + P.coeff 3 * r^3 := by
  have hh := congrArg (eval r) (as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega))
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    zero_add,mul_one,eval_add,eval_mul,eval_pow,eval_X,eval_C] using hh

theorem lever_eval (P Q : K[X][X]) (r : K[X]) :
    (lever P Q).eval r = crossAt P Q 2 0 + (crossAt P Q 2 1 + 3*crossAt P Q 3 0)*r +
      3*crossAt P Q 3 1 * r^2 + 2*crossAt P Q 3 2 * r^3 := by
  simp only [lever,eval_add,eval_mul,eval_pow,eval_X,eval_C]

theorem lever_identity (hp : P.natDegree≤3) (hq : Q.natDegree≤3) (r : K[X]) :
    (lever P Q).eval r = (taylor r P).coeff 2 * Q.eval r - (taylor r Q).coeff 2 * P.eval r := by
  rw [lever_eval,shift_mid hp,shift_mid hq,cubic hp,cubic hq]
  unfold crossAt
  ring

theorem lever_shift (hp : P.natDegree ≤ 3) (hq : Q.natDegree≤3) (r g : K[X]) :
    (lever P Q).eval g = (lever (taylor r P) (taylor r Q)).eval (g-r) := by
  rw [lever_identity hp hq,lever_identity (by rw [natDegree_taylor]; exact hp)
    (by rw [natDegree_taylor]; exact hq), taylor_taylor,taylor_taylor,
    taylor_eval,taylor_eval,sub_add_cancel]

theorem Beam.lever_high (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    {g : K[X]} (hd : g.natDegree≤132162) (he : crossAt P Q 3 2 = 0) :
    ((lever P Q).eval g).natDegree+4*132162 ≤ 2*H := by
  have f₀ := p'.high q' (j:=2) (l:=0) Dp Dp
  have f₁ := p'.high q' (j:=2) (l:=1) Dp Dp
  have f₂ := p'.high q' (j:=3) (l:=0) le_rfl Dp
  have f₃ := p'.high q' (j:=3) (l:=1) le_rfl Dp
  have cm (R : K[X]) : (3*R).natDegree ≤ R.natDegree := by
    exact (natDegree_mul_le.trans (by simp))
  have f₄ := (natDegree_add_le (crossAt P Q 2 1) (3*crossAt P Q 3 0)).trans
      (max_le_max le_rfl (cm _))
  have f₅ := natDegree_mul_le (p:=crossAt P Q 2 1+3*crossAt P Q 3 0) (q:=g)
  have f₆ := natDegree_mul_le (p:=3*crossAt P Q 3 1) (q:=g^2)
  rw [natDegree_pow] at f₆
  have h := cm (crossAt P Q 3 1)
  rw [lever_eval,he,mul_zero,zero_mul,add_zero]
  have f₇ := natDegree_add_le (crossAt P Q 2 0) ((crossAt P Q 2 1 + 3*crossAt P Q 3 0)*g)
  have f₈ := natDegree_add_le (crossAt P Q 2 0 + (crossAt P Q 2 1 + 3*crossAt P Q 3 0)*g)
    (3*crossAt P Q 3 1 * g^2)
  omega


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

theorem Beam.lever_low (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    {i : κ} (hi : i ∈ I) (hm : μ i≤5) (he : crossAt P Q 3 2=0) (g : K[X]) :
    («X»-C (site i))^(foot (μ i) + if g.eval (site i)=val i then jump (μ i) else 0) ∣
      (lever P Q).eval g := by
  let b := if g.eval (site i)=val i then 1 else 0
  let r := C (val i)
  let u := «X»-C (site i)
  have hd : u^b ∣ g-r := by
    unfold b
    split
    · rename_i hg
      rw [pow_one]
      unfold u r
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,hg,sub_self]
    · simp
  have hs : crossAt (taylor r P) (taylor r Q) 3 2=0 := by
    rw [←he]
    unfold crossAt
    rw [shift_top p'.deg,shift_top q'.deg,shift_mid p'.deg,shift_mid q'.deg]
    ring
  have hx : ∀ m : ℕ, m≤5 → ∀ c : ℕ, c≤1 →
      foot m+c*jump m≤first_fee 2 m+first_fee 0 m ∧
      foot m+c*jump m≤first_fee 2 m+first_fee 1 m+c ∧
      foot m+c*jump m≤first_fee 3 m+first_fee 0 m+c ∧
      foot m+c*jump m≤first_fee 3 m+first_fee 1 m+c*2 := by
    intro m h c k
    interval_cases m <;> interval_cases c <;> decide +kernel
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx _ hm b (by unfold b;split <;>decide)
  rw [lever_shift p'.deg q'.deg r,lever_eval,hs,mul_zero,zero_mul,add_zero,add_mul]
  rw [show (if g.eval (site i)=val i then jump (μ i) else 0) = b*jump (μ i)
    by unfold b;split <;>simp]
  refine dvd_add (dvd_add ((pow_dvd_pow _ h₀).trans (p'.local_cross q' hi 2 0))
    (dvd_add ((pow_dvd_pow _ h₁).trans ?_) ((pow_dvd_pow _ h₂).trans ?_)))
    ((pow_dvd_pow _ h₃).trans ?_)
  · rw [pow_add]
    exact mul_dvd_mul (p'.local_cross q' hi 2 1) hd
  · rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (p'.local_cross q' hi 3 0) _) hd
  · rw [pow_add,pow_mul]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (p'.local_cross q' hi 3 1) _) (pow_dvd_pow_of_dvd hd 2)

theorem Beam.bill (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    (hs : Set.InjOn site ↑I) (hm : ∀ i∈I, μ i≤5) (he : crossAt P Q 3 2=0) {g : K[X]}
    (hg : g.natDegree≤132162) (hn : (lever P Q).eval g ≠ 0) :
    4*132162 + (∑ i∈I,foot (μ i)) +
    (∑ i∈I.filter (fun i => g.eval (site i)=val i),jump (μ i)) ≤ 2*H := by
  rw [sum_filter, add_assoc,←sum_add_distrib]
  have hu := p'.lever_high q' hg he
  apply le_trans (Nat.add_le_add_left (Sieve.product_bound hs hn ?_) _)
  · omega
  exact fun i hi => p'.lever_low q' hi (hm i hi) he g


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

theorem good_card (g : ι → K[X]) (hg : Set.InjOn g ↑Γ) {R : K[X][X]} (h : R ≠ 0) :
    Γ.card ≤ (Γ.filter (fun z => R.eval (g z)≠0)).card + R.natDegree := by
  rw [← card_filter_add_card_filter_not (s:=Γ) (fun z => R.eval (g z)≠0)]
  refine Nat.add_le_add_left ?_ _
  rw [← card_image_of_injOn (f:=g) (hg.mono (show
      ↑(Γ.filter (fun z => ¬ R.eval (g z) ≠ 0)) ⊆ (↑Γ : Set ι)
    from fun _ hx => (mem_filter.mp hx).1))]
  apply card_le_degree_of_subset_roots
  intro G hG
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (Finset.mem_val.mp hG)
  exact (mem_roots h).mpr (not_not.mp (mem_filter.mp hz).2)

theorem Beam.vanish (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    (hs : Set.InjOn site ↑I) (g : ι → K[X]) (hg : Set.InjOn g ↑Γ)
    (hΓ : 3 < Γ.card) (hd : ∀ z∈Γ, (g z).natDegree ≤ 132162)
    (m : ∀ Δ ⊆ Γ, Γ.card ≤ Δ.card+3 →
      Limits I Δ (fun z => I.filter (fun i => (g z).eval (site i)=val i)) μ 4 H) :
    lever P Q = 0 := by
  by_contra h
  have hn : (lever P Q).natDegree≤3 := by
    unfold lever
    compute_degree
  let Δ := Γ.filter (fun z => (lever P Q).eval (g z) ≠ 0)
  have hc := (good_card g hg h).trans (Nat.add_le_add_left hn _)
  have hm := m Δ (filter_subset ..) hc
  have he := p'.parallel q' hs hm
  apply hm.no_rise (card_pos.mp (show 0 < Δ.card by unfold Δ; omega))
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  exact p'.bill q' hs hm.cap he (hd z h₁) h₂

theorem cross_row (hp : P.natDegree≤3) (hq : Q.natDegree≤3) (ht : P.coeff 3 ≠ 0) (h3 : (3:K[X]) ≠ 0)
    (hh : crossAt P Q 3 2 = 0) (hv : lever P Q=0) : ∀ j, crossAt P Q 3 j = 0 := by
  have h₁ : crossAt P Q 3 1=0 := by
    have he := congrArg (fun F : K[X][X] => F.coeff 2) hv
    have hh' : 3*crossAt P Q 3 1 = 0 := by
      simp only [lever,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at he
      simpa [coeff_C] using he
    exact (mul_eq_zero.mp hh').resolve_left h3
  have h₂ : crossAt P Q 2 1=0 := by
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    unfold crossAt at *
    linear_combination P.coeff 2 * h₁ - P.coeff 1 * hh
  have h₀ : crossAt P Q 3 0=0 := by
    have he := congrArg (fun F : K[X][X] => F.coeff 1) hv
    have hh' : 3*crossAt P Q 3 0 = 0 := by
      simp only [lever,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at he
      simpa [coeff_C,h₂] using he
    exact (mul_eq_zero.mp hh').resolve_left h3
  intro j
  match j with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact hh
  | 3 => unfold crossAt; ring
  | j+4 =>
    unfold crossAt
    rw [coeff_eq_zero_of_natDegree_lt (p:=P) (by omega : P.natDegree < j+4),
      coeff_eq_zero_of_natDegree_lt (p:=Q) (by omega : Q.natDegree < j+4)]
    simp


end Aster71.Plane.Cramer.Directions
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

def ontoFourth : Tri k →ₐ[k] Wide k := rename Fin.castSucc

theorem fourth_eval (s t v : k) (F : Tri k) :
    eval ![s,t,v,0] (ontoFourth F) = eval ![s,t,v] F := by
  rw [ontoFourth,eval_rename]
  have : (![s,t,v,0] : Fin 4 → k) ∘ Fin.castSucc = ![s,t,v] := by
    funext i
    fin_cases i <;> rfl
  rw [this]

theorem fourth_size {F : Tri k} (q r : ℕ)
    (h₀ : degreeOf 0 F ≤ q) (h₁ : degreeOf 1 F ≤ q) (h₂ : degreeOf 2 F ≤ r) :
    sizes (ontoFourth F) ≤ ![q,q,r,0] := by
  intro i
  unfold sizes ontoFourth
  fin_cases i
  · exact (degreeOf_rename_of_injective (p:=F) (Fin.castSucc_injective 3) 0).trans_le h₀
  · exact (degreeOf_rename_of_injective (p:=F) (Fin.castSucc_injective 3) 1).trans_le h₁
  · exact (degreeOf_rename_of_injective (p:=F) (Fin.castSucc_injective 3) 2).trans_le h₂
  · change degreeOf 3 (rename Fin.castSucc F)≤0
    by_contra! ht
    obtain ⟨j,_,hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr ht.ne')
    fin_cases j <;> simp at hj

theorem fourth_room {F : Tri k} {w n : ℕ} (h : Box w n F) :
    ontoFourth F ∈ room k (fun i => (![1,1,w,1] i)*n) := by
  apply mem_room.mpr
  refine (fourth_size _ _ h.1 h.2.1 h.2.2).trans ?_
  intro i
  fin_cases i <;> simp

theorem fourth_rel {F : Tri k} (h : F≠0) :
    IsRelPrime («X» 3 : Wide k) (ontoFourth F) := by
  apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
  have hn : ontoFourth F≠0 := (map_ne_zero_iff _ (rename_injective _ (Fin.castSucc_injective 3))).mpr h
  rintro ⟨a,ha⟩
  have h₀ := fourth_size _ _ (le_max_left (degreeOf 0 F) (degreeOf 1 F))
    (le_max_right ..) (le_refl (degreeOf 2 F)) 3
  change degreeOf 3 (ontoFourth F)≤0 at h₀
  rw [ha,degreeOf_mul_eq (X_ne_zero _) (right_ne_zero_of_mul (ha ▸ hn)),degreeOf_X] at h₀
  simp at h₀

end Aster71.Plane.Cubic.Grid.Generic
end
end
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι : Type} [Field k] {α : Type}

theorem mixed_price {Γ : Finset ι} {δ : ι → Polynomial k}
    {I : Finset α} {site value : α → k}
    (h : Chart Γ δ I site value) (S T v : ι → k) (w q u : ℕ) (hw : 1≤w)
    (J : Tri k) (hJ : J≠0) (h₀ : degreeOf 0 J≤q) (h₁ : degreeOf 1 J≤q) (h₂ : degreeOf 2 J≤u)
    (hz : ∀ z∈Γ, eval ![S z,T z,v z] J = 0)
    (hp : ∀ n≤132162, ∃ D : Tri k, ∃ P : ℕ → Tri k,
      Box w (2*(n+1)) D ∧ (∀ j≤n, Box w (2*(n+1)) (P j)) ∧
      ∀ z∈Γ, eval ![S z,T z,v z] D ≠ 0 ∧ ∀ j≤n,
        eval ![S z,T z,v z] (P j) = eval ![S z,T z,v z] D * (δ z).coeff j) :
    Γ.card ≤ 2*(2*194310)^2*(u+2*w*q) := by
  let a : Rect := ![1,1,w,1]
  have ha : ∀i,0<a i := by intro i; fin_cases i <;>simp [a] <;>omega
  let ψ : ι → Wide k →ₐ[k] k := fun z =>
    { toRingHom := eval ![S z,T z,v z,0], commutes' := fun r => eval_C _ }
  have hh : Budget.Covers (Budget.fast (levels k a ha)) Γ ψ δ := by
    intro n hn
    obtain ⟨D,P,hD,hP,he⟩ := hp n hn
    refine ⟨ontoFourth D, fun j => ontoFourth (P j), fourth_room hD,
      fun j hj => fourth_room (hP j hj), fun z h₀ => ?_⟩
    have ev (F : Tri k) : ψ z (ontoFourth F)=eval ![S z,T z,v z] F := fourth_eval ..
    simp only [ev]
    exact he z h₀
  have hj : ontoFourth J≠0 := (map_ne_zero_iff _ (rename_injective _ (Fin.castSucc_injective 3))).mpr hJ
  have hf : sizes («X» 3 : Wide k) ≤ ![0,0,0,1] := by
    intro i; fin_cases i <;>simp [sizes,degreeOf_X]
  have he (z) (_ : z ∈ Γ) : ψ z («X» 3)=0 := eval_X ..
  have he' (z) (hz' : z∈Γ) : ψ z (ontoFourth J)=0 := (fourth_eval ..).trans (hz z hz')
  exact (Arc.project a ha _ _ (X_ne_zero _) hj (fourth_rel hJ) hf (fourth_size q u h₀ h₁ h₂)
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hh he he').trans (le_of_eq (by simp [a,mix];ring))

end Aster71.Plane.Cubic.Grid.Generic
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow (drift drift_degree)
open scoped Classical
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}

theorem mixed_transfer (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (hw : 1≤W) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (q u : ℕ) (J : Four k) (hJ : J≠0)
    (hyJ : degreeOf 1 J ≤ u) (hsJ : degreeOf 2 J ≤ q) (htJ : degreeOf 3 J ≤ q)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    Γ.card ≤ 2*(2*194310)^2*(u+2*W*q) := by
  obtain ⟨ξ,hξ,hr,hj⟩ := good_point I site hreg hJ
  refine mixed_price (shift_chart hN hA hs hi hd hξ) S T _ W q u hw (sectionAt ξ J) hj
    ((section_degree ξ J 0).trans hsJ) ((section_degree ξ J 1).trans htJ)
    ((section_degree ξ J 2).trans hyJ) (shift_section_zero ξ hz) ?_
  exact packet _ S T (drift ξ 0 B) (drift ξ 0 A) W hw
    (shift_narrow ξ hb) (shift_narrow ξ ha) ((drift_degree ..).trans hyB)
    ((drift_degree ..).trans hyA) (shift_eq ξ he) (shift_reg hr)

end Aster71.Plane.Cubic.Grid.Generic
end
end
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}

theorem mixed_force (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B + 1 ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (hB : B≠0) (hcop : IsRelPrime A B)
    (D b L : ℕ)
    (hlarge : 2*(2*194310)^2*(D+b*W+2*W*(L+b)) < Γ.card)
    (G : Poly k)
    (hG : ∀ u∈G.support,u 0+u 1≤D ∧ u 1≤b ∧ u 2≤L ∧ u 3≤L)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] G=0) :
    law A B ∣ G := by
  by_contra hn
  have h₁ (u) (hu : u∈G.support) := (hG u hu).2.1
  have hJ := collapse_ne hB hcop h₁ hn
  obtain ⟨hy,hs',ht⟩ := collapse_size ha hb hyA (by omega) hG
  apply hlarge.not_ge
  exact Cubic.Grid.Generic.mixed_transfer hN hA hs hi hd S T A B W (by omega) ha hb
    hyA (by omega) he hreg _ _ _ hJ hy hs' ht
    (fun z hz => collapse_eval h₁ (he z hz) (hv z hz))

end Aster71.Plane.Cramer
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}

theorem Firm.mixed_variable [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i∈I, ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣
      tube (site i) (value i) (law A B))
    (Δ : Finset k) (hd : Δ ⊆ Γ) (hc : Γ.card ≤ Δ.card+1000000000) :
    MixedVariable I μ (altitude 132162 (law A B)) δ (fun w a => ∀ z∈Δ,
        a ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i), w i) := by
  have hit (z) (hz : z∈Γ) : 178304 ≤
      (I.filter fun i => (g z).eval (site i)=value i).card :=
    le_trans (by decide : 178304≤178305) (h.hits z hz)
  obtain ⟨hs,ht⟩ := law_axes h.size hit h.sites h.inj h.degrees S T A B h.num.2 h.den.2
    h.num.1 h.den.1 h.equation h.reg h.large
  refine mixed_bounded Δ g S T (law A B) δ I site value μ (law_ne h.live)
    ((law_weight h.num.2 h.den.2 h.live).trans hδ.symm) (law_degree h.num.2 h.den.2 h.live)
    hs ht hμ h.sites (fun z hz => h.degrees z (hd hz)) (fun z hz => law_eval (h.equation z (hd hz))) ?_
  intro D b L hlim
  apply Cramer.mixed_force h.size (fun z hz => hit z (hd hz)) h.sites
    (h.inj.mono fun _ hz => hd hz) (fun z hz => h.degrees z (hd hz)) S T A B δ h.num.2 h.den.2
    (by omega) (by omega) (fun z hz => h.equation z (hd hz)) (fun z hz => h.reg z (hd hz))
    h.live h.reduced D b L
  have := h.large
  omega

open Cramer.Sieve
theorem Firm.mixed_cuts [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (D b L : ℕ) (hlim : D+b*δ+2*δ*(L+b)≤148980) : Cuts Γ g S T (law A B) D b L := by
  have hit (z) (hz : z∈Γ) : 178304 ≤
      (I.filter fun i => (g z).eval (site i)=value i).card :=
    le_trans (by decide : 178304≤178305) (h.hits z hz)
  apply Cramer.mixed_force h.size hit h.sites h.inj h.degrees S T A B δ h.num.2 h.den.2
    (by omega) (by omega) h.equation h.reg h.live h.reduced D b L
  have := h.large
  omega



end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

open Koala29.Contact.Syl
theorem step_base {m b : ℕ} {P Q : K[X][X]} (hq : Koala29.Contact.Syl.ordinary Q (m-1))
    (hp : 0<m → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (m-1+2)) :
    «X»^(first_fee b m) ∣ Q.coeff b := by
  unfold first_fee
  split
  · simp
  rename_i h
  by_cases ht : 1≤m-1-b
  · rw [max_eq_right ht]
    exact hq b
  rw [max_eq_left (by omega),pow_one]
  have he := hp (by omega) (b+1)
  rw [coeff_sub,coeff_C_mul,coeff_X_mul] at he
  have hm : («X» : K[X]) ∣ «X»*(P.coeff (b+1)) - Q.coeff b :=
    (dvd_pow_self _ (by omega : m-1+2-(b+1) ≠ 0)).trans he
  simpa using dvd_sub (dvd_mul_right «X» (P.coeff (b+1))) hm


theorem beam_moved (a r : K) (m : ℕ) (h : Koala29.Contact.Syl.ordinary (moved a r P) (m-1))
    (hh : 0<m → Koala29.Contact.Syl.ordinary (C «X» * moved a r Q - «X» * moved a r P) (m-1+2)) (j : ℕ) :
    («X»-C a)^(first_fee j m) ∣ (taylor (C r) P).coeff j := by
  apply shift_dvd
  have he := step_base (b:=j) h hh
  rw [moved_def] at he
  have hx := map_taylor P (C r) (taylorAlgHom a).toRingHom
  have hr : (taylorAlgHom a).toRingHom (C r)=C r := taylor_C a r
  rw [hr] at hx
  rw [←hx,coeff_map] at he
  exact he

theorem Beam.transfer (p' : Beam I site val μ H P) (σ : K →+* K)
    (hs : ∀ i, σ (site i)=site i) (hv : ∀ i, σ (val i)=val i) :
    Beam I site val μ H (P.map (mapRingHom σ)) := by
  refine ⟨(natDegree_map_le ..).trans p'.deg,?_,?_⟩
  · intro j hj
    rw [coeff_map]
    exact le_trans (Nat.add_le_add_right (natDegree_map_le ..) _) (p'.cap j hj)
  intro i hi j
  have e := map_dvd (mapRingHom σ) (p'.loc i hi j)
  rw [←coeff_map, map_taylor] at e
  have mp (z : K[X]) : mapRingHom σ z = z.map σ := rfl
  simpa only [mp,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,
    Polynomial.map_C,hs,hv] using e

theorem Beam.exterior (p' : Beam I site val μ H P) (q' : Beam I site val μ H Q)
    (ht : P.natDegree=3) (h3 : (3:K[X]) ≠ 0)
    (hs : Set.InjOn site ↑I) (g : ι → K[X]) (hg : Set.InjOn g ↑Γ)
    (hΓ : 3 < Γ.card) (hd : ∀ z∈Γ, (g z).natDegree ≤ 132162)
    (m : ∀ Δ ⊆ Γ, Γ.card ≤ Δ.card+3 →
      Limits I Δ (fun z => I.filter (fun i => (g z).eval (site i)=val i)) μ 4 H) :
    C (P.coeff 3)*Q = C (Q.coeff 3)*P := by
  have hn : P.coeff 3 ≠ 0 := by
    rw [←ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at ht)
  have hz := cross_row p'.deg q'.deg hn h3 (p'.parallel q' hs (m Γ (Subset.refl Γ) (by omega)))
    (p'.vanish q' hs g hg hΓ hd m)
  apply Polynomial.ext
  intro j
  rw [coeff_C_mul,coeff_C_mul]
  exact sub_eq_zero.mp (hz j)


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

theorem center_margin : margin 4 2 5 3 85 25 18574 66 16 2364871443250 := by decide +kernel

def center_cost (u : ℕ) (t : Bool) := if t then first_fee 3 u else first_fee 1 u

theorem center_ticket (u : ℕ) (hu : u≤5) (j : Bool) :
    ticket 4 2 85 25 18574 66 16 2364871443250 u (2*center_cost u j) j.toNat := by
  cases j <;> interval_cases u <;> decide +kernel

theorem Limits.no_center (q : Limits I Γ J μ 4 H) (t : κ → Bool) (s : ℕ)
    (hu : 4*132162 + (∑ i∈I,center_cost (μ i) (t i)) + 2*s ≤ H)
    (hr : ∀ z∈Γ,(∑ i∈J z,(t i).toNat) ≤ 132162+s) : False := by
  refine impossible (μ:=μ) (h:=132162+s) (fun i => 2*center_cost (μ i) (t i))
    (fun i => (t i).toNat) q.card q.freq q.charge center_margin
    (fun i hi => center_ticket _ (q.cap i hi) (t i)) ?_ hr
  rw [←mul_sum]
  omega

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}


structure Center (P : K[X][X]) (r q z : K[X]) : Prop where
  nz : q ≠ 0
  cop : IsCoprime q r
  top : P.coeff 3 = q*z
  mid : P.coeff 2 = 3*r*z

variable {r q z : K[X]}

def plug (P : K[X][X]) (r q z : K[X]) :=
  q^2 * P.coeff 0 - r * q * P.coeff 1 + 2*r^3*z

theorem Center.mov (h : Center P r q z) (w : K[X]) (hd : P.natDegree≤3) :
    plug (taylor w P) (r+q*w) q z = plug P r q z := by
  have he : P.derivative.eval w = P.coeff 1 + 2*P.coeff 2*w + 3*P.coeff 3*w^2 := by
    have e := congrArg (fun f : K[X][X] => f.derivative.eval w)
      (as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,pow_zero,pow_one,
      mul_one,zero_add,derivative_add,derivative_C,derivative_C_mul,derivative_X,derivative_X_pow,
      eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero,eval_one,eval_natCast] at e
    norm_num at e
    rw [e]
    ring
  unfold plug
  rw [taylor_coeff_zero,taylor_coeff_one,he,cubic hd,h.top,h.mid]
  ring

theorem Center.reduce (h : Center P r q z) (h2 : IsUnit (2:K[X])) (he : plug P r q z=0) :
    q ∣ z := by
  have h₁ : q ∣ 2*r^3*z := by
    use r*P.coeff 1 - q*P.coeff 0
    unfold plug at he
    linear_combination he
  exact (IsCoprime.mul_right ((isCoprime_zero_left.mpr h2).of_isCoprime_of_dvd_left (dvd_zero q)) h.cop.pow_right).dvd_of_dvd_mul_left h₁

end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

variable {r q z : K[X]}

theorem Center.factor (h : Center P r q (q*z)) (he : plug P r q (q*z)=0) :
    2*r^3*z=r*P.coeff 1-q*P.coeff 0 := by
  apply mul_left_cancel₀ h.nz
  unfold plug at he
  linear_combination he

theorem Beam.height_center (h : Beam I site val μ H P) (hc : Center P r q (q*z))
    (h₂ : (2:K[X])≠0) (hp : P.coeff 3≠0)
    (he : plug P r q (q*z)=0) :
    4*132162 + z.natDegree + 2*(max q.natDegree (r.natDegree-132162)) ≤ H := by
  have hq := hc.nz
  rw [hc.top] at hp
  have hz := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have h₃ := h.cap 3 le_rfl
  rw [hc.top,natDegree_mul hq (mul_ne_zero hq hz),natDegree_mul hq hz] at h₃
  by_cases l : r.natDegree≤q.natDegree+132162
  · omega
  have hr : r ≠ 0 := by intro hh; simp [hh] at l
  have a := h.cap 0 Dp
  have b := h.cap 1 Dp
  have c := natDegree_sub_le (r*P.coeff 1) (q*P.coeff 0)
  rw [←hc.factor he,natDegree_mul (mul_ne_zero h₂ (pow_ne_zero 3 hr)) hz,
    natDegree_mul h₂ (pow_ne_zero 3 hr),natDegree_pow] at c
  have := natDegree_mul_le (p:=r) (q:=P.coeff 1)
  have := natDegree_mul_le (p:=q) (q:=P.coeff 0)
  omega

def center_mark (site val : κ → K) (r q : K[X]) (i : κ) : Bool :=
  decide ((r+q*C (val i)).eval (site i)=0)

theorem Beam.step_center (h : Beam I site val μ H P) (hc : Center P r q (q*z))
    (h₂ : IsUnit (2:K[X])) (he : plug P r q (q*z)=0) {i : κ} (hi : i∈I) :
    («X»-C (site i))^(center_cost (μ i) (center_mark site val r q i)) ∣ z := by
  let w := C (val i)
  let y := r+q*w
  by_cases ht : y.eval (site i)=0
  · have ht' : center_mark site val r q i=true := decide_eq_true ht
    rw [ht',center_cost,if_pos rfl]
    have prime := prime_X_sub_C (site i)
    have no : IsCoprime («X»-C (site i)) q := by
      rw [prime.coprime_iff_not_dvd]
      intro hq
      have hr : «X»-C (site i) ∣ r := by
        have hy : «X»-C (site i) ∣ y := dvd_iff_isRoot.mpr ht
        simpa [y] using dvd_sub hy (dvd_mul_of_dvd_left hq w)
      exact prime.not_unit (hc.cop.isUnit_of_dvd' hq hr)
    have a := h.loc i hi 3
    rw [shift_top h.deg,hc.top] at a
    exact no.pow_left.dvd_of_dvd_mul_left (no.pow_left.dvd_of_dvd_mul_left a)
  have ht' : center_mark site val r q i=false := decide_eq_false ht
  rw [ht',center_cost,if_neg (by decide : ¬(false=true))]
  have co : IsCoprime («X»-C (site i)) y :=
    (prime_X_sub_C _).coprime_iff_not_dvd.mpr (fun e => ht (dvd_iff_isRoot.mp e))
  have cp : IsCoprime («X»-C (site i)) (2:K[X]) :=
    (isCoprime_zero_left.mpr h₂).of_isCoprime_of_dvd_left (dvd_zero _)
  apply (cp.mul_right co.pow_right).pow_left.dvd_of_dvd_mul_left (y:=2*y^3)
  have hd : Center (taylor w P) y q (q*z) := by
    refine ⟨hc.nz, ?_,by rw [shift_top h.deg,hc.top],?_⟩
    · obtain ⟨a,b,hab⟩ := hc.cop
      refine ⟨a-b*w,b,?_⟩
      unfold y
      linear_combination hab
    rw [shift_mid h.deg,hc.mid,hc.top]
    unfold y
    ring
  rw [hd.factor ((hc.mov w h.deg).trans he)]
  have ha : first_fee 1 (μ i) ≤ first_fee 0 (μ i) := by unfold first_fee; split_ifs <;> omega
  exact dvd_sub (dvd_mul_of_dvd_right (h.loc i hi 1) y)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ ha).trans (h.loc i hi 0)) q)


end Aster71.Plane.Cramer.Directions
end
end
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

variable {r q z : K[X]}

theorem center_exists (hp : P.coeff 3 ≠ 0) (h₃ : IsUnit (3:K[X])) :
    ∃ r q z : K[X], Center P r q z := by
  obtain ⟨a,ha⟩ := (show (3:K[X])∣P.coeff 2 from h₃.dvd)
  obtain ⟨r,q,z,hr,hr',hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a (P.coeff 3) hp
  refine ⟨r,q,z,?_,hr.isCoprime.symm,?_,?_⟩
  · exact right_ne_zero_of_mul (hq ▸ hp)
  · rw [←hq,mul_comm]
  rw [ha,←hr']
  ring

theorem center_hits (hs : Set.InjOn site ↑I) {g : K[X]} (hg : g.natDegree ≤ 132162)
    (hne : r + q*g ≠ 0) :
    (∑ i∈I.filter (fun i => g.eval (site i)=val i), (center_mark site val r q i).toNat) ≤
    132162 + max q.natDegree (r.natDegree-132162) := by
  refine le_trans (Sieve.product_bound (hs.mono (Finset.filter_subset _ I)) hne ?_) ?_
  swap
  · have h₀ := natDegree_add_le r (q*g)
    have h₁ := natDegree_mul_le (p:=q) (q:=g)
    omega
  intro i hi
  have he := (mem_filter.mp hi).2
  by_cases h : (r+q*C (val i)).eval (site i)=0
  · rw [center_mark,decide_eq_true h,Bool.toNat_true,pow_one,dvd_iff_isRoot,IsRoot.def,
      eval_add,eval_mul,he]
    rwa [eval_add,eval_mul,eval_C] at h
  rw [center_mark,decide_eq_false h]; simp

theorem center_test (g : ι → K[X]) (hg : Set.InjOn g ↑Γ) (hq : q≠0) (r : K[X]) :
    ∃Δ ⊆ Γ,Γ.card ≤ Δ.card+1 ∧ ∀ a∈Δ,r + q*g a ≠ 0 := by
  let T : K[X][X] := C r+C q*«X»
  have hv (a : ι) : T.eval (g a) = r+q*g a := by simp [T]
  have ht : T ≠ 0 := by
    intro h
    have h₁ := congrArg (fun f : K[X][X] => f.coeff 1) h
    simp [T,coeff_C,hq] at h₁
  have hd : T.natDegree ≤ 1 := by unfold T; compute_degree
  refine ⟨_,filter_subset (fun a => T.eval (g a) ≠ 0) Γ,
    (good_card g hg ht).trans (Nat.add_le_add_left hd _),?_⟩
  exact fun a ha => (hv a) ▸ (mem_filter.mp ha).2

theorem Beam.plug_ne (h : Beam I site val μ H P) (hc : Center P r q z)
    (h₂ : IsUnit (2:K[X])) (hp : P.coeff 3≠0)
    (hs : Set.InjOn site ↑I) (g : ι → K[X]) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ a∈Γ, (g a).natDegree ≤ 132162)
    (m : ∀ Δ ⊆ Γ, Γ.card ≤ Δ.card+1 →
      Limits I Δ (fun a => I.filter (fun i => (g a).eval (site i)=val i)) μ 4 H) :
    plug P r q z ≠ 0 := by
  intro he
  obtain ⟨v,rfl⟩ := hc.reduce h₂ he
  have hn : v≠0 := right_ne_zero_of_mul (right_ne_zero_of_mul (hc.top ▸ hp))
  have hcost := h.height_center hc h₂.ne_zero hp he
  have hh := Sieve.product_bound hs hn (fun i hi => h.step_center hc h₂ he hi)
  obtain ⟨Δ,hdΓ,hΔ,hnd⟩ := center_test g hg hc.nz r
  apply (m Δ hdΓ hΔ).no_center (center_mark site val r q)
    (max q.natDegree (r.natDegree-132162)) (by omega)
  exact fun a ha => center_hits hs (hd a (hdΓ ha)) (hnd a ha)


end Aster71.Plane.Cramer.Directions
end
end
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

variable {r q z : K[X]}

def center_width (r q : K[X]) := max q.natDegree (r.natDegree-132162)

theorem Center.width (hc : Center P r q z) (h₃ : IsUnit (3:K[X]))
    (hp : P.coeff 3 ≠ 0) (h : Beam I site val μ H P) :
    4*132162 + z.natDegree + center_width r q ≤ H := by
  have ht := h.cap 3 le_rfl
  have hz : z≠0 := right_ne_zero_of_mul (hc.top ▸ hp)
  rw [hc.top,natDegree_mul hc.nz hz] at ht
  unfold center_width
  by_cases hr : r=0
  · rw [hr,natDegree_zero]
    omega
  have he := h.cap 2 Dp
  rw [hc.mid,natDegree_mul (mul_ne_zero h₃.ne_zero hr) hz,natDegree_mul h₃.ne_zero hr] at he
  omega

theorem Center.level (hc : Center P r q z) (h₃ : IsUnit (3:K[X]))
    (hp : P.coeff 3 ≠ 0) (h : Beam I site val μ H P) :
    (plug P r q z).natDegree + 132162 ≤ H + 2*center_width r q := by
  have hq : q.natDegree ≤ center_width r q := le_max_left .. 
  have hr : r.natDegree ≤ 132162 + center_width r q := by unfold center_width;omega
  have hz := hc.width h₃ hp h
  have a := h.cap 0 Dp
  have b := h.cap 1 Dp
  have l := natDegree_mul_le (p:=q^2) (q:=P.coeff 0)
  rw [natDegree_pow] at l
  have y := natDegree_mul_le (p:=r) (q:=q)
  have k := natDegree_mul_le (p:=r*q) (q:=P.coeff 1)
  have w := natDegree_mul_le (p:=2) (q:=r^3)
  rw [natDegree_pow,natDegree_ofNat] at w
  have o := natDegree_mul_le (p:=2*r^3) (q:=z)
  have u := natDegree_sub_le (q^2*P.coeff 0) (r*q*P.coeff 1)
  have v := natDegree_add_le (q^2*P.coeff 0-r*q*P.coeff 1) (2*r^3*z)
  unfold plug
  omega

def center_base (u : ℕ) (t : Bool) := if t then first_fee 3 u else first_fee 2 u

theorem Center.site_fee (hc : Center P r q z) (h₃ : IsUnit (3:K[X]))
    (h : Beam I site val μ H P) {i : κ} (hi : i∈I) :
    («X»-C (site i))^(center_base (μ i) (center_mark site val r q i)) ∣ z := by
  let w := C (val i)
  let y := r+q*w
  by_cases ht : y.eval (site i)=0
  · have ht' : center_mark site val r q i=true := decide_eq_true ht
    rw [ht',center_base,if_pos rfl]
    have prime := prime_X_sub_C (site i)
    have no : IsCoprime («X»-C (site i)) q := by
      rw [prime.coprime_iff_not_dvd]
      intro hq
      have hr : «X»-C (site i) ∣ r := by
        have hy : «X»-C (site i) ∣ y := dvd_iff_isRoot.mpr ht
        simpa [y] using dvd_sub hy (dvd_mul_of_dvd_left hq w)
      exact prime.not_unit (hc.cop.isUnit_of_dvd' hq hr)
    have a := h.loc i hi 3
    rw [shift_top h.deg,hc.top] at a
    exact no.pow_left.dvd_of_dvd_mul_left a
  have ht' : center_mark site val r q i=false := decide_eq_false ht
  rw [ht',center_base,if_neg (by decide : ¬(false=true))]
  have co : IsCoprime («X»-C (site i)) y :=
    (prime_X_sub_C _).coprime_iff_not_dvd.mpr (fun e => ht (dvd_iff_isRoot.mp e))
  have cp : IsCoprime («X»-C (site i)) (3:K[X]) :=
    (isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)
  apply (cp.mul_right co).pow_left.dvd_of_dvd_mul_left (y:=3*y)
  have a := h.loc i hi 2
  rw [shift_mid h.deg,hc.mid,hc.top] at a
  convert a using 1
  unfold y w
  ring


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Finset
open scoped Classical
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d p w v D b L n l x : ℕ} {J : ι → Finset κ}

open Polynomial
variable {K : Type} [Field K] {P Q : K[X][X]} {site val : κ → K}

variable {r q z : K[X]}

def center_low (u : ℕ) (t : Bool) := if t then first_fee 0 u else first_fee 3 u

theorem Center.plug_fee (hc : Center P r q z) (h₃ : IsUnit (3:K[X]))
    (h : Beam I site val μ H P) {i : κ} (hi : i∈I) :
    («X»-C (site i))^(center_low (μ i) (center_mark site val r q i)) ∣ plug P r q z := by
  let w := C (val i)
  let y := r+q*w
  let X₀ := «X»-C (site i)
  let t := center_mark site val r q i
  have hz := hc.site_fee h₃ h hi
  have hv : X₀^t.toNat ∣ y := by
    by_cases ht : y.eval (site i)=0
    · have ht' : t=true := decide_eq_true ht
      rw [ht',Bool.toNat_true,pow_one]
      exact dvd_iff_isRoot.mpr ht
    have ht' : t=false := decide_eq_false ht
    simp [ht']
  have h₀ : center_low (μ i) t ≤ first_fee 0 (μ i) := by
    unfold center_low first_fee;split_ifs <;> omega
  have h₁ : center_low (μ i) t ≤ t.toNat + first_fee 1 (μ i) := by
    cases t <;> simp only [center_low,Bool.toNat_true,Bool.toNat_false,if_true,Bool.false_eq_true,
      if_false] <;> unfold first_fee <;>split_ifs <;> omega
  have h₂ : center_low (μ i) t ≤ t.toNat*3 + center_base (μ i) t := by
    cases t <;> simp only [center_low,center_base,Bool.toNat_true,Bool.toNat_false,if_true,
      Bool.false_eq_true,if_false] <;> unfold first_fee <;>split_ifs <;> omega
  rw [← hc.mov w h.deg]
  unfold plug
  refine dvd_add (dvd_sub ?_ ?_) ?_
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ h₀).trans (h.loc i hi 0)) _
  · rw [mul_right_comm]
    apply (pow_dvd_pow _ h₁).trans
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hv (h.loc i hi 1)) q
  · rw [mul_assoc]
    apply (pow_dvd_pow _ h₂).trans
    rw [pow_add,pow_mul]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hv 3) hz) _

structure Balanced (I : Finset κ) (μ : κ → ℕ) (H s : ℕ) (t : κ → Bool) : Prop where
  base : 4*132162 + (∑i∈I,center_base (μ i) (t i)) + s ≤ H
  low : 132162 + (∑i∈I,center_low (μ i) (t i)) ≤ H + 2*s

theorem Beam.balanced (h : Beam I site val μ H P) (hc : Center P r q z)
    (h₂ : IsUnit (2:K[X])) (h₃ : IsUnit (3:K[X])) (hp : P.coeff 3≠0)
    (hs : Set.InjOn site ↑I) (g : ι → K[X]) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ a∈Γ, (g a).natDegree ≤ 132162)
    (m : ∀ Δ ⊆ Γ, Γ.card ≤ Δ.card+1 →
      Limits I Δ (fun a => I.filter (fun i => (g a).eval (site i)=val i)) μ 4 H) :
    Balanced I μ H (center_width r q) (center_mark site val r q) := by
  have hz : z≠0 := right_ne_zero_of_mul (hc.top ▸ hp)
  have hn := h.plug_ne hc h₂ hp hs g hg hd m
  constructor
  · have ht := Sieve.product_bound hs hz (fun i hi => hc.site_fee h₃ h hi)
    have hh := hc.width h₃ hp h
    omega
  have ht := Sieve.product_bound hs hn (fun i hi => hc.plug_fee h₃ h hi)
  have hh := hc.level h₃ hp h
  omega


end Aster71.Plane.Cramer.Directions
end
end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Finset Cramer Koala29.Contact.Syl Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
variable {k : Type} [Field k] {A B : Form k} {ξ r : k} {m : ℕ}

theorem pick_above {P : Form k} (i j : ℕ) (h : degreeOf 1 P < j) : Aster71.Plane.QuadTaylor.Euler.Simple.pick P i j=0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  have := MvPolynomial.monomial_le_degreeOf 1 hu
  rw [if_neg (by omega)]

theorem attach_polar (P : PairPoly k) :
    polar k (Cubic.Fuss.attach k P) = C (C (algebraMap (Salt k) (Frozen k) P)) := by
  let φ := algebraMap (Salt k) (Frozen k)
  have he : (polar k).comp (Cubic.Fuss.attach k) = C.comp (C.comp φ) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [polar,Cubic.Fuss.attach,incl,φ]
    · fin_cases i <;> simp [polar,Cubic.Fuss.attach,φ]
  exact DFunLike.congr_fun he P

private theorem monomial (P : PairPoly k) (a b i j : ℕ) :
    ((polar k (Cubic.Fuss.attach k P * mx 0^a * mx 1^b)).coeff j).coeff i =
      if i=a ∧ j=b then algebraMap (Salt k) (Frozen k) P else 0 := by
  have hx : polar k (mx 0) = C «X» := by simp [polar]
  have hy : polar k (mx 1) = «X» := by simp [polar]
  rw [map_mul,map_mul,attach_polar,map_pow,map_pow,hx,hy,←map_pow,←map_mul,coeff_C_mul,coeff_X_pow]
  split <;> next hj =>
    by_cases hi : i=a <;> simp [hj,hi,coeff_X_pow]

theorem polar_pick (P : Form k) (i j : ℕ) :
    ((polar k P).coeff j).coeff i = algebraMap (Salt k) (Frozen k) (Aster71.Plane.QuadTaylor.Euler.Simple.pick P i j) := by
  conv_lhs => rw [Cubic.Fuss.reassemble P,map_sum,finsetSum_coeff,finsetSum_coeff]
  simp only [monomial]
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · intro u _ hu
    exact if_neg (fun h => hu (Prod.ext h.1.symm h.2.symm))
  · intro hm
    have hz : Aster71.Plane.QuadTaylor.Euler.Simple.pick P i j = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      exact if_neg fun h => hm (mem_image.mpr ⟨u,hu,Prod.ext h.1 h.2⟩)
    simp [hz]

theorem polar_drift (ξ r : k) (P : Form k) :
    polar k (drift ξ r P) = moved (incl k ξ) (incl k r) (polar k P) := by
  have he : (polar k).comp (drift ξ r) = (moved (incl k ξ) (incl k r)).comp (polar k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [drift,polar,moved_cast]
    · have hy : moved (incl k ξ) (incl k r) «X» = «X» + C (C (incl k r)) := by
        rw [moved_def,map_X,taylor_X]
      fin_cases i <;> simp [drift,polar,moved_cast,hy,taylor_X]
  exact DFunLike.congr_fun he P

theorem drift_pick (P : Form k) (ξ r : k) (i j : ℕ) :
    ((moved (incl k ξ) (incl k r) (polar k P)).coeff j).coeff i =
      algebraMap (Salt k) (Frozen k) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r P) i j) := by
  rw [←polar_drift,polar_pick]

theorem origin_coeffs (ht : mc («X»-C ξ)^m ∣ tube ξ r (law A B)) :
    (∀j,j+1<m → Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j=0) ∧
    (∀j,j<m → Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 0 j=0) ∧
    (∀j,j+1<m → Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 j=Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 (j+1)) := by
  obtain ⟨ha,_,he⟩ := center_contact_pow ht
  have hinj := IsFractionRing.injective (Salt k) (Frozen k)
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · have h := X_pow_dvd_iff.mp (ha j) 0 (by omega)
    rw [drift_pick] at h
    exact hinj (h.trans (map_zero _).symm)
  · have hh := he (by omega) (j+1)
    rw [coeff_sub,coeff_C_mul,coeff_X_mul] at hh
    have h := X_pow_dvd_iff.mp hh 0 (by omega)
    rw [coeff_sub,coeff_X_mul_zero,drift_pick,zero_sub,neg_eq_zero] at h
    exact hinj (h.trans (map_zero _).symm)
  · have hh := he (by omega) (j+1)
    rw [coeff_sub,coeff_C_mul,coeff_X_mul] at hh
    have h := X_pow_dvd_iff.mp hh (0+1) (by omega)
    rw [coeff_sub,coeff_X_mul,drift_pick,drift_pick,sub_eq_zero] at h
    exact hinj h.symm

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D N : Form k} {ξ r : k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

theorem undo (ξ r : k) (F : Form k) : drift (-ξ) (-r) (drift ξ r F) = F := by
  have he : (drift (-ξ) (-r)).comp (drift ξ r) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [drift]
    · fin_cases i <;> simp [drift]
  exact DFunLike.congr_fun he F

theorem together (h : IsRelPrime A B) (hA : mx 0 ∣ drift ξ r A)
    (hB : mx 0 ∣ drift ξ r B) : False := by
  have ha := map_dvd (drift (-ξ) (-r)) hA
  have hb := map_dvd (drift (-ξ) (-r)) hB
  rw [undo] at ha hb
  have hu := (h ha hb).map (drift ξ r)
  have hx : drift ξ r (drift (-ξ) (-r) (mx 0)) = mx 0 := by simp [drift]
  rw [hx] at hu
  exact MvPolynomial.prime_X.not_unit hu

theorem narrow_drift (ξ r : k) (h : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) : Aster71.Plane.QuadTaylor.Euler.Simple.narrow (drift ξ r A) :=
  ⟨(drift_degree ..).trans h.1,(drift_degree ..).trans h.2⟩

theorem face (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) :
    let a := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3
    let b := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4
    let c := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 3
    (a≠0 ∨ b≠0) ∧
    (∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D<4 ∧
      ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j=(if j=2 then a else 0)+(if j=3 then c else 0) := by
  have hA : degreeOf 1 (drift ξ r A) ≤ 4 :=
    (drift_degree ..).trans (by omega)
  have hB : degreeOf 1 (drift ξ r B) ≤ 3 :=
    (drift_degree ..).trans (by omega)
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hb₀ (j : ℕ) : Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 0 j=0 := by
    by_cases hj : j<4
    · exact hb j hj
    exact pick_above 0 j (by omega)
  obtain ⟨D,hD,hN,hdeg,hp⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.den.2) hb₀
  refine ⟨?_,?_,D,hD,hN,(hdeg 1).trans_lt (by omega),?_⟩
  · by_contra! hz
    have ha₀ (j : ℕ) : Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j=0 := by
      by_cases hj : j<3
      · exact ha j (by omega)
      by_cases hj' : 4<j
      · exact pick_above 0 j (by omega)
      rcases (by omega : j=3 ∨ j=4) with rfl|rfl
      · exact hz.1
      · exact hz.2
    obtain ⟨E,hE,_⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.num.2) ha₀
    exact together h.reduced ⟨E,hE⟩ ⟨D,hD⟩
  · intro j
    by_cases hj : j=3
    · simp [hj]
    by_cases hj' : j=4
    · simp [hj']
    rw [if_neg hj,if_neg hj',zero_add]
    by_cases hl : j<3
    · exact ha j (by omega)
    exact pick_above 0 j (by omega)
  · intro j
    rw [hp]
    by_cases hj : j=2
    · subst j
      simpa using he 2 Dp
    by_cases hj' : j=3
    · simp [hj']
    rw [if_neg hj,if_neg hj',zero_add,zero_add]
    by_cases hl : j<2
    · rw [he j (by omega)]
      exact ha (j+1) (by omega)
    exact pick_above 1 j (by omega)

theorem face_value (N : Form k) {a b : PairPoly k}
    (hN : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0))
    (s t : k) (f : k[X]) :
    (applyTo f s t N).coeff 0 =
      f.coeff 0 ^ 3 * (ev ![s,t] a + ev ![s,t] b * f.coeff 0) := by
  let L : Finset (ℕ×ℕ) := insert (0,3) (insert (0,4) (bounds N))
  rw [collect _ _ _ _ (show bounds N ⊆ L from fun _ h => mem_insert_of_mem
        (mem_insert_of_mem h)),finsetSum_coeff]
  let F (u : ℕ×ℕ) := (C (ev ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick N u.1 u.2)) * («X»^u.1 * f^u.2)).coeff 0
  change ∑ u∈L,F u=_
  have hs : ({(0,3),(0,4)} : Finset (ℕ×ℕ)) ⊆ L := by simp [L]
  have hr : ∑ u∈L,F u = ∑ u∈({(0,3),(0,4)} : Finset (ℕ×ℕ)),F u := by
    symm
    refine sum_subset hs fun u _ hu => ?_
    unfold F
    rw [coeff_C_mul,coeff_X_pow_mul']
    by_cases hz : u.1=0
    · have ht : u.2≠3 ∧ u.2≠4 := by
        exact ⟨fun h => hu (mem_insert.mpr (.inl (Prod.ext hz h))),
          fun h => hu (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext hz h))))⟩
      simp [hz,hN,ht.1,ht.2]
    simp [hz]
  rw [hr]
  have hpow (j : ℕ) : (f^j).coeff 0 = f.coeff 0 ^ j := map_pow constantCoeff f j
  simp [F,hN,coeff_C_mul,hpow]
  <;>ring

theorem drift_flow (h : Firm Γ g S T I site value A B) (hD : drift ξ r B=mx 0*D)
    (z : k) (hz : z∈Γ) :
    let f := taylor ξ (g z)-C r
    applyTo f (S z) (T z) (drift ξ r A) = applyTo f (S z) (T z) D * Euler.theta f := by
  have he := h.equation z hz
  change First.sample (S z) (T z) (g z) A =
    First.sample (S z) (T z) (g z) B * (g z).derivative at he
  dsimp only
  rw [drift_sample,he,taylor_mul,taylor_derivative,←drift_sample ξ r,hD,map_mul]
  have hx : applyTo (taylor ξ (g z)-C r) (S z) (T z) (mx 0) = «X» := by simp [applyTo]
  rw [hx,Euler.theta,derivative_sub,derivative_C,sub_zero]
  ring

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
end
section
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor.Res
open Finset MvPolynomial Free Simple
variable {k ι : Type} [Field k]

variable {t : Stage ι k} {n : ℕ} {F G «Z» W : ι → Polynomial k}
def Fit (t : Stage ι k) (n : ℕ) (F : ι → Polynomial k) : Prop :=
    ∀ i<n, t.Track (bill i) (fun z => (F z).coeff i)

theorem Fit.mul (hf : Fit t n F) (hg : Fit t n G) :
    Fit t n (fun z => F z * G z) := by
  intro i hi
  simp only [Polynomial.coeff_mul]
  refine Stage.track_sum (F:=fun (u : ℕ×ℕ) z => (F z).coeff u.1*(G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  apply ((hf u.1 (by omega)).mul (hg u.2 (by omega))).raise
  rw [←he]
  exact price_add _ _

theorem Fit.sub (hf : Fit t n F) (hg : Fit t n G) :
    Fit t n (fun z => F z - G z) := by
  intro i hi
  apply ((hf i hi).add ((hg i hi).scale (-1))).like
  intro z _
  rw [Polynomial.coeff_sub]
  ring

theorem Fit.const (P : Polynomial k) : Fit t n (fun _ => P) :=
  fun i _ => t.const _ (P.coeff i)

theorem Fit.pow (hf : Fit t n F) (j : ℕ) : Fit t n (fun z => F z ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using (Fit.const (t:=t) (n:=n) 1)
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem Fit.theta (hf : Fit t n F) : Fit t n (fun z => Euler.theta (F z)) := by
  intro i hi
  simpa only [theta_coeff] using (hf i hi).scale (i:k)

theorem Fit.quadratic (hf : Fit t n F) (hg : Fit t n G)
    (hF : ∀z∈t.labels,(F z).coeff 0 = 0) (hG : ∀z∈t.labels,(G z).coeff 0=0) :
    t.Track (hold n) (fun z => (F z * G z).coeff n) := by
  simp only [Polynomial.coeff_mul]
  refine Stage.track_sum (F:=fun (u : ℕ×ℕ) z => (F z).coeff u.1*(G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases hl : u.1=0
  · exact (t.zero _).like fun z hz => by rw [hl,hF _ hz,zero_mul]
  by_cases hr : u.2=0
  · exact (t.zero _).like fun z hz => by rw [hr,hG _ hz,mul_zero]
  exact ((hf u.1 (by omega)).mul (hg u.2 (by omega))).raise
    (hold_add (by omega) (by omega) he)

theorem Fit.shift (hf : Fit t n F) {i e : ℕ} (hi : 0 < i) (he : e≤15)
    (h₀ : 0∈t.J) {b : PairPoly k} (hb : ∀j, degreeOf j b ≤ 1) :
    t.Track (hold n) (fun z => (-eval (t.x z) b / eval (t.x z) (t.factor 0))^e *
      (Polynomial.X^i * F z).coeff n) := by
  by_cases h : i≤n
  · have hpow := single t (n:=e) h₀ ((-b)^e) (fun j => (degreeOf_pow_le ..).trans (by
      rw [degreeOf_neg]
      simpa only [mul_one] using Nat.mul_le_mul_left e (hb j)))
    apply ((hpow.mul (hf (n-i) (by omega))).raise (hold_step hi he h)).like
    intro z _
    rw [map_pow,map_neg,div_pow,Polynomial.coeff_X_pow_mul',if_pos h]
  exact (t.zero _).like fun z _ => by rw [Polynomial.coeff_X_pow_mul',if_neg h,mul_zero]

theorem divide {f : ι → k} (hf : t.Track (hold n) f) (hn : 0<n) (hj : n∈t.J)
    {U : PairPoly k} (hU : ∀i, degreeOf i U ≤ 1) :
    t.Track (bill n) (fun z => eval (t.x z) U * f z / eval (t.x z) (t.factor n)) := by
  have h := (single t hj U hU).mul hf
  rw [show slot n 1+hold n=bill n by
    unfold hold bill; rw [split_factor hn]; change slot n 1 + _ = _ + (_ + slot n 1); ac_rfl] at h
  apply h.like
  intro z _
  rw [pow_one,div_mul_eq_mul_div]

theorem Fit.part (hZ : Fit t n «Z») (hW : Fit t n W)
    (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1) (h₀ : ∀z∈t.labels,(W z).coeff 0=0) (j : ℕ) :
    t.Track (hold n) (fun z => Tensor.part n j («Z» z) (W z)) := by
  refine ((hZ.pow j).sub (Fit.const 1)).quadratic hW ?_ h₀
  intro z hz
  change Polynomial.constantCoeff («Z» z^j-1)=0
  simp only [map_sub,map_pow,map_one,show Polynomial.constantCoeff («Z» z)=1 from h₁ z hz,one_pow,sub_self]

theorem Fit.upper (hZ : Fit t n «Z») (hW : Fit t n W)
    {P : Four k} (hP : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) {m : ℕ} (hm : m≤15)
    (h₀ : 0∈t.J) {b : PairPoly k} (hb : ∀i, degreeOf i b ≤ 1) (hn : 0<n) (hj : n∈t.J) :
    t.Track (bill n) (fun z =>
      (Tensor.upper P m (t.x z 0) (t.x z 1) (-eval (t.x z) b / eval (t.x z) (t.factor 0))
        («Z» z) * W z).coeff n / eval (t.x z) (t.factor n)) := by
  simp only [Tensor.upper,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.sum_div]
  refine Stage.track_sum (F:= fun (u : ℕ×ℕ) z =>
    (Polynomial.C (eval ![t.x z 0,t.x z 1] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P u.1 u.2)) *
      (Polynomial.C ((-eval (t.x z) b / eval (t.x z) (t.factor 0))^(m-u.2)) *
        (Polynomial.X^u.1 * («Z» z)^u.2)) * W z).coeff n / eval (t.x z) (t.factor n)) ?_
  intro u hu
  have h := ((hZ.pow u.2).mul hW).shift (high_pos hu) (e:=m-u.2) (by omega) h₀ hb
  apply (divide h hn hj (pick_bound hP u.1 u.2)).like
  intro z _
  have hx : ![t.x z 0,t.x z 1] = t.x z := by funext i; fin_cases i <;> rfl
  rw [hx,mul_assoc,mul_assoc,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]

theorem diff {f g : ι → k} (hf : t.Track (bill n) f) (hg : t.Track (bill n) g) :
    t.Track (bill n) (fun z => f z - g z) := by
  apply (hf.add (hg.scale (-1))).like
  intro z _
  ring

theorem solve_step (hZ : Fit t n «Z») (h₁ : ∀z∈t.labels,(«Z» z).coeff 0 = 1)
    {D N : Four k} {d : ℕ} (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hd₁₅ : d≤15)
    {b c : PairPoly k} (hb : ∀i,degreeOf i b ≤ 1) (hc : ∀i,degreeOf i c ≤ 1)
    (h₀ : 0∈t.J) (hp : 0<n) (hj : n∈t.J)
    (he : ∀z∈t.labels, let s := t.x z 0; let u := t.x z 1
      let τ := -eval (t.x z) b / eval (t.x z) (t.factor 0)
      eval (t.x z) (t.factor n) * («Z» z).coeff n =
        (upper D (d-1) s u τ («Z» z) * theta («Z» z)).coeff n -
          (upper N d s u τ («Z» z) * 1).coeff n +
        eval (t.x z) c * part n (d-1) («Z» z) (theta («Z» z)) -
        eval (t.x z) b * part n (d-2) («Z» z) (theta («Z» z)) -
        eval (t.x z) b * part n (d-1) («Z» z) («Z» z-1)) :
    t.Track (bill n) (fun z => («Z» z).coeff n) := by
  have hD := hZ.upper hZ.theta hd (m:=d-1) (by omega) h₀ hb hp hj
  have hN := hZ.upper (Fit.const 1) hn hd₁₅ h₀ hb hp hj
  have hθ (z : ι) (_ : z∈t.labels) : (theta («Z» z)).coeff 0=0 := by simp [theta_coeff]
  have hq (z : ι) (hz : z∈t.labels) : («Z» z-1).coeff 0=0 := by simp [h₁ z hz]
  have hu := divide (hZ.part hZ.theta h₁ hθ (d-1)) hp hj hc
  have hv := divide (hZ.part hZ.theta h₁ hθ (d-2)) hp hj hb
  have hw := divide (hZ.part (hZ.sub (Fit.const 1)) h₁ hq (d-1)) hp hj hb
  apply (diff (diff ((diff hD hN).add hu) hv) hw).like
  intro z hz
  rw [←sub_div,←add_div,←sub_div,←sub_div]
  exact ((eq_div_iff (t.live z hz n hj)).mpr ((mul_comm ..).trans (he z hz)))

end Aster71.Plane.QuadTaylor.Euler.Tensor.Res
end
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor.Res
open Finset MvPolynomial Free Simple
open Aster71.Plane.Cubic.Grid.Arc
open scoped Classical
variable {k ι : Type} [Field k] {Γ : Finset ι} {δ : ι → Polynomial k}

private theorem rebox {M n r J : ℕ} (hm : M≤28*n) (hr : r=n/J) :
    (![M+1,M+1,0,r] : Rect) ≤ ![28*(n+1),28*(n+1),0,n/J] := by
  intro i
  fin_cases i <;> simp [hr] <;> omega

private theorem compact (t : Stage ι k) («Z» : ι → Polynomial k)
    (a b : PairPoly k) (ha : ∀i,degreeOf i a ≤ 1) (hb : ∀i,degreeOf i b ≤ 1)
    (hJ : 1 ≤ t.index) (hR : t.J = range 132163)
    (hab : ∀z∈t.labels,eval (t.x z) a ≠ 0 ∧ eval (t.x z) b ≠ 0)
    (hZ : ∀z, «Z» z = Polynomial.C (-eval (t.x z) b / eval (t.x z) a) * δ z)
    (hall : ∀n≤132162,t.Track (bill n) (fun z => («Z» z).coeff n)) :
    ∀ n≤132162, ∃ (W : Wide k) (P : ℕ → Wide k),
      sizes W ≤ ![28*(n+1),28*(n+1),0,n/t.index] ∧
      (∀j≤n, sizes (P j) ≤ ![28*(n+1),28*(n+1),0,n/t.index]) ∧
      ∀z∈t.labels,eval (point (t.x z) (t.param z)) W ≠ 0 ∧ ∀j≤n,
        eval (point (t.x z) (t.param z)) (P j) =
        eval (point (t.x z) (t.param z)) W * (δ z).coeff j := by
  intro n hl
  have hdeg : t.bill (bill n) ≤ 28*n := by
    rw [Table.bill,hR]
    exact total_bill hl
  have fit (j : ℕ) (hj : j≤n) : t.Track (bill n) (fun z => («Z» z).coeff j) :=
    (hall j (hj.trans hl)).raise (price_mono hj)
  have hidx : bill n t.index = n/t.index := by
    simp only [bill,Pi.add_apply,slot,if_neg (show t.index ≠ 0 by omega),zero_add,full]
  have hbox := rebox hdeg hidx
  choose! P hP hv using fun j hj => (fit j hj).represent
  have hden : sizes (embed (t.den (bill n))) ≤
      ![t.bill (bill n),t.bill (bill n),0,bill n t.index] := by
    refine (embed_size (t.degree_den _)).trans ?_
    intro i; fin_cases i <;> simp
  refine ⟨embed b * embed (t.den (bill n)),fun j => embed (-a) * P j,
    (mul_size hden hb).trans hbox,
    fun j hj => (mul_size (hP j hj) (fun i => by rw [degreeOf_neg]; exact ha i)).trans hbox,
    fun z hz => ?_⟩
  rw [map_mul,embed_read,embed_read]
  refine ⟨mul_ne_zero (hab z hz).2 (t.den_ne _ z hz),fun j hj => ?_⟩
  rw [map_mul,embed_read,map_neg,hv j hj z hz,hZ z,Polynomial.coeff_C_mul]
  have hx : -eval (t.x z) b / eval (t.x z) a * eval (t.x z) a = -eval (t.x z) b :=
    div_mul_cancel₀ _ (hab z hz).1
  linear_combination -eval (t.x z) (t.den (bill n)) * (δ z).coeff j * hx

theorem packet (S T : ι → k)
    (D N : Four k) (d : ℕ) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    (a b c : PairPoly k)
    (ha : ∀ i, degreeOf i a ≤ 1) (hb : ∀ i, degreeOf i b ≤ 1) (hc : ∀ i, degreeOf i c ≤ 1)
    (h0 : ∀z∈Γ,(δ z).coeff 0 = -eval ![S z,T z] a / eval ![S z,T z] b)
    (hab : ∀z∈Γ,eval ![S z,T z] a ≠ 0 ∧ eval ![S z,T z] b ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    (J : ℕ) (hJ : 1≤J)
    (hreg : ∀z∈Γ,∀j : ℕ,1≤j → j≤132162 → j≠J →
      ((j:k)+1)*eval ![S z,T z] b - (j:k)*eval ![S z,T z] c ≠ 0)
    (hd₂ : 2≤d) (hd₁₅ : d≤15) :
    let τ := fun z => -eval ![S z,T z] b / eval ![S z,T z] a
    let v := fun z => (Polynomial.C (τ z) * δ z).coeff J
    ∀ n≤132162, ∃ (W : Wide k) (P : ℕ → Wide k),
      sizes W ≤ ![28*(n+1),28*(n+1),0,n/J] ∧
      (∀j≤n, sizes (P j) ≤ ![28*(n+1),28*(n+1),0,n/J]) ∧
      ∀z∈Γ,eval (point ![S z,T z] (v z)) W ≠ 0 ∧ ∀j≤n,
        eval (point ![S z,T z] (v z)) (P j) =
        eval (point ![S z,T z] (v z)) W * (δ z).coeff j := by
  let τ (z : ι) := -eval ![S z,T z] b / eval ![S z,T z] a
  let «Z» (z : ι) := Polynomial.C (τ z) * δ z
  let f (j : ℕ) := if j=0 then a else if j=J then b else C ((j:k)+1)*b - C (j:k)*c
  have hw (j : ℕ) (i : Fin 2) : degreeOf i (f j) ≤ 1 := by
    unfold f
    split
    · exact ha i
    split
    · exact hb i
    exact (degreeOf_sub_le ..).trans (max_le ((degreeOf_C_mul_le ..).trans (hb i))
      ((degreeOf_C_mul_le ..).trans (hc i)))
  have hf (z : ι) (n : ℕ) (hp : 0<n) (hne : n≠J) :
      eval ![S z,T z] (f n) =
        ((n:k)+1)*eval ![S z,T z] b - (n:k)*eval ![S z,T z] c := by
    simp only [f,if_neg (Nat.ne_of_gt hp),if_neg hne,map_sub,map_mul,eval_C]
  let t : Stage ι k := ⟨⟨Γ,fun z => ![S z,T z],range 132163,f,fun j _ => hw j,
    fun z hz j hj => by
      by_cases hp : j=0
      · simpa only [f,hp,ite_true] using (hab z hz).1
      by_cases hnJ : j=J
      · simpa only [f,if_neg hp,if_pos hnJ] using (hab z hz).2
      rw [hf z j (Nat.pos_of_ne_zero hp) hnJ]
      exact hreg z hz j (Nat.pos_of_ne_zero hp) (Nat.le_of_lt_succ (mem_range.mp hj)) hnJ⟩,J,fun z => («Z» z).coeff J⟩
  have hτ (z : ι) (hz : z∈Γ) : τ z * eval ![S z,T z] a = -eval ![S z,T z] b :=
    div_mul_cancel₀ _ (hab z hz).1
  have h₁ (z : ι) (hz : z∈t.labels) : («Z» z).coeff 0 = 1 := by
    have hx := hab z hz
    rw [show «Z» z = Polynomial.C (τ z) * δ z from rfl, Polynomial.coeff_C_mul,h0 z hz]
    unfold τ
    field_simp [hx.1,hx.2]
  have hall (n : ℕ) (hl : n≤132162) :
      t.Track (bill n) (fun z => («Z» z).coeff n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn₀ : n=0
      · subst n
        exact (t.const _ 1).like h₁
      by_cases hnJ : n=J
      · subst n; exact t.free hJ
      have hp := Nat.pos_of_ne_zero hn₀
      have hi : Fit t n «Z» := fun i hi => ih i hi (by omega)
      apply solve_step hi h₁ hd hn hd₁₅ hb hc (show 0∈range 132163 by simp) hp
        (show n∈range 132163 from mem_range.mpr (by omega))
      intro z hz
      have hnorm := normalize hd₂ hD hN hD0 hN0 (hτ z hz) (f:=δ z) («Z»:=«Z» z) rfl
      have hdv := dvd_mul_of_dvd_right (he z hz) (Polynomial.C (τ z ^ d))
      rw [hnorm] at hdv
      have hread := read_step hp (d:=d) (Polynomial.X_pow_dvd_iff.mp hdv n (by omega))
      rw [←hf z n hp hnJ] at hread
      exact hread
  exact compact (δ:=δ) t «Z» a b ha hb hJ rfl hab (fun _ => rfl) hall

end Aster71.Plane.QuadTaylor.Euler.Tensor.Res
end
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Tensor
open Finset MvPolynomial Free Simple
open scoped Classical
variable {k ι : Type} [Field k] {Γ : Finset ι} {δ : ι → Polynomial k}

theorem packet (S T : ι → k)
    (D N : Four k) (d : ℕ) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    (a b c : PairPoly k)
    (ha : ∀ i, degreeOf i a ≤ 1) (hb : ∀ i, degreeOf i b ≤ 1) (hc : ∀ i, degreeOf i c ≤ 1)
    (h0 : ∀z∈Γ,(δ z).coeff 0 = -eval ![S z,T z] a / eval ![S z,T z] b)
    (hab : ∀z∈Γ,eval ![S z,T z] a ≠ 0 ∧ eval ![S z,T z] b ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    (hreg : ∀z∈Γ,∀j : ℕ,1≤j → j≤132162 →
      ((j:k)+1)*eval ![S z,T z] b - (j:k)*eval ![S z,T z] c ≠ 0)
    (hd₂ : 2≤d) (hd₁₅ : d≤15) :
    ∀ n≤132162, ∃ (W : PairPoly k) (P : ℕ → PairPoly k),
      (∀i, degreeOf i W ≤ 28*(n+1)) ∧
      (∀j≤n, ∀i, degreeOf i (P j) ≤ 28*(n+1)) ∧
      ∀z∈Γ,eval ![S z,T z] W ≠ 0 ∧ ∀j≤n,
        eval ![S z,T z] (P j) = eval ![S z,T z] W * (δ z).coeff j := by
  let f (j : ℕ) := if j=0 then a else C ((j:k)+1)*b - C (j:k)*c
  have hw (j : ℕ) (i : Fin 2) : degreeOf i (f j) ≤ 1 := by
    unfold f
    split
    · exact ha i
    exact (degreeOf_sub_le ..).trans (max_le ((degreeOf_C_mul_le ..).trans (hb i))
      ((degreeOf_C_mul_le ..).trans (hc i)))
  have hf (z : ι) (n : ℕ) (hp : 0<n) :
      eval ![S z,T z] (f n) =
        ((n:k)+1)*eval ![S z,T z] b - (n:k)*eval ![S z,T z] c := by
    simp only [f,if_neg (Nat.ne_of_gt hp),map_sub,map_mul,eval_C]
  let t : Table ι k := ⟨Γ,fun z => ![S z,T z],range 132163,f,fun j _ => hw j,
    fun z hz j hj => by
      by_cases hp : j=0
      · simpa only [f,hp,ite_true] using (hab z hz).1
      rw [hf z j (Nat.pos_of_ne_zero hp)]
      exact hreg z hz j (Nat.pos_of_ne_zero hp) (Nat.le_of_lt_succ (mem_range.mp hj))⟩
  let τ (z : ι) := -eval ![S z,T z] b / eval ![S z,T z] a
  let «Z» (z : ι) := Polynomial.C (τ z) * δ z
  have hτ (z : ι) (hz : z∈Γ) : τ z * eval ![S z,T z] a = -eval ![S z,T z] b :=
    div_mul_cancel₀ _ (hab z hz).1
  have h₁ (z : ι) (hz : z∈t.labels) : («Z» z).coeff 0 = 1 := by
    have hx := hab z hz
    rw [show «Z» z = Polynomial.C (τ z) * δ z from rfl, Polynomial.coeff_C_mul,h0 z hz]
    unfold τ
    field_simp [hx.1,hx.2]
  have hall (n : ℕ) (hl : n≤132162) :
      t.Can (bill n) (fun z => («Z» z).coeff n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn₀ : n=0
      · subst n
        exact (t.const _ 1).like h₁
      have hp := Nat.pos_of_ne_zero hn₀
      have hi : Fit t n «Z» := fun i hi => ih i hi (by omega)
      apply solve_step hi h₁ hd hn hd₁₅ hb hc (show 0∈range 132163 by simp) hp
        (show n∈range 132163 from mem_range.mpr (by omega))
      intro z hz
      have hnorm := normalize hd₂ hD hN hD0 hN0 (hτ z hz) (f:=δ z) («Z»:=«Z» z) rfl
      have hdv := dvd_mul_of_dvd_right (he z hz) (Polynomial.C (τ z ^ d))
      rw [hnorm] at hdv
      have hread := read_step hp (d:=d) (Polynomial.X_pow_dvd_iff.mp hdv n (by omega))
      rw [←hf z n hp] at hread
      exact hread
  intro n hl
  have hdeg : t.bill (bill n) ≤ 28*n := total_bill hl
  have fit (j : ℕ) (hj : j≤n) : t.Can (bill n) (fun z => («Z» z).coeff j) :=
    (hall j (hj.trans hl)).raise (price_mono hj)
  unfold Table.Can at fit
  choose! P hP hv using fit
  refine ⟨b*t.den (bill n),fun j => -a*P j,fun i => (degreeOf_mul_le ..).trans ?_,
    fun j hj i => (degreeOf_mul_le ..).trans ?_,fun z hz => ?_⟩
  · exact (Nat.add_le_add (hb i) ((t.degree_den _ i).trans hdeg)).trans (by omega)
  · rw [degreeOf_neg]
    exact (Nat.add_le_add (ha i) ((hP j hj i).trans hdeg)).trans (by omega)
  · rw [map_mul]
    refine ⟨mul_ne_zero (hab z hz).2 (t.den_ne _ z hz),fun j hj => ?_⟩
    have hx : eval ![S z,T z] (P j) =
        eval ![S z,T z] (t.den (bill n)) * («Z» z).coeff j := hv j hj z hz
    rw [map_mul,map_neg,hx,show «Z» z = Polynomial.C (τ z) * δ z from rfl,Polynomial.coeff_C_mul]
    linear_combination -eval ![S z,T z] (t.den (bill n)) * (δ z).coeff j * (hτ z hz)
end Aster71.Plane.QuadTaylor.Euler.Tensor
end
end
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.Cubic.Grid
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι α : Type} [Field k] {Γ : Finset ι} {δ : ι → Polynomial k}
  {I : Finset α} {site value : α → k}

theorem Chart.euler_shift (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (d : ℕ) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    (a b c : PairPoly k)
    (ha : ∀ i, degreeOf i a ≤ 1) (hb : ∀ i, degreeOf i b ≤ 1) (hc : ∀ i, degreeOf i c ≤ 1)
    (h0 : ∀z∈Γ,(δ z).coeff 0 = -eval ![S z,T z] a / eval ![S z,T z] b)
    (hab : ∀z∈Γ,eval ![S z,T z] a ≠ 0 ∧ eval ![S z,T z] b ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    (hreg : ∀z∈Γ,∀j : ℕ,1≤j → j≤132162 →
      ((j:k)+1)*eval ![S z,T z] b - (j:k)*eval ![S z,T z] c ≠ 0)
    (hd₂ : 2≤d) (hd₁₅ : d≤15) :
    Γ.card ≤ 2*(2*194310)^2*14^2 := by
  let A : Arc.Rect := ![14,14,1,1]
  have pos : ∀ i, 0 < A i := by intro i; fin_cases i <;> simp [A]
  let ψ : ι → Arc.Wide k →ₐ[k] k := fun z =>
    { toRingHom := eval ![S z,T z,0,0], commutes' := fun r => eval_C _ }
  let r : Fin 2 → Fin 4 := ![0,1]
  have hr : Function.Injective r := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r]
  let lift : PairPoly k →ₐ[k] Arc.Wide k := rename r
  have read (z : ι) (F : PairPoly k) : ψ z (lift F) = eval ![S z,T z] F := by
    change eval ![S z,T z,0,0] (rename r F) = _
    rw [eval_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  have size {F : PairPoly k} {n : ℕ} (hF : ∀i,degreeOf i F≤28*(n+1)) :
      lift F ∈ Arc.room k (fun i => A i * (2*(n+1))) := by
    refine Arc.mem_room.mpr fun i => ?_
    change degreeOf i (rename r F) ≤ A i * (2*(n+1))
    by_cases hx : degreeOf i (rename r F)=0
    · omega
    obtain ⟨j,_,rfl⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hx)
    rw [degreeOf_rename_of_injective hr]
    have : A (r j) = 14 := by fin_cases j <;> rfl
    rw [this]
    exact (hF j).trans (by omega)
  have hp : Generic.Budget.Covers (Generic.Budget.fast (Arc.levels k A pos)) Γ ψ δ := by
    intro n hl
    obtain ⟨W,P,hW,hP,hv⟩ := Tensor.packet S T D N d hd hn hD hN a b c ha hb hc h0 hab he
      hD0 hN0 hreg hd₂ hd₁₅ n hl
    refine ⟨lift W,fun j => lift (P j),size hW,fun j hj => size (hP j hj), fun z hz => ?_⟩
    simp only [read]
    exact hv z hz
  have hf : Arc.sizes («X» 2 : Arc.Wide k) ≤ ![0,0,1,0] := by
    intro i; fin_cases i <;> simp [Arc.sizes,degreeOf_X]
  have hg : Arc.sizes («X» 3 : Arc.Wide k) ≤ ![0,0,0,1] := by
    intro i; fin_cases i <;> simp [Arc.sizes,degreeOf_X]
  have rel : IsRelPrime («X» 2 : Arc.Wide k) («X» 3) := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨Q,hQ⟩
    have hz := hg 2
    change degreeOf 2 («X» 3 : Arc.Wide k) ≤ 0 at hz
    have hnz : Q ≠ 0 := by
      intro hq
      rw [hq,mul_zero] at hQ
      exact X_ne_zero _ hQ
    rw [hQ,degreeOf_mul_eq (X_ne_zero _) hnz,degreeOf_X] at hz
    simp at hz
  exact (Arc.project A pos _ _ (X_ne_zero _) (X_ne_zero _) rel hf hg h.hN h.hA h.overlap
    h.hs h.hz h.hd h.hi hp (fun _ _ => eval_X ..) (fun _ _ => eval_X ..)).trans
    (le_of_eq (by simp [A,Arc.mix]))

end Aster71.Plane.Cubic.Grid
end
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 8500
noncomputable section
namespace Aster71.Plane.Cubic.Grid
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
open QuadTaylor.Euler.Tensor.Res
variable {k ι α : Type} [Field k] {Γ : Finset ι} {δ : ι → Polynomial k}
  {I : Finset α} {site value : α → k}

theorem Chart.euler_one (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (d : ℕ) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    (a b c : PairPoly k)
    (ha : ∀ i, degreeOf i a ≤ 1) (hb : ∀ i, degreeOf i b ≤ 1) (hc : ∀ i, degreeOf i c ≤ 1)
    (h0 : ∀z∈Γ,(δ z).coeff 0 = -eval ![S z,T z] a / eval ![S z,T z] b)
    (hab : ∀z∈Γ,eval ![S z,T z] a ≠ 0 ∧ eval ![S z,T z] b ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    (J : ℕ) (hJ : 1≤J) (hJ' : J≤132162)
    (hnz : C ((J:k)+1)*b-C (J:k)*c ≠ 0)
    (hz : ∀z∈Γ, ((J:k)+1)*eval ![S z,T z] b - (J:k)*eval ![S z,T z] c = 0)
    (hreg : ∀z∈Γ,∀j : ℕ,1≤j → j≤132162 → j≠J →
      ((j:k)+1)*eval ![S z,T z] b - (j:k)*eval ![S z,T z] c ≠ 0)
    (hd₂ : 2≤d) (hd₁₅ : d≤15) :
    Γ.card * J ≤ 2*(2*194310)^2*28 := by
  let A : Arc.Rect := ![14,14,1,1]
  have pos : ∀ i, 0 < A i := by intro i; fin_cases i <;> simp [A]
  let H := C ((J:k)+1)*b-C (J:k)*c
  have hH (i : Fin 2) : degreeOf i H ≤ 1 :=
    (degreeOf_sub_le ..).trans (max_le ((degreeOf_C_mul_le ..).trans (hb i))
      ((degreeOf_C_mul_le ..).trans (hc i)))
  let τ (z : ι) := -eval ![S z,T z] b / eval ![S z,T z] a
  let v (z : ι) := (Polynomial.C (τ z) * δ z).coeff J
  let ψ : ι → Arc.Wide k →ₐ[k] k := fun z =>
    { toRingHom := eval (point ![S z,T z] (v z)), commutes' := fun r => eval_C _ }
  have size {F : Arc.Wide k} {n : ℕ}
      (hF : Arc.sizes F ≤ ![28*(n+1),28*(n+1),0,n/J]) :
      F ∈ (Arc.stride k A pos J hJ).W (2*(n+1)) := by
    refine Arc.mem_room.mpr (hF.trans ?_)
    intro i
    change _ ≤ if i=3 then 2*(n+1)/J else A i*(2*(n+1))
    fin_cases i
    · change 28*(n+1)≤14*(2*(n+1));omega
    · change 28*(n+1)≤14*(2*(n+1));omega
    · exact Nat.zero_le _
    · exact Nat.div_le_div_right (by omega : n≤2*(n+1))
  have hp : Generic.Budget.Covers (Generic.Budget.fast (Arc.stride k A pos J hJ)) Γ ψ δ := by
    intro n hl
    obtain ⟨W,P,hW,hP,hv⟩ := Tensor.Res.packet S T D N d hd hn hD hN a b c ha hb hc h0 hab he
      hD0 hN0 J hJ hreg hd₂ hd₁₅ n hl
    exact ⟨W,P,size hW,fun j hj => size (hP j hj),hv⟩
  have hf : Arc.sizes («X» 2 : Arc.Wide k) ≤ ![0,0,1,0] := by
    intro i; fin_cases i <;> simp [Arc.sizes,degreeOf_X]
  have hg := embed_size hH
  have hG : embed H ≠ 0 := (map_ne_zero_iff _ (rename_injective _ axes_inj)).mpr hnz
  have rel : IsRelPrime («X» 2 : Arc.Wide k) (embed H) := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨Q,hQ⟩
    have hz' := hg 2
    change degreeOf 2 (embed H) ≤ 0 at hz'
    have hnz' : Q ≠ 0 := by
      intro hq
      rw [hq,mul_zero] at hQ
      exact hG hQ
    rw [hQ,degreeOf_mul_eq (X_ne_zero _) hnz',degreeOf_X] at hz'
    simp at hz'
  have ev (z : ι) (hz' : z∈Γ) : ψ z (embed H)=0 := by
    change eval (point ![S z,T z] (v z)) (embed H)=0
    rw [embed_read]
    simpa only [H,map_sub,map_mul,eval_C] using hz z hz'
  have out := Arc.project_j A pos J hJ hJ' _ _ (X_ne_zero _) hG rel hf hg h.hN h.hA h.overlap
    h.hs h.hz h.hd h.hi hp (fun _ _ => eval_X ..) ev
  apply Nat.le_of_mul_le_mul_right _ hJ
  rw [mul_assoc,←pow_two]
  refine out.trans (le_of_eq ?_)
  simp [A,Arc.mix,Arc.amplify]
  <;>ring

end Aster71.Plane.Cubic.Grid
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Finset

private def piece (c : ℕ → ℕ) (n : ℕ) := 1000*(∑ j ∈ Ico 1 n, c j)

private theorem portion (c : ℕ → ℕ) (u : ℕ) (h : ∀j:ℕ,1≤j → j≤132162 → c j*j≤u)
    (a b T : ℕ) (ha : 1≤a) (hab : a≤b) (hb : b≤132163) (ht : 1000*(b-a)≤T*a) :
    piece c b ≤ piece c a + T*u := by
  unfold piece
  rw [← sum_Ico_consecutive c ha hab, Nat.mul_add]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [Nat.mul_assoc,Finset.sum_mul]
  calc
    1000 * (∑ i ∈ Ico a b, c i * a) ≤ 1000 * (∑ _i ∈ Ico a b, u) := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Ico.mp hi
      exact (Nat.mul_le_mul_left _ hl).trans (h i (by omega) (by omega))
    _ = 1000*(b-a)*u := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc]
    _ ≤ T*a*u := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [Nat.mul_right_comm]

private theorem oct (c : ℕ → ℕ) (u : ℕ) (h : ∀j:ℕ,1≤j → j≤132162 → c j*j≤u)
    (a : ℕ) (ha : 1≤a) (hb : 16*a≤132163) :
    piece c (16*a) ≤ piece c (8*a) + 728*u := by
  have p0 := portion c u h (8*a) (9*a) 125 (by omega) (by omega) (by omega) (by omega)
  have p1 := portion c u h (9*a) (10*a) 112 (by omega) (by omega) (by omega) (by omega)
  have p2 := portion c u h (10*a) (11*a) 100 (by omega) (by omega) (by omega) (by omega)
  have p3 := portion c u h (11*a) (12*a) 91 (by omega) (by omega) (by omega) (by omega)
  have p4 := portion c u h (12*a) (13*a) 84 (by omega) (by omega) (by omega) (by omega)
  have p5 := portion c u h (13*a) (14*a) 77 (by omega) (by omega) (by omega) (by omega)
  have p6 := portion c u h (14*a) (15*a) 72 (by omega) (by omega) (by omega) (by omega)
  have p7 := portion c u h (15*a) (16*a) 67 (by omega) (by omega) (by omega) (by omega)
  omega

theorem sum_le (c : ℕ → ℕ) (u : ℕ) (h : ∀j:ℕ,1≤j → j≤132162 → c j*j≤u) :
    (∑ j ∈ Icc 1 132162, c j) ≤ 13*u := by
  have h₀ : piece c 1 = 0 := by simp [piece]
  have q0 := portion c u h 1 2 1000 Dp Dp Dp Dp
  have q1 := portion c u h 2 3 500 Dp Dp Dp Dp
  have q2 := portion c u h 3 4 334 Dp Dp Dp Dp
  have q3 := portion c u h 4 5 250 Dp Dp Dp Dp
  have q4 := portion c u h 5 6 200 Dp Dp Dp Dp
  have q5 := portion c u h 6 7 167 Dp Dp Dp Dp
  have q6 := portion c u h 7 8 143 Dp Dp Dp Dp
  have t0 : piece c 16 ≤ piece c 8 + 728*u := oct c u h 1 Dp Dp
  have t1 : piece c 32 ≤ piece c 16 + 728*u := oct c u h 2 Dp Dp
  have t2 : piece c 64 ≤ piece c 32 + 728*u := oct c u h 4 Dp Dp
  have t3 : piece c 128 ≤ piece c 64 + 728*u := oct c u h 8 Dp Dp
  have t4 : piece c 256 ≤ piece c 128 + 728*u := oct c u h 16 Dp Dp
  have t5 : piece c 512 ≤ piece c 256 + 728*u := oct c u h 32 Dp Dp
  have t6 : piece c 1024 ≤ piece c 512 + 728*u := oct c u h 64 Dp Dp
  have t7 : piece c 2048 ≤ piece c 1024 + 728*u := oct c u h 128 Dp Dp
  have t8 : piece c 4096 ≤ piece c 2048 + 728*u := oct c u h 256 Dp Dp
  have t9 : piece c 8192 ≤ piece c 4096 + 728*u := oct c u h 512 Dp Dp
  have t10 : piece c 16384 ≤ piece c 8192 + 728*u := oct c u h 1024 Dp Dp
  have t11 : piece c 32768 ≤ piece c 16384 + 728*u := oct c u h 2048 Dp Dp
  have t12 : piece c 65536 ≤ piece c 32768 + 728*u := oct c u h 4096 Dp Dp
  have t13 : piece c 131072 ≤ piece c 65536 + 728*u := oct c u h 8192 Dp Dp
  have hf := portion c u h 131072 132163 9 Dp Dp Dp Dp
  have hlast : piece c 132163 ≤ 13000*u := by omega
  unfold piece at hlast
  have hi : Icc (1:ℕ) 132162 = Ico (1:ℕ) 132163 := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [hi]
  omega

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι α : Type} [Field k] [CharP k 2130706433] {Γ : Finset ι} {δ : ι → Polynomial k}
  {I : Finset α} {site value : α → k}

private theorem cast_ne {i j : ℕ} (h : i<j) (hj : j≤132162) : (i:k) ≠ (j:k) := by
  intro he
  have hz : ((j-i:ℕ):k) = 0 := by rw [Nat.cast_sub h.le,he,sub_self]
  have hh := Nat.le_of_dvd (by omega : 0<j-i)
    ((CharP.cast_eq_zero_iff k 2130706433 _).mp hz)
  omega

private theorem one_root {b c : k} {i J : ℕ} (hi : i≤132162) (hj : J≤132162)
    (h : i≠J) (hb : b≠0) (he : ((J:k)+1)*b - (J:k)*c=0) :
    ((i:k)+1)*b - (i:k)*c ≠ 0 := by
  intro hi'
  have hc : (i:k) ≠ (J:k) := by
    rcases lt_or_gt_of_ne h with hl|hr
    · exact cast_ne hl hj
    · exact (cast_ne hr hi).symm
  apply mul_ne_zero (sub_ne_zero.mpr hc) hb
  linear_combination (i:k)*he-(J:k)*hi'

private theorem chart_subset (h : Chart Γ δ I site value) {Δ : Finset ι} (hΔ : Δ⊆Γ) :
    Chart Δ δ I site value :=
  ⟨h.hN,fun z hz => h.hA z (hΔ hz),h.hs,h.hz,h.hi.mono hΔ,fun z hz => h.hd z (hΔ hz)⟩

theorem Chart.euler_all (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (d : ℕ) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D < d) (hN : degreeOf 1 N ≤ d)
    (a b c : PairPoly k)
    (ha : ∀ i, degreeOf i a ≤ 1) (hb : ∀ i, degreeOf i b ≤ 1) (hc : ∀ i, degreeOf i c ≤ 1)
    (h0 : ∀z∈Γ,(δ z).coeff 0 = -eval ![S z,T z] a / eval ![S z,T z] b)
    (hab : ∀z∈Γ,eval ![S z,T z] a ≠ 0 ∧ eval ![S z,T z] b ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=d-2 then a else 0)+(if j=d-1 then c else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=d-1 then a else 0)+(if j=d then b else 0))
    (hreg : ∀j : ℕ,1≤j → j≤132162 → C ((j:k)+1)*b - C (j:k)*c ≠ 0)
    (hd₂ : 2≤d) (hd₁₅ : d≤15) :
    Γ.card ≤ 2*(2*194310)^2*(14^2+13*28) := by
  let r (z : ι) (j : ℕ) := ((j:k)+1)*eval ![S z,T z] b - (j:k)*eval ![S z,T z] c
  let good := Γ.filter (fun z => ∀j : ℕ,1≤j → j≤132162 → r z j≠0)
  let bad (j : ℕ) := Γ.filter (fun z => r z j=0)
  have hg : good⊆Γ := filter_subset ..
  have hg' := (chart_subset h hg).euler_shift S T D N d hd hn hD hN a b c ha hb hc
    (fun z hz => h0 z (hg hz)) (fun z hz => hab z (hg hz)) (fun z hz => he z (hg hz))
    hD0 hN0 (fun z hz => (mem_filter.mp hz).2) hd₂ hd₁₅
  have bound (J : ℕ) (hj : 1≤J) (hj' : J≤132162) :
      (bad J).card*J ≤ 2*(2*194310)^2*28 := by
    have hx : bad J⊆Γ := filter_subset ..
    have hy (z : ι) (hz : z∈bad J) : r z J=0 := (mem_filter.mp hz).2
    exact (chart_subset h hx).euler_one S T D N d hd hn hD hN a b c ha hb hc
      (fun z hz => h0 z (hx hz)) (fun z hz => hab z (hx hz)) (fun z hz => he z (hx hz))
      hD0 hN0 J hj hj' (hreg J hj hj') hy (fun z hz j _ hl hn' =>
        one_root hl hj' hn' (hab z (hx hz)).2 (hy z hz)) hd₂ hd₁₅
  have hsum := Arc.sum_le (fun j => (bad j).card) _ bound
  have sub : Γ ⊆ good ∪ (Icc 1 132162).biUnion bad := by
    intro z hz
    by_cases h' : ∀j : ℕ,1≤j → j≤132162 → r z j≠0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h'⟩)
    push Not at h'
    obtain ⟨j,hj,hj',he⟩ := h'
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,mem_filter.mpr ⟨hz,he⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add hg' (card_biUnion_le.trans hsum)).trans Dp))

end Aster71.Plane.Cubic.Grid
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r : k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

theorem graph_chart (h : Firm Γ g S T I site value A B) (ξ r : k) (hΔ : Δ⊆Γ) :
    Cubic.Grid.Chart Δ (fun z => taylor ξ (g z) - C r)
      (I.filter (fun i => site i ≠ ξ)) (fun i => site i-ξ) (fun i => value i-r) := by
  let J := I.filter fun i => site i ≠ ξ
  let L := I.filter fun i => site i = ξ
  have hs : J⊆I := filter_subset ..
  have hc : L.card≤1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha',ea⟩ := mem_filter.mp ha
    obtain ⟨hb',eb⟩ := mem_filter.mp hb
    exact h.sites ha' hb' (ea.trans eb.symm)
  refine ⟨(card_le_card hs).trans h.size,?_,?_,?_,?_,?_⟩
  · intro z hz
    simp only [eval_sub,eval_C,taylor_eval_sub,sub_left_inj]
    let K := fun i => (g z).eval (site i) = value i
    have hsub : I.filter K ⊆ J.filter K ∪ L := by
      intro i hi
      obtain ⟨hi',hK⟩ := mem_filter.mp hi
      by_cases he : site i=ξ
      · exact mem_union_right _ (mem_filter.mpr ⟨hi',he⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi',he⟩,hK⟩)
    have hh := ((h.hits z (hΔ hz)).trans (card_le_card hsub)).trans (card_union_le ..)
    change 178304 ≤ (J.filter K).card
    omega
  · intro a ha b hb he
    exact h.sites (hs ha) (hs hb) (sub_left_inj.mp he)
  · intro i hi
    exact sub_ne_zero.mpr (mem_filter.mp hi).2
  · intro z hz w hw he
    exact h.inj (hΔ hz) (hΔ hw) (taylor_injective _ (sub_left_inj.mp he))
  · intro z hz
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_taylor ..).le.trans (h.degrees z (hΔ hz))) (by simp))

private def tags : Fin 2 → Fin 4 := ![2,3]

private theorem inj_tags : Function.Injective tags := by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [tags]

private theorem read_tags (p : k[X]) (s t : k) (P : PairPoly k) :
    applyTo p s t (MvPolynomial.rename tags P) = C (ev ![s,t] P) := by
  have he : (applyTo p s t).comp (MvPolynomial.rename (R:=k) tags).toRingHom =
      C.comp (ev ![s,t]) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [applyTo]
    · fin_cases i <;> simp [tags,applyTo]
  exact DFunLike.congr_fun he P

theorem label_bound [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hΔ : Δ⊆Γ)
    {P : PairPoly k} (hp : P≠0) (hw : ∀i, degreeOf i P≤1)
    (he : ∀z∈Δ, ev ![S z,T z] P=0) : Δ.card ≤ 2*(2*194310)^2*8 := by
  have hJ : MvPolynomial.rename tags P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ inj_tags)).mpr hp
  have h₁ : degreeOf 1 (MvPolynomial.rename tags P) ≤ 0 := by
    by_contra! hn
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn.ne')
    fin_cases j <;>simp [tags] at hj
  have h₂ : degreeOf 2 (MvPolynomial.rename tags P) ≤ 1 :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_tags 0).trans_le (hw 0)
  have h₃ : degreeOf 3 (MvPolynomial.rename tags P) ≤ 1 :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_tags 1).trans_le (hw 1)
  exact Cubic.Grid.Generic.mixed_transfer h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hΔ hz))) h.sites
    (h.inj.mono (fun _ hz => hΔ hz)) (fun z hz => h.degrees z (hΔ hz)) S T A B 4
    Dp h.num.2 h.den.2 (by omega) (by omega) (fun z hz => h.equation z (hΔ hz))
    (fun z hz => h.reg z (hΔ hz)) 1 0 _ hJ h₁ h₂ h₃ (fun z hz => by
      rw [read_tags,he z hz,map_zero])

theorem on_face (h : Firm Γ g S T I site value A B)
    (hD : drift ξ r B=mx 0*D) {a b : PairPoly k}
    (hN : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j = (if j=3 then a else 0)+(if j=4 then b else 0))
    (z : k) (hz : z∈Γ) (hm : (g z).eval ξ ≠ r) :
    ev ![S z,T z] a + ev ![S z,T z] b*((g z).eval ξ-r) = 0 := by
  have hh := face_value (drift ξ r A) hN (S z) (T z) (taylor ξ (g z)-C r)
  have he := drift_flow h hD z hz
  dsimp only at he
  rw [he,coeff_sub,taylor_coeff_zero,coeff_C_zero,Euler.theta,←mul_assoc,mul_right_comm,
    mul_comm _ «X»,coeff_X_mul_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm))

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

theorem Firm.tensor_tame (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (ξ r : k)
    (hμ : mc («X»-C ξ)^4 ∣ tube ξ r (law A B))
    (ht : Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3 = 0 ∨ Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4 = 0) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*8 := by
  obtain ⟨hne,hN,D,hD,_⟩ := Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin.face h hδ hμ
  have hw := narrow_drift ξ r h.num.2
  rcases ht with h₀|h₀
  · refine label_bound h hδ (filter_subset ..) (hne.resolve_left (not_not.mpr h₀))
      (pick_bound hw 0 4) ?_
    intro z hz
    obtain ⟨hz',hm⟩ := mem_filter.mp hz
    have e := on_face h hD hN z hz' hm
    rw [h₀,map_zero,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hm)
  · refine label_bound h hδ (filter_subset ..) (hne.resolve_right (not_not.mpr h₀))
      (pick_bound hw 0 3) ?_
    intro z hz
    obtain ⟨hz',hm⟩ := mem_filter.mp hz
    have e := on_face h hD hN z hz' hm
    rwa [h₀,map_zero,zero_mul,add_zero] at e

theorem Firm.tensor_miss5 (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (ξ r : k)
    (hμ : mc («X»-C ξ)^5 ∣ tube ξ r (law A B)) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*8 :=
  h.tensor_tame hδ ξ r ((pow_dvd_pow _ (by decide : 4≤5)).trans hμ)
    (Or.inl ((origin_coeffs hμ).1 3 Dp))

theorem Firm.tensor_miss (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (ξ r : k)
    (hμ : mc («X»-C ξ)^4 ∣ tube ξ r (law A B))
    (ht : Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3 = 0 ∨ Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4 = 0 ∨
      ∀j:ℕ,1≤j → j≤132162 →
      mc ((j:k)+1)*Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4 - mc (j:k)*Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 3 ≠ 0) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*568 := by
  rw [←or_assoc] at ht
  rcases ht with ht|ht
  · exact (h.tensor_tame hδ ξ r hμ ht).trans Dp
  obtain ⟨hne,hN,D,hD,hd,hD',hD₀⟩ := Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin.face h hδ hμ
  let a := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3
  let b := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4
  let c := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 3
  by_cases hb : b=0
  · exact (h.tensor_tame hδ ξ r hμ (Or.inr hb)).trans Dp
  let M := Γ.filter (fun z => (g z).eval ξ ≠ r)
  let pos (z : k) := ev ![S z,T z] b ≠ 0
  let Δ := M.filter pos
  let E := M.filter fun z => ¬pos z
  have hm : M⊆Γ := filter_subset ..
  have hΔ : Δ⊆M := filter_subset ..
  have hE : E⊆M := filter_subset ..
  have hn := narrow_drift ξ r h.num.2
  have hw := narrow_drift ξ r h.den.2
  have hex : E.card ≤ 2*(2*194310)^2*8 := by
    refine label_bound h hδ (Subset.trans hE hm) hb (pick_bound hn 0 4) (fun z hz => ?_)
    exact not_not.mp (mem_filter.mp hz).2
  have hreg (z : k) (hz : z∈Δ) :
      ev ![S z,T z] a + ev ![S z,T z] b * ((g z).eval ξ-r)=0 :=
    on_face h hD hN z (hm (hΔ hz)) (mem_filter.mp (hΔ hz)).2
  have hab (z : k) (hz : z∈Δ) : ev ![S z,T z] a ≠ 0 ∧ ev ![S z,T z] b ≠ 0 := by
    have hnz : pos z := (mem_filter.mp hz).2
    refine ⟨fun h₀ => ?_,hnz⟩
    have hy := hreg z hz
    rw [h₀,zero_add] at hy
    exact (mul_ne_zero hnz (sub_ne_zero.mpr (mem_filter.mp (hΔ hz)).2)) hy
  have hchart := graph_chart h ξ r (Subset.trans hΔ hm)
  have hrest : Δ.card ≤ 2*(2*194310)^2*(14^2+13*28) := by
    refine hchart.euler_all S T D (drift ξ r A) 4 hd hn hD'
      ((drift_degree ..).trans (by omega)) a b c (pick_bound hn 0 3)
      (pick_bound hn 0 4) (pick_bound hw 1 3) ?_ hab ?_ hD₀ hN ht Dp Dp
    · intro z hz
      rw [coeff_sub,taylor_coeff_zero,coeff_C_zero,eq_div_iff (hab z hz).2]
      linear_combination hreg z hz
    · intro z hz
      rw [drift_flow h hD z (hm (hΔ hz)),sub_self]
      exact dvd_zero _
  have hh : Δ.card + E.card = M.card := card_filter_add_card_filter_not pos
  change M.card ≤ _
  omega

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r : k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

def nudge (k : Type) [Field k] : Form k →+* Form k :=
  MvPolynomial.eval₂Hom mc ![mx 0,mx 1,mx 2+1,mx 3]

theorem nudge_apply (p : k[X]) (s t : k) (F : Form k) :
    applyTo p s t (nudge k F) = applyTo p (s+1) t F := by
  have he : (applyTo p s t).comp (nudge k) = applyTo p (s+1) t := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [nudge,applyTo]
    · fin_cases i <;>simp [nudge,applyTo]
  exact DFunLike.congr_fun he F

theorem nudge_lift (k : Type) [Field k] :
    ∃ σ : Frozen k →+* Frozen k, (∀x,σ (incl k x)=incl k x) ∧
      ∀F : Form k,(polar k F).map (mapRingHom σ) = polar k (nudge k F) := by
  let move : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0+1,mx 1]
  let undo' : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0-1,mx 1]
  have h : undo'.comp move = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [move,undo']
    · fin_cases i <;>simp [move,undo']
  have hi : Function.Injective move := Function.LeftInverse.injective
    (show Function.LeftInverse undo' move from fun f => DFunLike.congr_fun h f)
  let φ := algebraMap (Salt k) (Frozen k)
  have hi' : Function.Injective (φ.comp move) :=
    (IsFractionRing.injective (Salt k) (Frozen k)).comp hi
  let σ : Frozen k →+* Frozen k := IsFractionRing.lift hi'
  have hm (f : Salt k) : σ (φ f)=φ (move f) := IsFractionRing.lift_algebraMap hi' f
  have hx (x : k) : σ (incl k x)=incl k x := by
    change σ (φ (mc x)) = φ (mc x)
    rw [hm];simp [move]
  have h₀ : σ (φ (mx 0)) = φ (mx 0)+1 := by rw [hm];simp [move]
  have h₁ : σ (φ (mx 1)) = φ (mx 1) := by rw [hm];simp [move]
  refine ⟨σ,hx,?_⟩
  have he : (mapRingHom (mapRingHom σ)).comp (polar k) = (polar k).comp (nudge k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [polar,nudge,hx]
    · unfold φ at h₀ h₁
      fin_cases i <;>simp [polar,nudge,h₀,h₁]
  exact fun F => DFunLike.congr_fun he F

theorem zero_polar {F : Form k} (h : polar k F=0) : F=0 := by
  have hp (i j : ℕ) : Aster71.Plane.QuadTaylor.Euler.Simple.pick F i j=0 := by
    apply IsFractionRing.injective (Salt k) (Frozen k)
    rw [←polar_pick,h];simp
  rw [Cubic.Fuss.reassemble F]
  simp [hp]

theorem affine (p : k[X]) (s t u : k) (h : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    applyTo p u t A =
      applyTo p s t A + C (u-s)*(applyTo p (s+1) t A - applyTo p s t A) := by
  rw [MvPolynomial.as_sum A,map_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hk := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h.1
  rcases (by omega : m 2=0 ∨ m 2=1) with hh|hh <;>
    simp [applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,hh] <;> ring

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r : k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

private theorem tag_const [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B) (u : k)
    (he : ∀ z∈Γ, applyTo (g z) u (T z) A = applyTo (g z) u (T z) B * (g z).derivative) :
    (Γ.filter fun z => applyTo (g z) u (T z) B ≠ 0).card ≤ 2*(2*194310)^2*342 := by
  let Δ := Γ.filter fun z => applyTo (g z) u (T z) B ≠ 0
  have hd : Δ⊆Γ := filter_subset ..
  let P : Form k := mx 2 - mc u
  have hp : P≠0 := by
    intro hn
    have hm := congrArg (MvPolynomial.eval (fun _ => u+1)) hn
    simp [P] at hm
  exact Cubic.Grid.Generic.mixed_transfer h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hd hz))) h.sites
    (h.inj.mono (fun _ hz => hd hz)) (fun z hz => h.degrees z (hd hz)) (fun _ => u) T A B 171
    Dp h.num.2 h.den.2 h.num.1 h.den.1 (fun z hz => he z (hd hz))
    (fun z hz => (mem_filter.mp hz).2) 1 0 P hp
    ((MvPolynomial.degreeOf_sub_le ..).trans (by simp [MvPolynomial.degreeOf_X]))
    ((MvPolynomial.degreeOf_sub_le ..).trans (by simp [MvPolynomial.degreeOf_X]))
    ((MvPolynomial.degreeOf_sub_le ..).trans (by simp [MvPolynomial.degreeOf_X]))
    (fun z hz => by simp [P,applyTo])

theorem mobile [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B) :
    ∃ σ : Frozen k →+* Frozen k, (∀x,σ (incl k x)=incl k x) ∧
      (polar k A).map (mapRingHom σ) * polar k B ≠
        (polar k B).map (mapRingHom σ) * polar k A := by
  obtain ⟨σ,hσ,hmap⟩ := nudge_lift k
  refine ⟨σ,hσ,fun h₀ => ?_⟩
  rw [hmap,hmap,←map_mul,←map_mul] at h₀
  have he : nudge k A * B = nudge k B * A :=
    sub_eq_zero.mp (zero_polar (by rw [map_sub,h₀,sub_self]))
  have hall (u z : k) (hz : z∈Γ) :
      applyTo (g z) u (T z) A = applyTo (g z) u (T z) B * (g z).derivative := by
    have hx := congrArg (applyTo (g z) (S z) (T z)) he
    rw [map_mul,map_mul,nudge_apply,nudge_apply,h.equation z hz] at hx
    have he' := mul_right_cancel₀ (h.reg z hz) (show
        applyTo (g z) (S z+1) (T z) A * applyTo (g z) (S z) (T z) B =
        applyTo (g z) (S z+1) (T z) B * (g z).derivative * applyTo (g z) (S z) (T z) B by
      rw [hx];ring)
    rw [affine _ (S z) _ u h.num.2,affine _ (S z) _ u h.den.2,he',h.equation z hz]
    ring
  let axes (u : k) := Γ.filter fun z => applyTo (g z) u (T z) B ≠ 0
  have hc (u : k) : (axes u).card ≤ 2*(2*194310)^2*342 := tag_const h u (hall u)
  have hs : Γ ⊆ axes 0 ∪ axes 1 := by
    intro z hz
    by_cases hl : applyTo (g z) 0 (T z) B ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hl⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hz,fun hh => h.reg _ hz ?_⟩)
    rw [affine _ 0 _ _ h.den.2,zero_add,hh,not_not.mp hl]
    ring
  have ht := ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add (hc 0) (hc 1))
  have := h.large
  omega

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Directions
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}

theorem Center.share (h : Center P r q z) (hp : P.coeff 3 ≠ 0)
    (hu : IsUnit (3:K[X])) (he : C (P.coeff 3)*Q = C (Q.coeff 3)*P) :
    ∃ v : K[X], Center Q r q v ∧ C z*Q = C v*P := by
  have hz : z ≠ 0 := right_ne_zero_of_mul (h.top ▸ hp)
  have hh := congrArg (fun F : K[X][X] => F.coeff 2) he
  simp only [coeff_C_mul,h.top,h.mid] at hh
  have hx : q*Q.coeff 2 = (3*r)*Q.coeff 3 := by
    apply mul_left_cancel₀ hz
    linear_combination hh
  have h₃ : IsCoprime q (3:K[X]) :=
    isCoprime_zero_left.mpr hu |>.of_isCoprime_of_dvd_left (dvd_zero q)
  have hd := (h₃.mul_right h.cop).dvd_of_dvd_mul_left
    (show q ∣ (3*r)*Q.coeff 3 by rw [←hx]; exact dvd_mul_right ..)
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,⟨h.nz,h.cop,hv,?_⟩,?_⟩
  · apply mul_left_cancel₀ h.nz
    rw [hx,hv];ring
  · rw [h.top,hv,map_mul,map_mul,mul_assoc,mul_assoc] at he
    exact mul_left_cancel₀ (C_ne_zero.mpr h.nz) he

def wedge (z v : K[X]) (A G : K[X][X]) := C z*G-C v*A

theorem wedge_ne (hz : z≠0) (he : C z*Q=C v*P) (hn : G*P ≠ Q*A) :
    wedge z v A G ≠ 0 := by
  intro hd
  have h : C z*G=C v*A := sub_eq_zero.mp hd
  apply hn
  apply mul_left_cancel₀ (C_ne_zero.mpr hz)
  rw [←mul_assoc,←mul_assoc,h,he]
  ring

def Roof (H : ℕ) (A : K[X][X]) : Prop :=
  A.natDegree ≤ 4 ∧ ∀ j≤4, (A.coeff j).natDegree + j*132162 ≤ H

theorem Roof.mapped (ha : Roof H A) (σ : K →+* K) :
    Roof H (A.map (mapRingHom σ)) := by
  refine ⟨(natDegree_map_le ..).trans ha.1,fun j hj => ?_⟩
  rw [coeff_map]
  exact (Nat.add_le_add_right (natDegree_map_le ..) _).trans (ha.2 _ hj)

theorem Roof.wedge (ha : Roof H A) (hg : Roof H G) (hz : z.natDegree ≤ w)
    (hv : v.natDegree ≤ w) : Roof (H+w) (wedge z v A G) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le ?_ ?_),fun j hj => ?_⟩
  · exact (natDegree_C_mul_le ..).trans hg.1
  · exact (natDegree_C_mul_le ..).trans ha.1
  · rw [Directions.wedge,coeff_sub,coeff_C_mul,coeff_C_mul]
    have h1 := natDegree_sub_le (z*G.coeff j) (v*A.coeff j)
    have h2 := natDegree_mul_le (p:=z) (q:=G.coeff j)
    have h3 := natDegree_mul_le (p:=v) (q:=A.coeff j)
    have h4 := ha.2 j hj
    have h5 := hg.2 j hj
    omega

theorem moved_map (σ : K →+* K) (ha : σ a=a) (hb : σ b=b) (F : K[X][X]) :
    moved a b (F.map (mapRingHom σ)) = (moved a b F).map (mapRingHom σ) := by
  have hc : (taylorAlgHom a).toRingHom.comp (mapRingHom σ) =
      (mapRingHom σ).comp (taylorAlgHom a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro d; simp [taylor_C]
    simp [taylor_X,ha]
  rw [moved_def,moved_def,map_taylor]
  have hv : mapRingHom σ (C b)=C b := by simp [hb]
  rw [hv,Polynomial.map_map,Polynomial.map_map,hc]

theorem ordinary_map (σ : K →+* K) (h : Koala29.Contact.Syl.ordinary A m) :
    Koala29.Contact.Syl.ordinary (A.map (mapRingHom σ)) m := by
  intro j
  have hd := map_dvd (mapRingHom σ) (h j)
  rw [coeff_map]
  simpa using hd

theorem crossed_map (σ : K →+* K) (ha : σ a=a) (hb : σ b=b)
    (h : Koala29.Contact.Syl.ordinary (C «X» * moved a b A - «X» * moved a b P) m) :
    Koala29.Contact.Syl.ordinary (C «X» * moved a b (A.map (mapRingHom σ)) -
      «X» * moved a b (P.map (mapRingHom σ))) m := by
  rw [moved_map σ ha hb,moved_map σ ha hb]
  simpa using ordinary_map σ h

end Aster71.Plane.Cramer.Directions
end
