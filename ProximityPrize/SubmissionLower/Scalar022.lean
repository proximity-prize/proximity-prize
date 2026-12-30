import ProximityPrize.SubmissionLower.Slateord7_8
import ProximityPrize.SubmissionLower.PlaneGuard
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Scalar021
import ProximityPrize.SubmissionLower.BevelPlans
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem Gate.deny (h : Gate a w b u r t z n m s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m)
    (hg : Gauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account ht hp hS hD (h.fit hg hτ he ht.price) h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [sheets,center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem Licensed.deny (h : Licensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H b u (sRate b u) (vRate u) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117790/(l:ℚ))) : False := by
  obtain ⟨B,l,m,s,κ,ε,τ,hm,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hg ht hS hn hS' hD

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  {R : MvPolynomial Coord (Polynomial k)} {p : ℕ}

theorem sheet_partial (h : Sheet Fin.val n m R) :
    Sheet Fin.val n m (pderiv 3 R) := by
  have hs (x) (hx : x ∈ (pderiv 3 R).support) :
      x+Finsupp.single 3 1 ∈ R.support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at hx
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  constructor
  · intro x hx
    have hd := h.1 _ (hs _ hx)
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hd
    rw [coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
    exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
      rw [Polynomial.natDegree_natCast];omega)
  intro x hx
  have h₂ := h.2 _ (hs _ hx)
  rw [map_add,map_add,Finsupp.degree_single] at h₂
  omega

theorem short_partial (h : ShortEq k F) : ShortEq k (pderiv 3 F) := by
  obtain ⟨R,n,m,hs,hn,rfl⟩ := h
  exact ⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩

theorem drop_power [CharP E p] (h : Prime H) (hd : pderiv 3 H ≠ 0)
    (hj : 0 < j) (hp : j < p)
    (hF : ¬H^(j+1) ∣ F) (hj' : H^j ∣ F) :
    ¬ H^j ∣ pderiv 3 F := by
  obtain ⟨G,rfl⟩ := hj'
  have hG : ¬H ∣ G := by
    intro h₀
    exact hF (by rw [pow_succ];exact mul_dvd_mul_left _ h₀)
  have h₀ : (j:E) ≠ 0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
  have h₁ : ¬ H ∣ (j:MvPolynomial Coord E) := by
    intro he
    have hu : IsUnit (j:MvPolynomial Coord E) := by
      rw [←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
      exact (isUnit_iff_ne_zero.mpr h₀).map _
    exact h.not_isUnit (isUnit_of_dvd_unit he hu)
  intro hx
  rw [pderiv_mul,pderiv_pow] at hx
  have hy := (dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
  have hz : H^(j-1)*H ∣ H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G) := by
    rw [←pow_succ,Nat.sub_add_cancel hj]
    convert hy using 1
    ring
  have hw := (mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
  have hs := (h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
  exact partial_out hd (Ideal.mem_span_singleton.mpr hs)

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def brief (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def aux (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem brief.lower (h : brief k T y a (j+1) F) : brief k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem brief.diff (h : brief k T y a (j+1) F) : brief k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem brief.extract (h : brief k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    aux k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.auxiliary (h : Supply T y a w a (brief k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    aux k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

theorem aux.subset (h : aux k T y a H) (hS : S ⊆ T) :
    aux k S y a H := by
  obtain ⟨F,hF,h₁,h₂,h₂',h₃⟩ := h
  exact ⟨F,hF,h₁,h₂,h₂',fun x hx => h₃ x (hS hx)⟩

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open Aster71.Census
open Scalar7109.Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

def projectedCost (b u : ℚ) (s v : ℕ) (hit : Bool) :=
  let w := if hit then (3:ℕ) else 2
  (stripFee s v:ℚ)*((6*u+6*w*b-11*u*w)*v+12*u*w*s)*v/36

theorem TypeCap.lower_count {hit : Bool}
    (hc : TypeCap R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (h₀ : ShortEq k R)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hu : 0 < u₀) (h3 : 3 ∉ R.vars) (h2 : hit=false → 2 ∉ R.vars)
    (hb : b₀ ≤ y) (hdeg : y ≤ 229) (hs : 2*(y-1) ≤ s)
    (hv : ∀ i : Coord, i ∈ R.vars → active R i → 0 < i.val → 2*(u₀-i.val)+1 ≤ v₀) (hw : v₀ < s) :
    (T.card:ℚ) ≤ projectedCost y u₀ s v₀ hit := by
  obtain ⟨i,hi,ha⟩ := hc.active_last
  have hi' := hc.variable_pos hu ha
  have hne : i ≠ 3 := by rintro rfl;exact h3 hi
  have h₃ : i < 3 := by fin_cases i <;> first | decide | contradiction
  have hpos := hv i hi ha hi'
  let B₀ := scalarBox (6*s) v₀ (by omega) (by omega)
  have hR : Room B₀ := ⟨standard _ _,show 6*v₀ < 6*s by omega,dvd_mul_right _ _⟩
  have hsp : Speeds B₀ 6 s v₀ :=
    ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
  let j : Coord := if hit then 3 else 2
  have hij : i < j := by
    unfold j
    split
    · exact h₃
    · rename_i hh
      have hne : i ≠ 2 := by
        rintro rfl
        exact h2 (by cases hit <;> first | rfl | exact False.elim (hh rfl)) hi
      omega
  have hl := (hc.model hR).narrowIndex hj hr hd h₀ hi ha h₃ ht he hsp (by omega)
    (hv i hi ha hi') (by omega) hij
  refine hl.trans ?_
  change ((stripFee s v₀:ℚ)/(6:ℚ)^2) * mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 j.val ≤ _
  have hjv : j.val = (if hit then (3:ℕ) else 2) := by cases hit <;> rfl
  rw [hjv]
  unfold mixed projectedCost
  dsimp only
  push_cast
  have hb' : (b₀:ℚ) ≤ y := by exact_mod_cast hb
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ)))
    (Nat.cast_nonneg (stripFee s v₀) : (0:ℚ) ≤ _)
  cases hit <;> norm_num <;> linarith only [hle]

end Census
end Scalar7109
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

def longSum : ℚ := 112132122035555534515991742/47244
def shortSum : ℚ := 41136241697176932249/47244

structure Setup (f : Family) (y : K → Coord → E) where
  basis : f.Basis
  rate : Rate
  rates : rate.Valid basis.d
  ι : K →+* E
  base : E
  d : Derivation ℤ E E
  jets : JetData f ι base d y f.labels 3 2130706433
  supply : Supply f.labels y 148213 63000 148213 (fun _ _ => True) longSum

structure Concrete (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (y : K → Coord → E) extends Setup f y where
  scalar_degree : ∀ {z}, z ∈ f.labels → (f.g z).natDegree ≤ 131071
  base_eq : base = algebraMap (Polynomial k) E Polynomial.X
  properties : PhysicalBase k d ι 2130706433
  supply' : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum

structure Incidence (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop extends TypeCap H b u where
  inside : S ⊆ f.labels
  nonempty : S.Nonempty
  vanishes : ∀ z ∈ S,eval (y z) H = 0

structure Full (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop
    extends Incidence f y H b u S where
  active : 3 ∈ H.vars
  small : b ≤ 229

theorem Concrete.jets_at (g : Concrete k f y) (hS : S ⊆ f.labels) :
    JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433 := by
  rw [←g.base_eq]
  exact g.jets.sub hS le_rfl

theorem Incidence.projected {hit : Bool} (h : Incidence f y H b u T) (g : Concrete k f y)
    (hpoly : PolyBox k q H) (hq : q ≤ 1100000000)
    (hu : 0 < u) (h₀ : 3 ∉ H.vars) (h2 : hit=false → 2 ∉ H.vars) (hb : b ≤ m) (hm : m ≤ 229)
    (hw : v < 2*(m-1))
    (hv : ∀ i : Coord, i ∈ H.vars → active H i → 0 < i.val → 2*(u-i.val)+1 ≤ v) :
    (T.card:ℚ) ≤ Scalar7109.Census.projectedCost m u (↑(2*(m-1):ℕ)) v hit :=
  Scalar7109.Census.TypeCap.lower_count h.toTypeCap (g.jets_at h.inside) g.rates g.properties
    (hpoly.short hq (h.degree.le.trans (hb.trans (hm.trans (by decide : 229 ≤ 275)))))
    h.nonempty h.vanishes hu h₀ h2 hb hm le_rfl hv hw

namespace Full
variable (h : Full f y H b u T)
include h

theorem low : 3 ≤ u := h.mem_index h.active

theorem derivative : pderiv 3 H ≠ 0 :=
  active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide : 229 < 2130706433))) h.active

theorem unit (g : Setup f y) (hg : Gauge B b u l s) :
    B.Scene H T y (fun _ => 1) (117790^2/(l:ℚ)^2) (117790/(l:ℚ)) :=
  let hb := hg.band h.toTypeCap h.active
  let hj := g.jets.sub h.inside le_rfl
  hb.scene g.rates (by decide) hj
    (fun z hz => by rw [thick_one, aeval_eq_eval]; exact h.vanishes z hz)
    (by simpa using card_pos.mpr h.nonempty) (by positivity)
    ((hb.ordinary g.rates (by decide) hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))

end Full
end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

def slice (b u a w : ℕ) : ℚ :=
  (117790^2/720)*costM b u (originRate b u) a w

def discard (b u : ℕ) : ℚ := slice b u b u

theorem Gauge.convert (h : Gauge B b u l (originRate b u)) (a w : ℕ) :
    (117790^2/(l:ℚ)^2)*mixed B.a B.b b u a w = slice b u a w := by
  rw [slice,←h.mixed_eq,←renormalize h.speed.pos]
  ring

namespace Full
variable (h : Full f y H b u T)
include h

theorem singular (g : Setup f y) :
    ((T.filter (fun z => eval (y z) (pderiv 3 H) = 0)).card:ℚ) ≤ discard b u := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
    (Gauge.convert hg ..)

theorem intersection (g : Setup f y) (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G)
    (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [←cap_eq hg.toStandard] at hG
  have he := (h.model hg.toRoom).portion_bound (h.unit g hg)
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,Gauge.convert hg] at he
  exact he

theorem prior (g : Setup f y)
    (hh : slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-discard b u)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
  rw [Gauge.convert hg,Gauge.convert hg]
  exact hh

theorem graph_count (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 3) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A)
    (h₂ : pderiv 2 (pderiv 3 H) ≠ 0 → 3 ≤ v → secondCost m v ≤ A) :
    (T.card:ℚ) ≤ 521100000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small

  let q : Aster71.ListFamily :=
    ⟨f.r, f.g, f.labels, f.many, f.mass, fun hz => (g.scalar_degree hz).trans (by decide), f.inj⟩
  obtain ⟨L⟩ := q.basis
  obtain ⟨r,hr⟩ := Aster71.ListRate.valid L.range
  have hp : Aster71.PhysicalBase k g.d g.ι 2130706433 :=
    ⟨g.properties.inclusion,g.properties.deriv,g.properties.char,by decide,le_rfl⟩
  have hj : Aster71.ListJetData q g.ι (ν Polynomial.X) g.d y T 3 2130706433 := by
    have j := g.jets_at h.inside
    exact ⟨j.constant,j.unit,j.char,j.fresh,j.inside,j.values,j.init,j.aligned⟩
  have law := (h.model hg.toRoom).law
  have hq : Aster71.Law H 3 b (v+2) := ⟨law.ordinary,law.index,law.upper⟩
  have small : Aster71.ListShortEq k H := by
    obtain ⟨P,N,c,⟨hh,hm⟩,hl,he⟩ := hF
    refine ⟨P,N,c,⟨?_,hm⟩,hl,he⟩
    intro u hu
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 131076 ≤ 132120)) _).trans (hh u hu)
  obtain ⟨G,heq,hb⟩ := Aster71.graph_decomp hq hv hv' hw hy
  let p := fun z => eval (y z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.law = 0 :=
    fun z hz => heq.symm ▸ h.vanishes z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  rw [←heq] at h₂ small
  have hh' : G.a ≠ 0 → 3 ≤ v → Aster71.Census.secondCost m v ≤ A := by
    rw [G.pd_law] at h₂
    exact h₂
  have bound := Aster71.Graph.regular_count_list hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb (hs.trans (by decide)) (by omega) hh ha small h₁ hh'
  have hd := h.singular g.toSetup
  rw [←heq] at hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add (bound.trans (by have hnn : (0:ℚ) ≤ ↑(#({z ∈ T | ¬p z})) := Nat.cast_nonneg _; linarith only [bound, hnn])) hd

end Full
end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

def Plain (b u r t z n : ℕ) :=
  Licensed 148213 63000 b u r t z n (117790^2) longSum

def shortPrice (u : ℕ) : ℕ :=
  if 30 ≤ u ∧ u ≤ 39 then 6493860980 else 7718000000

theorem shortPrice_pos (u : ℕ) : 0 < (shortPrice u : ℚ) := by
  unfold shortPrice
  split <;> norm_num

theorem shortPrice_bound (hu : 30 ≤ u ∧ u ≤ 39) :
    Trace.price (vRate u) ≤ 6493860980 := by
  unfold Trace.price Trace.buffer Trace.pulse vRate
  split_ifs <;> omega

def Afford (b u r t z n : ℕ) :=
  Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      Licensed 148213 63000 b u r t z n (shortPrice u) longSum)

theorem Incidence.coprime (h : Incidence f y H b u T)
    (hd : ∀ z ∈ T,eval (y z) D ≠ 0) : IsRelPrime D H := by
  apply IsRelPrime.symm
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨G,rfl⟩
  obtain ⟨z,hz⟩ := h.nonempty
  exact hd z hz (by rw [map_mul,h.vanishes z hz,zero_mul])

namespace Full
variable (h : Full f y H b u T)
include h

theorem plain (g : Setup f y) (hp : Prior D f.labels y 148213 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Plain b u r t z n) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    ((hb.ordinary g.rates (by decide) hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))

theorem afford (g : Concrete k f y) (hp : Prior D f.labels y 148213 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : Afford b u r t z n) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.plain g.toSetup hp hd ha h₀ he
  have hx := Supply.auxiliary g.supply' (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (shortPrice_pos u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (shortPrice_pos u).le ?_
  unfold shortPrice
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    have hcap := h.small
    refine (hj.wide_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active (hcap.trans (by decide : 229 ≤ 248)) (by omega) hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,(by simp),hsf,hv⟩).mono ?_
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Trace.fresh_le _ _).trans (shortPrice_bound hu))) (by positivity)
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Scalar7109.Layers
end
end
