-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc013
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSolid71 -/
section
/-! Partial differentiation and prolongation preserve the ordinary and
coefficient degree bounds needed for continuing the short equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

def PolyBox (k : Type) [Field k] [Algebra (Polynomial k) E] (w : ℕ)
    (R : MvPolynomial Coord E) : Prop :=
  ∀ i,∃ p : Polynomial k,p.natDegree ≤ w ∧ algebraMap (Polynomial k) E p = R.coeff i

theorem polyBox_map (h : Height h₀ w₀ Z₀) : PolyBox k w₀ (MvPolynomial.map ν Z₀) := by
  intro i
  refine ⟨Z₀.coeff i,?_,(coeff_map ..).symm⟩
  by_cases hi : i ∈ Z₀.support
  · exact (Nat.le_add_right _ _).trans (h _ hi)
  · rw [notMem_support_iff.mp hi,Polynomial.natDegree_zero];omega

theorem PolyBox.zero : PolyBox k w₀ (0 : MvPolynomial Coord E) :=
  fun i => ⟨0,by simp,by simp⟩

theorem PolyBox.add (h : PolyBox k w₀ R) (g : PolyBox k w₀ S) :
    PolyBox k w₀ (R+S) := by
  intro i
  obtain ⟨p,hp,hp'⟩ := h i
  obtain ⟨q,hq,hq'⟩ := g i
  exact ⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,by rw [map_add,hp',hq',MvPolynomial.coeff_add]⟩

theorem PolyBox.sum {F : Coord → MvPolynomial Coord E}
    (h : ∀ i,PolyBox k w₀ (F i)) : PolyBox k w₀ (∑ i,F i) := by
  induction (univ : Finset Coord) using Finset.induction_on with
  | empty => rw [sum_empty];exact PolyBox.zero
  | @insert i s hi ih => rw [sum_insert hi];exact (h i).add ih

theorem PolyBox.pd (h : PolyBox k w₀ R) (i : Coord) :
    PolyBox k w₀ (pderiv i R) := by
  intro j
  obtain ⟨p,hp,hp'⟩ := h (j+Finsupp.single i 1)
  refine ⟨p*((j i+1:ℕ):Polynomial k),?_,?_⟩
  · exact (Polynomial.natDegree_mul_le ..).trans (by rw [Polynomial.natDegree_natCast,add_zero];exact hp)
  · rw [map_mul,hp',map_natCast,coeff_pderiv,Nat.cast_add,Nat.cast_one]

theorem PolyBox.var (h : PolyBox k w₀ R) (i : Coord) :
    PolyBox k w₀ (MvPolynomial.X i * R) := by
  intro j
  rw [coeff_X_mul']
  split
  · exact h _
  · exact ⟨0,by simp,by simp⟩

theorem PolyBox.prolong (h : PolyBox k w₀ R) (hd : NaturalDeriv k d) (i : Coord) :
    PolyBox k w₀ (dr d 1 (after i) R) := by
  rw [dr_apply,one_mul]
  refine PolyBox.add ?_ (PolyBox.sum ?_)
  · intro j
    obtain ⟨p,hp,hp'⟩ := h j
    exact ⟨Polynomial.derivative p,(Polynomial.natDegree_derivative_le p).trans
      ((Nat.sub_le _ _).trans hp),by rw [shift_coeff,←hp',hd]⟩
  · intro j
    unfold after
    split
    · exact (h.pd j).var _
    · rw [zero_mul];exact PolyBox.zero

theorem Derived.polyBox (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) : PolyBox k w₀ S := by
  induction h with
  | base => exact hR
  | pd h i ih => exact ih.pd _
  | up h i ih => exact ih.prolong hd _

theorem PolyBox.descent (h : PolyBox k w₀ R) :
    ∃ F : MvPolynomial Coord (Polynomial k),MvPolynomial.map ν F = R ∧
      ∀ i,(F.coeff i).natDegree ≤ w₀ := by
  have he : R ∈ Set.range (MvPolynomial.map ν) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
    obtain ⟨p,_,hp⟩ := h i
    exact ⟨p,hp⟩
  obtain ⟨F,rfl⟩ := he
  refine ⟨F,rfl,fun i => ?_⟩
  obtain ⟨p,hp,hp'⟩ := h i
  rw [coeff_map] at hp'
  rwa [←IsFractionRing.injective (Polynomial k) E hp']

theorem Derived.total (h : Derived d R S) (hR : R.totalDegree ≤ w₀) :
    S.totalDegree ≤ w₀ := by
  suffices WeightCap (fun _ => 1) w₀ S from total_of_cap this
  induction h with
  | base => exact WeightCap.of_total hR
  | pd h i ih => exact (ih.pd i).mono (Nat.sub_le _ _)
  | up h i ih => exact dr_cap d _ _ WeightCap.one (after_one i) ih

theorem PolyBox.short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 247 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1036,1135000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (247*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) :
    ShortEq k S := (h.polyBox hd hR).short hw (h.total ht)

end Aster71
end

/-! Exclusion of the scalar invariant surface obstruction using
the one-free-coordinate rank and the uniform local lower bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

theorem scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Invariant.closed (h : Invariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

/-! Strong surface tariff in the presence of a second independent
physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ b₀ : ℕ}
  [Infinite E]

theorem JetData.solid [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hs : Speeds B₀ l s v₀)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hQ : Law R 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀)
    (hi : 3 ∈ R.vars) (bmax : b₀ ≤ 247) (hq : Prime R)
    (hR : PolyBox k h₀ R) (h₀' : h₀ ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (j₀ z) F = 0) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (7685000000/(l:ℚ)^2) := by
  obtain ⟨F,hF,hF',hS,hFs⟩ := haux
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  refine h.strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
    (by decide) hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
  intro P hP T' hT R' hder he
  have hmem : F ∈ P := he.heavy.contains (hs.ordinary_charge F)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hFs _ (hT hz)))
  refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
    (hder.short hd hR h₀' (hQ.ordinary.trans bmax))
    (chart_two hP (hR.short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
  · intro i
    rwa [hs.first,mul_one]

end Aster71
end
end

/- AsterGraph71 -/
section
/-! Linear laws A R+Q use a fourth coordinate J=(∂₂A)R. The graph
equation A J+(∂₂A)Q has nonzero last partial wherever A is a unit. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

structure Graph (E : Type) [Field E] where
  A : MvPolynomial Coord E
  Q : MvPolynomial Coord E
  lower : active A 2
  fixed : active Q 2
  univariate : active (pderiv 2 A) 0

namespace Graph
variable (G : Graph E)

def a := pderiv 2 G.A
def law := G.A * MvPolynomial.X 3 + G.Q
def eqn := G.A * MvPolynomial.X 3 + G.a * G.Q
def base (d : Derivation ℤ E E) := dr d 1 (after (2:Coord))
def last (d : Derivation ℤ E E) :=
  -(base d G.a)*G.Q - MvPolynomial.X 3*(base d G.A + MvPolynomial.X 3)
    - G.a*base d G.Q - MvPolynomial.X 3 * pderiv 2 G.Q

def motion (d : Derivation ℤ E E) : Motion E Coord where
  D := G.A
  R := base d G.A + MvPolynomial.X 3
  v := ![G.A*MvPolynomial.X 1,G.A*MvPolynomial.X 2,-G.Q,G.last d]
  value := 0

theorem pd_law : pderiv 3 G.law = G.A := by
  simp [law,Derivation.leibniz,G.lower.silent (by decide : (2:Coord)<3),
    G.fixed.silent (by decide : (2:Coord)<3)]

theorem pd_eqn : pderiv 3 G.eqn = G.A := by
  have ha : pderiv 3 G.a = 0 := G.univariate.silent (by decide)
  simp [eqn,Derivation.leibniz,G.lower.silent (by decide : (2:Coord)<3),
    G.fixed.silent (by decide : (2:Coord)<3),ha]

theorem rate_formula (d : Derivation ℤ E E) {R : MvPolynomial Coord E} (h : active R 2) :
    (G.motion d).differential d R = G.A*base d R - G.Q * pderiv 2 R := by
  simp only [Motion.differential,dr_apply,base,Fin.sum_univ_succ,motion,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have h3 : pderiv (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))) R = 0 :=
    h.silent (by decide)
  rw [h3]
  change G.A*shift d R + (G.A*MvPolynomial.X 1*pderiv 0 R +
    (G.A*MvPolynomial.X 2*pderiv 1 R + (-G.Q*pderiv 2 R + G.last d * 0))) =
    G.A * (1*shift d R + (MvPolynomial.X 1 * pderiv 0 R +
    (MvPolynomial.X 2 * pderiv 1 R + (0*pderiv 2 R + 0*0)))) - G.Q*pderiv 2 R
  ring

theorem diff_denom (d : Derivation ℤ E E) :
    (G.motion d).differential d (G.motion d).D =
      (G.motion d).D*(G.motion d).R-G.eqn := by
  change (G.motion d).differential d G.A = G.A * (base d G.A + MvPolynomial.X 3)-G.eqn
  rw [G.rate_formula d G.lower,eqn,a]
  ring

theorem diff_eqn (d : Derivation ℤ E E) :
    (G.motion d).differential d G.eqn = -(MvPolynomial.X 3+pderiv 2 G.Q)*G.eqn := by
  have ha : pderiv 2 G.a = 0 := G.univariate.silent (by decide)
  have hx : (G.motion d).differential d (MvPolynomial.X 3) = G.last d := by
    rw [Motion.differential,dr_X]
    rfl
  rw [eqn,map_add,Derivation.leibniz,Derivation.leibniz,hx,G.rate_formula _ G.lower,
    G.rate_formula (R:=G.a) _ (G.univariate.weaken (by decide : (0:Coord) ≤ 2)),G.rate_formula _ G.fixed]
  change G.A * G.last d + MvPolynomial.X 3 * (G.A*base d G.A-G.Q*G.a) +
    (G.a * (G.A*base d G.Q-G.Q*pderiv 2 G.Q) +
      G.Q * (G.A*base d G.a-G.Q*pderiv 2 G.a)) = _
  rw [ha,last]
  ring

theorem orbit (hd : ∀ c,δ (φ (C c)) = φ (C (d c)))
    (hv : ∀ i : Coord,i < 3 →
      φ ((G.motion d).v i) = φ G.A * δ (φ (MvPolynomial.X i)))
    (he : φ G.eqn = 0) (hu : φ G.A ≠ 0) :
    Orbit φ (G.motion d) d δ := by
  have hh := last_velocity (M:=G.motion d) hd hv G.eqn
  rw [he,G.diff_eqn,map_mul,he,mul_zero,map_zero,mul_zero,sub_zero,G.pd_eqn] at hh
  have hi := (mul_eq_zero.mp hh.symm).resolve_right hu
  have ho (R : MvPolynomial Coord E) :
      φ ((G.motion d).differential d R) = φ (G.motion d).D * δ (φ R) := by
    apply sub_eq_zero.mp
    rw [last_velocity (M:=G.motion d) hd hv R,hi,zero_mul]
  refine ⟨ho,hu,mul_left_cancel₀ (show φ (G.motion d).D ≠ 0 from hu) ?_⟩
  rw [←ho,G.diff_denom,map_sub,map_mul,he,sub_zero]

def point (x : Coord → E) : Coord → E :=
  fun i => if i = 3 then eval x G.a * x 3 else x i

theorem keep {R : MvPolynomial Coord E} (h : active R 2) :
    eval (G.point x) R = eval x R := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro i hi _
  have h' := h _ hi
  rw [eval_X,eval_X,point,ite_eq_right (by omega)]

theorem eval_eqn (h : eval x G.law = 0) : eval (G.point x) G.eqn = 0 := by
  rw [law,eval_add,eval_mul,eval_X] at h
  rw [eqn,eval_add,eval_mul,G.keep G.lower,eval_X,point,ite_eq_left rfl,
    eval_mul,G.keep (R:=G.a) (G.univariate.weaken (by decide : (0:Coord) ≤ 2)),G.keep G.fixed]
  change _ + eval x G.a * eval x G.Q = 0
  linear_combination (eval x G.a)*h

theorem regular (hx : Aligned d x 3) (he : eval x G.law = 0) (hu : eval x G.A ≠ 0) :
    (G.motion d).Regular d (G.point x) := by
  have hv (i : Coord) (hi : i < 3) :
      eval (G.point x) ((G.motion d).v i) = eval (G.point x) G.A *
        d (eval (G.point x) (MvPolynomial.X i)) := by
    rw [eval_X,point,ite_eq_right hi.ne,hx i hi,G.keep G.lower]
    fin_cases i
    · change eval (G.point x) (G.A*MvPolynomial.X 1) = eval x G.A * x 1
      rw [eval_mul,G.keep G.lower,eval_X];rfl
    · change eval (G.point x) (G.A*MvPolynomial.X 2) = eval x G.A * x 2
      rw [eval_mul,G.keep G.lower,eval_X];rfl
    · change eval (G.point x) (-G.Q) = eval x G.A * x 3
      rw [eval_neg,G.keep G.fixed]
      rw [law,eval_add,eval_mul,eval_X] at he
      exact (eq_neg_of_add_eq_zero_left he).symm
    · contradiction
  have ho := G.orbit (φ:=eval (G.point x)) (d:=d) (δ:=d)
    (fun c => by rw [eval_C,eval_C]) hv (G.eval_eqn he) (by rwa [G.keep G.lower])
  refine ⟨ho.denom,ho.rate,fun i => ?_⟩
  have hh := ho.coeff (MvPolynomial.X i)
  rw [Motion.differential,dr_X,eval_X] at hh
  exact hh

theorem jet (h : JetData f ι u d j T 3 n) : JetData f ι u d (G.point ∘ j) T 2 n := by
  refine ⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi => ?_⟩
  fin_cases i
  · exact h.aligned _ hz 0 (by decide)
  · exact h.aligned _ hz 1 (by decide)
  · contradiction
  · contradiction

end Graph
end Aster71
end
end

/- AsterGraphCost71 -/
section
/-! Sharp speeds of the polynomial motion on the fourth-coordinate graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {W : Coord → ℕ} {t : ℕ}

theorem active.reweight (h : active Q 2) {V : Coord → ℕ} (hQ : WeightCap W n Q)
    (he : ∀ i : Coord,i ≤ 2 → V i = W i) : WeightCap V n Q := by
  intro a ha
  have he' : Finsupp.weight V a = Finsupp.weight W a := by
    rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    have hy := h i ((mem_vars_iff_mem_support i).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hi⟩)
    rw [he _ hy]
  rw [he']; exact hQ _ ha

namespace Graph
variable (G : Graph E)

theorem charge_base (d : Derivation ℤ E E) (hw₁ : W 1 = W 0+t) (hw₂ : W 2 = W 1+t)
    (hQ : WeightCap W n Q) : WeightCap W (n+t) (base d Q) := by
  apply dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) _ hQ
  intro i
  fin_cases i
  · exact (WeightCap.var (w:=W) (1:Coord)).mono hw₁.le
  · exact (WeightCap.var (w:=W) (2:Coord)).mono hw₂.le
  · exact WeightCap.zero
  · exact WeightCap.zero

theorem charge (d : Derivation ℤ E E) (hw₁ : W 1 = W 0+t) (hw₂ : W 2 = W 1+t)
    (hw₃ : W 3 = s) (hw₀ : W 0 ≤ s) (ht : t ≤ s)
    (hA : WeightCap W (s-t) G.A) (hQ : WeightCap W (s+W 2) G.Q) :
    (G.motion d).Small W s := by
  have hx : WeightCap W s (MvPolynomial.X 3 : MvPolynomial Coord E) :=
    (WeightCap.var _).mono hw₃.le
  have hR := ((charge_base d hw₁ hw₂ hA).mono (by omega : s-t+t ≤ s)).add hx
  have hf : WeightCap W (s+s) (-(base d G.a)*G.Q) ∧
      WeightCap W (s+s) (G.a*base d G.Q) := by
    by_cases hh : W 2 ≤ s-t
    · have ha : WeightCap W (s-t-W 2) G.a := hA.pd 2
      constructor
      · exact ((charge_base d hw₁ hw₂ ha).neg.mul hQ).mono (by omega)
      exact (ha.mul (charge_base d hw₁ hw₂ hQ)).mono (by omega)
    have hh' : G.a = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨y,hy,hy'⟩ := coord_term h
      obtain ⟨a,rfl⟩ := lower_term hy'
      have h' := hA _ hy
      rw [map_add,Finsupp.weight_single,one_smul] at h'
      omega
    rw [hh',map_zero,neg_zero,zero_mul,zero_mul]
    exact ⟨WeightCap.zero,WeightCap.zero⟩
  refine ⟨hA.mono (Nat.sub_le _ _),hR,?_,hw₀⟩
  intro i
  fin_cases i
  · exact (hA.mul (WeightCap.var (1:Coord))).mono (by change _ ≤ W 0+s;omega)
  · exact (hA.mul (WeightCap.var (2:Coord))).mono (by change _ ≤ W 1+s;omega)
  · change WeightCap W (W 2+s) (-G.Q)
    exact hQ.neg.mono (by omega)
  change WeightCap W (W 3+s) (G.last d)
  rw [hw₃,last]
  exact ((hf.1.sub (hx.mul hR)).sub hf.2).sub ((hx.mul (hQ.pd 2)).mono (by omega))

structure Bounded (s v : ℕ) : Prop where
  pos : 0 < v
  wide : v ≤ s
  degA : G.A.totalDegree ≤ s
  degQ : G.Q.totalDegree ≤ s+1
  indA : WeightCap Fin.val (v-1) G.A
  indQ : WeightCap Fin.val (v+2) G.Q

variable {G}

theorem Bounded.ordinary (h : G.Bounded s v) (d : Derivation ℤ E E) :
    (G.motion d).Small (four s) s := by
  refine G.charge (t:=0) d rfl rfl rfl (show 1 ≤ s from h.pos.trans_le h.wide)
    (Nat.zero_le _) ?_ ?_
  · exact G.lower.reweight (WeightCap.of_total h.degA)
      (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  exact G.fixed.reweight (WeightCap.of_total h.degQ)
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)

theorem Bounded.index (h : G.Bounded s v) (d : Derivation ℤ E E) :
    (G.motion d).Small (three v) v := by
  refine G.charge (t:=1) d rfl rfl rfl (Nat.zero_le _) h.pos ?_ ?_
  · exact G.lower.reweight h.indA (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  exact G.fixed.reweight h.indQ (fun i hi => by fin_cases i <;> first | rfl | contradiction)

end Graph
end Aster71
end
end

/- AsterGraphSpecial71 -/
section
/-! A graph orbit produces the ordinary derivative jet. Conversely the
last-coordinate substitution carries a scalar orbit back to the graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
variable {G : Graph E}

def changeLast (G : Graph E) :
    MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E :=
  aeval (fun i => if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i)

theorem change_X (G : Graph E) (i : Coord) :
    G.changeLast (MvPolynomial.X i) = if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i :=
  aeval_X _ _

theorem change_C (G : Graph E) (c : E) : G.changeLast (C c) = C c :=
  G.changeLast.commutes c

theorem change_low (G : Graph E) (h : active Q 2) : G.changeLast Q = Q := by
  change G.changeLast.toRingHom Q = RingHom.id _ Q
  apply hom_congr_vars _ _ rfl
  · exact RingHom.ext (fun c => G.change_C c)
  intro i hi _
  have hv := h _ hi
  exact (G.change_X i).trans (ite_eq_right (by omega))

theorem change_eqn (G : Graph E) : G.changeLast G.eqn = G.a * G.law := by
  rw [eqn,map_add,map_mul,G.change_X,ite_eq_left rfl,map_mul,
    G.change_low G.lower,G.change_low G.fixed,G.change_low (Q:=G.a) (active_pd G.lower),law]
  ring

theorem from_scalar (h : Orbit φ (scalarMotion d G.law) d δ) (he : φ G.law = 0) :
    Orbit (φ.comp G.changeLast.toRingHom) (G.motion d) d δ := by
  have hu : φ G.A ≠ 0 := by
    have h₀ : φ (pderiv 3 G.law * pderiv 3 G.law) ≠ 0 := h.denom
    rw [map_mul,G.pd_law] at h₀
    exact left_ne_zero_of_mul h₀
  apply G.orbit
  · intro c
    change δ (φ (G.changeLast (C c))) = φ (G.changeLast (C (d c)))
    rw [G.change_C,G.change_C,h.base]
  · intro i hi
    change φ (G.changeLast ((G.motion d).v i)) =
      φ (G.changeLast G.A) * δ (φ (G.changeLast (MvPolynomial.X i)))
    rw [G.change_low G.lower,G.change_X,ite_eq_right hi.ne]
    fin_cases i
    · change φ (G.changeLast (G.A * MvPolynomial.X 1)) =
        φ G.A * δ (φ (MvPolynomial.X 0))
      rw [map_mul,G.change_low G.lower,G.change_X,ite_eq_right (by decide),map_mul,h.lower 1]
      rfl
    · change φ (G.changeLast (G.A * MvPolynomial.X 2)) =
        φ G.A * δ (φ (MvPolynomial.X 1))
      rw [map_mul,G.change_low G.lower,G.change_X,ite_eq_right (by decide),map_mul,h.lower 2,h.lower 1]
      rfl
    · change φ (G.changeLast (-G.Q)) = φ G.A * δ (φ (MvPolynomial.X 2))
      rw [map_neg,G.change_low G.fixed,map_neg]
      rw [law,map_add,map_mul] at he
      rw [←eq_neg_of_add_eq_zero_left he,h.lower 3,h.lower 2]
      rfl
    · contradiction
  · change φ (G.changeLast G.eqn) = 0
    rw [G.change_eqn,map_mul,he,mul_zero]
  change φ (G.changeLast G.A) ≠ 0
  rwa [G.change_low G.lower]

def jets (φ : MvPolynomial Coord E →+* F) (δ : Derivation ℤ F F) :=
  eval₂Hom (baseMap φ) (fun i : Coord => δ^[i.val] (φ (MvPolynomial.X 0)))

theorem jet_X (i : Coord) :
    jets φ δ (MvPolynomial.X i) = δ^[i.val] (φ (MvPolynomial.X 0)) :=
  eval₂Hom_X' ..

theorem jet_C (c : E) : jets φ δ (C c) = φ (C c) := eval₂Hom_C ..

theorem graph_jet (h : Orbit φ (G.motion d) d δ) {i : Coord} (hi : i < 3) :
    jets φ δ (MvPolynomial.X i) = φ (MvPolynomial.X i) := by
  have h₀ := h.coeff (MvPolynomial.X 0)
  have h₁ := h.coeff (MvPolynomial.X 1)
  rw [Motion.differential,dr_X] at h₀ h₁
  change φ (G.A*MvPolynomial.X 1) = φ G.A * δ (φ (MvPolynomial.X 0)) at h₀
  change φ (G.A*MvPolynomial.X 2) = φ G.A * δ (φ (MvPolynomial.X 1)) at h₁
  rw [map_mul] at h₀ h₁
  have hu : φ G.A ≠ 0 := h.denom
  have ht := mul_left_cancel₀ hu h₀
  have ht' := mul_left_cancel₀ hu h₁
  rw [jet_X]
  fin_cases i
  · rfl
  · exact ht.symm
  · exact ((congrArg δ ht.symm).trans ht'.symm)
  · contradiction

theorem lowers (h : Orbit φ (G.motion d) d δ) (hQ : active Q 2) : jets φ δ Q = φ Q :=
  hom_congr_vars (RingHom.ext fun c => jet_C c)
    (fun i hi _ => graph_jet h (by have := hQ _ hi;omega)) rfl

theorem law_jet (h : Orbit φ (G.motion d) d δ) : jets φ δ G.law = 0 := by
  have h₂ := h.coeff (MvPolynomial.X 2)
  rw [Motion.differential,dr_X] at h₂
  change φ (-G.Q) = φ G.A * δ (φ (MvPolynomial.X 2)) at h₂
  have hh : jets φ δ (MvPolynomial.X 3) = δ (φ (MvPolynomial.X 2)) :=
    by
      rw [←graph_jet h (i:=2) (by decide),jet_X,jet_X]
      exact Function.iterate_succ_apply' δ 2 _
  rw [law,map_add,map_mul,lowers h G.lower,lowers h G.fixed,hh,←h₂,map_neg,neg_add_cancel]

theorem restore (h : Orbit φ (G.motion d) d δ) (he : φ G.eqn = 0) :
    (jets φ δ).comp G.changeLast.toRingHom = φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change jets φ δ (G.changeLast (C c)) = _
    rw [G.change_C,jet_C]
  intro i
  change jets φ δ (G.changeLast (MvPolynomial.X i)) = _
  rw [G.change_X]
  split
  · subst i
    have hu : φ G.A ≠ 0 := h.denom
    apply mul_left_cancel₀ hu
    have hj := law_jet h
    rw [law,map_add,map_mul,lowers h G.lower,lowers h G.fixed] at hj
    rw [eqn,map_add,map_mul,map_mul] at he
    rw [map_mul,lowers h (Q:=G.a) (active_pd G.lower)]
    linear_combination (φ G.a)*hj - he
  exact graph_jet h (by omega)

theorem sees (h : Orbit φ (G.motion d) d δ) (he : φ G.eqn = 0)
    (hx : x ∈ zeroLocus E (RingHom.ker φ)) (hu : eval x G.A ≠ 0) :
    Sees φ (G.motion d) δ x := by
  intro L hL hv hh
  refine regular_point hx (H:=G.eqn) he (by rwa [G.pd_eqn]) hL hv ?_
  intro i
  exact hh _ ((graph_jet h (i:=i.castSucc) (show i.val < 3 from i.isLt)).symm.trans (jet_X _))

end Graph
end Aster71
end
end

/- AsterGraphRank71 -/
section
/-! Rank of the coefficient block for a singular invariant graph
component over a rational-function base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

variable [Algebra k F] [Infinite E]

theorem Reconstruction.graph_old (g : Reconstruction φ b ι (ν Polynomial.X)
    (G.motion d) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 37236) :
    OldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den := by
  have hb : baseMap (Graph.jets φ g.deriv) = baseMap φ :=
    RingHom.ext fun c => Graph.jet_C c
  have hx : Graph.jets φ g.deriv (MvPolynomial.X 0) = φ (MvPolynomial.X 0) :=
    Graph.graph_jet g.orbit (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hb,hx]
    exact g.physical hc' he.var hf hn hs
  · rwa [hb]
  · intro c
    have hd : g.deriv (baseMap φ (lifted E c)) =
        baseMap φ (d (lifted E c)) := g.orbit.base _
    rw [←hc,hd,he.constant,map_zero]
  · intro i
    rw [hx,Graph.jet_X]

theorem Reconstruction.graph_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (G.motion d).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : G.eqn ∈ RingHom.ker φ) (hR' : ShortEq k G.law)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ₀ := newPoint E H g.num g.den
  let θ := θ₀.comp G.changeLast
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.graph_old hd hc hι hf hp hr.bounds.2.2.1
  have hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ := by
    intro R h'
    have hh : Graph.jets φ g.deriv (G.changeLast R) = 0 := ho.specialize h h'
    have eq := RingHom.congr_fun (Graph.restore g.orbit hR) R
    exact eq.symm.trans hh
  have hgen : θ₀ G.law = 0 :=
    ho.extend h hchar (Graph.law_jet g.orbit) hR'
  have hsep : Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law) ≠ 0 := by
    rw [G.pd_law,Graph.lowers g.orbit G.lower]
    exact g.orbit.denom
  have hor : Orbit θ.toRingHom (G.motion d) d δ :=
    Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
  have hθ : θ (MvPolynomial.X (G.motion d).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0)) = _
    rw [G.change_X,ite_eq_right (by decide),newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
  change θ₀ (G.changeLast G.eqn) = 0
  rw [G.change_eqn,map_mul,hgen,mul_zero]

end Aster71
end
end

/- AsterGraphClear71 -/
section
/-! Clearing J from a weighted equation loses one power of A per
occurrence. The cleared degree is bounded even for huge determinants. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Projection

theorem back (h : active Q 2) : lower E (sectionAt 0 Q) = Q := by
  change ((lower E).comp (sectionAt 0)).toRingHom Q = RingHom.id _ Q
  apply hom_congr_vars _ _ rfl
  · ext a;simp [sectionAt,lower]
  intro i hi _
  have he := h _ hi
  fin_cases i
  · simp [sectionAt,lower]
  · simp [sectionAt,lower]
  · simp [sectionAt,lower]
  · contradiction

end Projection
namespace Graph

variable {G : Graph E} {k : ℕ}

def merged (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :=
  monomial (a.erase 3) c * (-(G.a*G.Q))^(a 3) * G.A^(k-a 3)

theorem merged_mask (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :
    WeightCap (mask 2) 0 (G.merged a c k) := by
  have hu : WeightCap (mask 2) 0 G.a := kept_iff.mpr (active_pd G.lower)
  have hv : WeightCap (mask 2) 0 (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    apply kept_iff.mpr
    intro i hi
    by_cases he : c = 0
    · simp [he] at hi
    rw [vars_monomial he] at hi
    have hi' := hi
    by_contra he
    have hi'' : i=3 := by omega
    rw [hi'',Finsupp.support_erase] at hi'
    exact notMem_erase _ _ hi'
  exact ((hv.mul ((hu.mul (kept_iff.mpr G.fixed)).neg.pow (a 3))).mul
    ((kept_iff.mpr G.lower).pow (k-a 3))).mono (by simp)

theorem Bounded.merged_cap (h : G.Bounded s v) (a : Coord →₀ ℕ) (c : E)
    (ha : Finsupp.weight (four s) a ≤ k*s) :
    WeightCap (fun _ => 1) (2*(k*s)) (G.merged a c k) := by
  rw [four_fee] at ha
  have hs : 0 < s := h.pos.trans_le h.wide
  have hh : a 3 ≤ k := Nat.le_of_mul_le_mul_left
    (show s * a 3 ≤ s*k by rw [mul_comm s k];omega) hs
  have h₀ : WeightCap (fun _ => 1) (a 0 + a 1 + a 2)
      (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    intro i hi
    have hh' := mem_singleton.mp (support_monomial_subset hi)
    subst i
    have ht : (fun _ : Coord => (1:ℕ)) = four 1 := by
      funext i;fin_cases i <;> rfl
    rw [ht,four_fee];simp
  have h₁ : WeightCap (fun _ => 1) s G.A := WeightCap.of_total h.degA
  have h₂ : WeightCap (fun _ => 1) (2*s) (-(G.a*G.Q)) :=
    (((h₁.pd 2).mul (WeightCap.of_total h.degQ)).neg).mono (by omega)
  apply ((h₀.mul (h₂.pow (a 3))).mul (h₁.pow (k-a 3))).mono
  rw [Nat.sub_mul,mul_left_comm (a 3) 2]
  rw [mul_comm s (a 3)] at ha
  omega

theorem merged_equiv (G : Graph E) (a : Coord →₀ ℕ) (c : E) (h : a 3 ≤ k) :
    Ideal.Quotient.mk (Ideal.span {G.eqn}) (G.merged a c k) =
      Ideal.Quotient.mk (Ideal.span {G.eqn}) ((monomial a c)*G.A^k) := by
  let π := Ideal.Quotient.mk (Ideal.span {G.eqn})
  have he : π (-(G.a*G.Q)) = π (MvPolynomial.X 3)*π G.A := by
    rw [←map_mul,mul_comm (MvPolynomial.X 3)]
    have hh : π G.eqn = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change π (G.A * MvPolynomial.X 3 + G.a * G.Q) = 0 at hh
    rw [map_add] at hh
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hh).symm
  have ha : monomial a c = monomial (a.erase 3) c * MvPolynomial.X 3 ^ (a 3) := by
    rw [←monomial_add_single]
    apply congrArg (fun y : Coord →₀ ℕ => monomial y c)
    ext j
    by_cases hj : j = 3 <;> simp [hj]
  change π (G.merged a c k) = π (monomial a c * G.A^k)
  rw [merged,map_mul,map_mul,map_pow,he,map_pow,ha,map_mul,map_mul,map_pow,map_pow,
    mul_pow,←mul_assoc,mul_assoc _ (π G.A ^ _),←pow_add,Nat.add_sub_of_le h]

theorem Bounded.clear (h : G.Bounded s v) (hQ : WeightCap (four s) (k*s) Q) :
    ∃ F, active F 2 ∧ F.totalDegree ≤ 2*(k*s) ∧
      F-Q*G.A^k ∈ Ideal.span {G.eqn} := by
  let F := ∑ a ∈ Q.support,G.merged a (Q.coeff a) k
  refine ⟨F,kept_iff.mp (WeightCap.sum fun a _ => G.merged_mask _ _ _),
    total_of_cap (WeightCap.sum fun a ha => h.merged_cap _ _ (hQ _ ha)),?_⟩
  apply Ideal.Quotient.eq.mp
  unfold F
  conv_rhs => rw [as_sum Q,sum_mul]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  apply G.merged_equiv i
  have hx := hQ _ hi
  rw [four_fee] at hx
  exact Nat.le_of_mul_le_mul_left (show s * i 3 ≤ s*k by rw [mul_comm s k];omega)
    (h.pos.trans_le h.wide)

end Graph
end Aster71
end
end

/- AsterGraphTangent71 -/
section
/-! Invariance on the graph is controlled by a single equation on its
three-coordinate projection. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Projection
variable {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {q t : MvPolynomial (Fin 3) E}

theorem repeated [CharP E p] (hp : P.IsPrime) (he : base P = Ideal.span {q})
    (ht : D (Projection.lower E q) ∉ P) (hn : n < p)
    (h : Still D P n (Projection.lower E t)) (ht' : t ≠ 0) :
    n*q.totalDegree ≤ t.totalDegree := by
  have hq : Projection.lower E q ∈ P := show q ∈ base P from he.symm ▸ Ideal.mem_span_singleton_self _
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h₁ : t ∈ base P := h.now
    rw [he,Ideal.mem_span_singleton] at h₁
    obtain ⟨t,rfl⟩ := h₁
    have hg := right_ne_zero_of_mul ht'
    rw [map_mul,mul_comm] at h
    have h₂ := ih (by omega) (Still.cancel hp hq ht (excludes_cast hp (by omega)) h) hg
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht') hg,Nat.succ_mul]
    omega

end Projection

namespace Graph
open Projection
variable {G : Graph E} {q : MvPolynomial (Fin 3) E} {k : ℕ} {c : ℚ}

theorem tangent (G : Graph E) (d : Derivation ℤ E E) :
    Tangent ((G.motion d).differential d) (Ideal.span {G.eqn}) := by
  apply Tangent.principal
  rw [G.diff_eqn]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem Bounded.extend (h : G.Bounded s v) (hp : P.IsPrime)
    (hG : G.eqn ∈ P) (hu : G.A ∉ P) (he : Projection.base P = Ideal.span {q})
    (hq : (G.motion d).differential d (Projection.lower E q) ∈ P) :
    Tangent ((G.motion d).differential d) P := by
  let D := (G.motion d).differential d
  have hq' : Projection.lower E q ∈ P :=
    show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
  have hG' : Ideal.span {G.eqn} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hG
  intro F hF
  have hs : 0 < s := h.pos.trans_le h.wide
  obtain ⟨H,hH,_,hm⟩ := h.clear (weight_ordinary (W:=four s) (k:=s)
    (fun i => by fin_cases i <;> simp [four] <;> omega) F)
  have hH' : sectionAt 0 H ∈ Projection.base P := by
    change Projection.lower E (sectionAt 0 H) ∈ P
    rw [Projection.back hH]
    simpa using P.add_mem (hG' hm) (Ideal.mul_mem_right (G.A^F.totalDegree) _ hF)
  have hd : D H ∈ P := by
    rw [←Projection.back hH]
    rw [he,Ideal.mem_span_singleton] at hH'
    obtain ⟨U,hU⟩ := hH'
    rw [hU,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact P.add_mem (Ideal.mul_mem_right _ _ hq') (Ideal.mul_mem_left _ _ hq)
  have hv : D (H-F*G.A^F.totalDegree) ∈ P := hG' (G.tangent d _ hm)
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
  have ht := P.sub_mem hd hv
  rw [sub_sub_cancel] at ht
  have hw := P.sub_mem ht (Ideal.mul_mem_right (D (G.A^F.totalDegree)) _ hF)
  rw [add_sub_cancel_left] at hw
  exact (hp.mem_or_mem hw).resolve_left (fun e => hu (hp.mem_of_pow_mem _ e))

theorem Bounded.transverse [CharP E p] (h : G.Bounded s v) (hp : P.IsPrime)
    (hG : G.eqn ∈ P) (hu : G.A ∉ P) (he : Projection.base P = Ideal.span {q})
    (hQ : WeightCap (four s) (k*s) Q)
    (ht : Still ((G.motion d).differential d) P n Q) (hn : n < p)
    (hd : 2*(k*s) < n*q.totalDegree)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ Q ∉ I) :
    Tangent ((G.motion d).differential d) P := by
  apply h.extend hp hG hu he
  by_contra hq
  obtain ⟨F,hF,hF',hm⟩ := h.clear hQ
  have hst : Still ((G.motion d).differential d) P n (Projection.lower E (sectionAt 0 F)) := by
    rw [Projection.back hF]
    have hh := (G.tangent d).inside ((Ideal.span_singleton_le_iff_mem _).mpr hG) hm n
    apply Still.mem_ideal.mp
    simpa using (Still.ideal _ _ n).add_mem (Still.mem_ideal.mpr hh) (Still.mem_ideal.mpr (ht.mul (G.A^k)))
  have hne : sectionAt 0 F ≠ 0 := by
    intro hh
    obtain ⟨I,hi,hle,hI,hnot⟩ := hf
    have hh' := Projection.back hF
    rw [hh,map_zero] at hh'
    have he' : Ideal.span {G.eqn} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hI
    have hx := he' hm
    rw [←hh',zero_sub,Ideal.neg_mem_iff] at hx
    exact hnot ((hi.mem_or_mem hx).resolve_right (fun e => hu (hle (hi.mem_of_pow_mem _ e))))
  exact hd.not_ge ((repeated hp he hq hn hst hne).trans ((section_degree 0 F).trans hF'))

end Graph
end Aster71
end
end

/- AsterGraphTest71 -/
section
/-! The shifted determinant forces invariance on any graph surface
which exceeds the stated two-dimensional price. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
open Projection
variable {G : Graph E} {c : ℚ}

theorem Bounded.test [CharP E p] [Infinite E] (h : G.Bounded s v)
    (hB : B.S = four s) (hv : B.T = three v) (hs : s ≤ 19)
    (h₀ : 2000000 < p)
    (hh : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, (G.motion d).Regular d (j z))
    (hG : G.eqn ∈ P) (hu : G.A ∉ P)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ (G.motion d).check d basis ι u n r.x ∉ I) :
    Tangent ((G.motion d).differential d) P ∧
      (G.motion d).check d basis ι u n r.x ∈ P := by
  have h₁ : (G.motion d).Small B.S s := by rw [hB];exact h.ordinary d
  have h₂ : (G.motion d).Small B.T v := by rw [hv];exact h.index d
  have ht := hh.singular_graph hr hn hJ hm rfl h₁ h₂
  refine ⟨?_,ht 0 (by decide)⟩
  have hq := base_dim hh.prime hh.dim_eq hG (by rwa [G.pd_eqn])
  let _ := hh.prime
  have hp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨q,_,he⟩ := prime_surface hp hq
  obtain ⟨hd,hx,hx',_,_,_,hg,_⟩ := hr.bounds
  by_cases hdeg : 2*q.totalDegree+1000 ≤ r.graph
  · apply h.extend hh.prime hG hu he
    have hw : 0 < s := (h.pos.trans_le h.wide)
    have hv' := h.pos
    have hcost : Tariff B s v (Projection.lower E q) (2*q.totalDegree) := by
      have hb : (Projection.lower E q).totalDegree ≤ q.totalDegree := totalDegree_rename_le _ _
      constructor
      · rw [hB]
        exact (weight_ordinary (k:=s) (fun i => by fin_cases i <;> simp [four] <;> omega) _).mono
          (Nat.mul_le_mul_right _ (by omega))
      · rw [hv]
        apply (weight_ordinary (k:=2*v) (fun i => by fin_cases i <;> simp [three] <;> omega) _).mono
        rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
    have hq' : Projection.lower E q ∈ P :=
      show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
    apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by omega)
    intro z hz
    exact (Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
  have hy : basis.d ≤ r.x := by omega
  apply h.transverse hh.prime hG hu he ((h.ordinary d).check _ basis ι u hy hn) ht (by omega) _ hf
  have hn' : r.x*r.x+2*r.x-basis.d*basis.d ≤ r.graph*18468 := by
    have hw := hr.charges.2.1
    unfold Rate.wt at hw
    exact (Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
  have hmax := Nat.mul_le_mul hn' hs
  omega

end Graph
end Aster71
end
end

/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

theorem JetData.assemble
    (h : JetData f ι u d j₀ T i₀ n) (hM : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (j₀ z))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hp : D.IsPrime) (ht : 1<T.card) (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E D)
    (htan : Tangent (M.differential d) D)
    (hsep : M.differential d M.D-M.D*M.R ∈ D)
    (hcheck : M.check d b ι u n r.x ∈ D) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), D = RingHom.ker φ ∧
      Nonempty (Reconstruction φ b ι u M d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D hp
  obtain ⟨z,hz,y,hy,he⟩ := Finset.one_lt_card.mp ht
  have hD : φ M.D ≠ 0 := by
    intro h'
    exact (hreg z hz).unit (by rw [←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD hsep
  have hm : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a := by
    rw [hM]
    intro a ha
    have hx : MvPolynomial.X 0-MvPolynomial.C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
    have h' (x : K) (hx' : x ∈ T) : j₀ x 0 = a := by
      have hl := hs _ hx' _ hx
      rwa [MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
        sub_eq_zero] at hl
    exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨a,ha,ha',q,hq,hq'⟩ := hδ.pair (b:=b) h.constant h.unit
    h.char h.fresh hm (by omega : b.d < r.x) hn (RingHom.mem_ker.mp hcheck)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩

structure PhysicalBase (k : Type) [Field k] {E : Type} [Field E]
    [Algebra (Polynomial k) E] (d : Derivation ℤ E E) (ι : K →+* E)
    (n : ℕ) : Prop where
  inclusion : ∃ κ₀ : K →+* k,ι = (lifted E).comp κ₀
  deriv : NaturalDeriv k d
  char : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0
  length : 1074472 ≤ n
  upper : n ≤ 2130706433

theorem graph_load_aux {c L C₀ : ℚ} (hv : 0 < v₀) (hv' : v₀ ≤ 4)
    (hl : 0 < L) (h₂ : m=1 ∨ m=2)
    (hC : L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1) ≤ C₀)
    (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    ((3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ)) *
      ((7*(m+1)+1:ℕ):ℚ)^(m+1) < c*C₀*((m+1).factorial:ℚ) := by
  have h0 : 0 ≤ 95000/2*(64000/2:ℚ)^m := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
  rcases h₂ with rfl|rfl <;> interval_cases v₀ <;>
    norm_num [Nat.factorial] <;> linarith only [hl]

theorem graph_load (hb : PhysicalBase k d ι n)
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 4)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1) (h₂ : m=1 ∨ m=2)
    {c : ℚ} (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    Cap (load (RingHom.ker φ) T j₀ (fun _ => 1)) (m+1)
      (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)) := by
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (G.motion d) g.deriv (j₀ z) :=
    fun z hz => Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
  have hn := hb.length
  have hx' := hr.bounds.2.2.1
  have hg := g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp := RingHom.ker_isPrime φ
  have hl : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hv' := hx.pos
  have ht := hx.wide
  have hw (i : Coord) (hi : i ≠ 0) : 1 ≤ three v₀ i := by
    fin_cases i
    · contradiction
    · exact le_rfl
    · exact (by decide : 1 ≤ 2)
    · exact hv'
  have hk := g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
    (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
    refine Box.grow_coeff (by split <;> decide) ?_ ?_ hm
    · intro i
      apply le_trans _ ha
      rw [hB]
      exact Nat.mul_le_mul (by split <;> decide) (by fin_cases i <;> simp [four] <;> omega)
    · intro i
      apply le_trans _ hb'
      rw [hV]
      fin_cases i <;> simp [three] <;> split_ifs <;> omega
  intro z hz
  have hsep : MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn) ≠ 0 := by
    rw [G.pd_eqn]; exact (hreg z hz).unit
  rcases h₂ with rfl | rfl
  · exact regular_two hp hm (hs z hz) hG hsep
  exact ⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

/- AsterGraphPrime71 -/
section
/-! The graph can have factors supported on the denominator locus.
One prime component contains every sample with nonzero denominator. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph

variable {G : Graph E} {R : MvPolynomial Coord E}

theorem last_free (h : active R 2) : R.degreeOf 3 = 0 := by
  by_contra he
  have := h 3 (mem_vars_iff_degreeOf_ne_zero.mpr he)
  contradiction

theorem eqn_degree (G : Graph E) : G.eqn.degreeOf 3 ≤ 1 := by
  apply (degreeOf_add_le 3 _ _).trans
  apply max_le
  · exact (degreeOf_mul_le ..).trans (by rw [last_free G.lower,degreeOf_X_self])
  exact (degreeOf_mul_le ..).trans (by
    rw [last_free (R:=G.a) (active_pd G.lower),last_free G.fixed];decide)

structure Component (G : Graph E) (R : MvPolynomial Coord E) : Prop where
  prime : Prime R
  factor : R ∣ G.eqn
  unit : G.A ∉ Ideal.span {R}
  minimal : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → G.A ∉ I → G.eqn ∈ I → R ∈ I

theorem component (he : eval x G.eqn = 0) (hu : eval x G.A ≠ 0) :
    ∃ R, G.Component R := by
  let P := RingHom.ker (eval x)
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have hh : pderiv 3 G.eqn ∉ P := by rw [G.pd_eqn];exact hu
  have hn : G.eqn ≠ 0 := by intro h;exact hh (by rw [h,map_zero];exact Ideal.zero_mem _)
  obtain ⟨R,hr,hr',C,hC⟩ := prime_at hp (show G.eqn ∈ P from he) hn
  have hA : G.A = R * pderiv 3 C + C * pderiv 3 R := by
    rw [←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have hv : pderiv 3 R ≠ 0 := by
    intro hv
    rw [hv,mul_zero,add_zero] at hA
    exact hu (show G.A ∈ P from hA.symm ▸ Ideal.mul_mem_right _ _ hr)
  have hl : C.degreeOf 3 = 0 := by
    have hw := G.eqn_degree
    have hc : C ≠ 0 := right_ne_zero_of_mul (hC ▸ hn : R*C ≠ 0)
    have hr₀ : R.degreeOf 3 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp
      (by by_contra h;exact hv (pderiv_eq_zero_of_notMem_vars h))
    rw [hC,degreeOf_mul_eq hr'.ne_zero hc] at hw
    omega
  have hs : pderiv 3 C = 0 := pderiv_eq_zero_of_notMem_vars fun h =>
    mem_vars_iff_degreeOf_ne_zero.mp h hl
  rw [hs,mul_zero,zero_add] at hA
  refine ⟨R,hr',⟨C,hC⟩,fun hx => hu (show G.A ∈ P from
    (Ideal.span_singleton_le_iff_mem P).mpr hr hx),?_⟩
  intro I hi hi' h
  rw [hC] at h
  exact (hi.mem_or_mem h).resolve_right (fun hc =>
    hi' (hA.symm ▸ Ideal.mul_mem_right _ _ hc))

theorem Component.sites (h : G.Component R) (he : eval x G.eqn = 0) (hu : eval x G.A ≠ 0) :
    x ∈ zeroLocus E (Ideal.span {R}) := by
  have hr := h.minimal _ (RingHom.ker_isPrime (eval x)) hu he
  intro p hp
  rw [aeval_eq_eval]
  exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval x))).mpr hr hp

theorem Component.fixed (h : G.Component R) (d : Derivation ℤ E E) :
    Tangent ((G.motion d).differential d) (Ideal.span {R}) := by
  have hi := Ideal.isPrime_span_singleton_of_prime h.prime
  have hr : R ∈ Ideal.span {R} := Ideal.mem_span_singleton_self _
  have he : G.eqn ∈ Ideal.span {R} := Ideal.mem_span_singleton.mpr h.factor
  have ht : (G.motion d).differential d G.eqn ∈ Ideal.span {R} := by
    rw [G.diff_eqn];exact Ideal.mul_mem_left _ _ he
  obtain ⟨C,hC⟩ := h.factor
  have hc : C ∉ Ideal.span {R} := by
    intro hc
    apply h.unit
    rw [←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_right _ _ hc)
  apply Tangent.principal
  rw [hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at ht
  have hh := Ideal.sub_mem _ ht (Ideal.mul_mem_right ((G.motion d).differential d C) _ hr)
  rw [add_sub_cancel_left] at hh
  exact (hi.mem_or_mem hh).resolve_left hc

end Graph
end Aster71
end
end

end
