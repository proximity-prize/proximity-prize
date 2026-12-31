import ProximityPrize.SubmissionLower.Arc026

set_option linter.all false
set_option Elab.async false

section UnitSpireChange
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P A B : Polynomial k} {W : Coord → Polynomial k}

def bump (B : Polynomial k) (W : Coord → Polynomial k) (i : Coord) :=
  cc (B^(i.val+1))*xx i + cc (W i)
def renameJet (B : Polynomial k) (W : Coord → Polynomial k) (x : Shape) :=
  bump B W 0^x 0 * bump B W 1^x 1 * bump B W 2^x 2 * bump B W 3^x 3
def changeJet (B : Polynomial k) (W : Coord → Polynomial k) (h : ℕ) (F : Form k) :=
  ∑ x ∈ F.support,cc (F.coeff x * B^(h-(x.degree+ord x))) * renameJet B W x

def Modest (d e : ℕ) (B : Polynomial k) (W : Coord → Polynomial k) :=
  B.natDegree ≤ e ∧ ∀ i,(W i).natDegree ≤ d+(i.val+1)*e

theorem Modest.cap (ht : Modest d e B W) (i : Coord) :
    Cap d (d+(i.val+1)*e) i.val (bump B W i) := by
  refine Cap.add (((Cap.const d _).mul (Cap.var d i)).mono ?_ (by omega))
    ((Cap.const d _).mono (ht.2 i) (Nat.zero_le _))
  rw [Polynomial.natDegree_pow,add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht.1) _

theorem Modest.rename (ht : Modest d e B W) (x : Shape) :
    Cap d (d*x.degree + (x.degree+ord x)*e) (ord x) (renameJet B W x) := by
  unfold renameJet
  refine (((((ht.cap 0).power (x 0)).mul ((ht.cap 1).power (x 1))).mul
    ((ht.cap 2).power (x 2))).mul ((ht.cap 3).power (x 3))).mono ?_ ?_
  · rw [ord_eq,deg_eq]
    norm_num
    exact le_of_eq (by ring)
  · rw [ord_eq]
    norm_num
    omega

theorem Modest.translated (ht : Modest d e B W) (F : Form k) :
    Cap d (altitude d F+(F.totalDegree+Raw.index F)*e) (Raw.index F)
      (changeJet B W (F.totalDegree+Raw.index F) F) := by
  apply Cap.sum
  intro x hx
  have hh : ord x ≤ Raw.index F := Finset.le_sup (f:=ord) hx
  refine ((Cap.const d _).mul (ht.rename x)).mono ?_ (by omega)
  have he : x.degree+ord x ≤ F.totalDegree + Raw.index F := Nat.add_le_add (le_totalDegree hx) hh
  have hz := Nat.add_le_add_left (Polynomial.natDegree_mul_le
    (p:=F.coeff x) (q:=B^(F.totalDegree+Raw.index F-(x.degree+ord x)))) (0:ℕ)
  rw [zero_add,zero_add,Polynomial.natDegree_pow] at hz
  have hv := hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht.1) _)
  have hp := Nat.sub_add_cancel he
  have hj := congrArg (fun r : ℕ => r*e) hp
  rw [add_mul] at hj
  have hy := Raw.ceiling d F x hx
  omega

variable {L : Type} [CommRing L]
theorem change_value (ψ : Form k →+* L) (φ : Polynomial k →+* L)
    (hc : ∀ a, ψ (cc a)=φ a) (ys : Coord → L)
    (hy : ∀ i, ψ (bump B W i)=φ B^(i.val+1)*ys i) (F : Form k)
    (hh : F.totalDegree + Raw.index F ≤ h) :
    ψ (changeJet B W h F) = φ B^h * eval₂Hom φ ys F := by
  conv => rhs;rhs;arg 2;rw [F.as_sum]
  rw [changeJet,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hi : x.degree+ord x≤h :=
    (Nat.add_le_add (le_totalDegree hx) (Finset.le_sup (f:=ord) hx)).trans hh
  rw [renameJet,map_mul,hc,map_mul,map_pow,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    hy,hy,hy,hy,eval₂Hom_monomial,Finsupp.prod_fintype,Fin.prod_univ_four]
  · have he : h-(x.degree+ord x)+x 0+2*x 1+3*x 2+4*x 3=h := by rw [deg_eq,ord_eq] at hi ⊢;omega
    conv => rhs;lhs;arg 2;rw [←he]
    simp only [pow_add,mul_pow,←pow_mul]
    norm_num
    ring
  exact fun _ => pow_zero _

end Aster71.Spire
end
end UnitSpireChange

section UnitSpireApprox
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P A B : Polynomial k} {W : Coord → Polynomial k}

open Polynomial in
def above (A B : Polynomial k) : ℕ → Polynomial k
  | 0 => A
  | n+1 => B * derivative (above A B n) - Polynomial.C (n+1 : k) * derivative B * above A B n

def headJet (A B : Polynomial k) := fun i : Coord => above A B i.val

open Polynomial in
theorem modest_jet (ha : A.natDegree ≤ d+e) (hb : B.natDegree ≤ e) :
    Modest d e B (headJet A B) := by
  suffices ∀ n : ℕ,(above A B n).natDegree ≤ d+(n+1)*e from ⟨hb,fun _ => this _⟩
  intro n
  induction n with
  | zero => simpa [above] using ha
  | succ n ih =>
    rw [above]
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have ht := natDegree_derivative_le (above A B n)
      rw [Nat.succ_mul (n+1)]
      omega
    refine natDegree_mul_le.trans ?_
    have ht := natDegree_derivative_le B
    have hz := natDegree_mul_le (p:=Polynomial.C (n+1 : k)) (q:=derivative B)
    rw [natDegree_C] at hz
    rw [Nat.succ_mul (n+1)]
    omega

open Polynomial in
theorem reduce_line (ht : localX α ^ (m+1) ∣ P) :
    localX α ^ m ∣ derivative P := by
  obtain ⟨Q,rfl⟩ := ht
  rw [derivative_mul,derivative_pow_succ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

open Polynomial in
theorem above_congr (hu : localX α ^ (m+n) ∣ A-B*P) :
    localX α ^ m ∣ above A B n - B^(n+1)*derivative^[n] P := by
  induction n generalizing m with
  | zero => simpa [above] using hu
  | succ n ih =>
    rw [show m+n.succ=m+1+n by omega] at hu
    have ht := ih hu
    have hr := reduce_line ht
    let y := above A B n - B^(n+1)*derivative^[n] P
    have h : localX α^m ∣ B * derivative y - Polynomial.C (n+1 : k)*derivative B*y :=
      dvd_sub (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right
        ((pow_dvd_pow _ (by omega : m ≤ m+1)).trans ht) _)
    convert h using 1
    unfold y
    rw [above,map_sub,derivative_mul,derivative_pow_succ,Function.iterate_succ_apply']
    ring

theorem approximate (hb : B.eval α ≠ 0) (hh : A.eval α = β*B.eval α) (m : ℕ) :
    ∃ P : Polynomial k, P.eval α=β ∧ ∀ i : Coord,
      localX α ^ m ∣ headJet A B i - B^(i.val+1)*state P i := by
  have hc : IsCoprime (localX α) B :=
    (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
      fun h => hb (Polynomial.dvd_iff_isRoot.mp h)
  obtain ⟨a,b,he⟩ := (show IsCoprime (localX α ^ (m+4)) B from hc.pow_left)
  let P := A*b
  have ht : localX α ^ (m+4) ∣ A-B*P := by
    refine ⟨A*a,?_⟩
    unfold P
    linear_combination -A*he
  have hh' : localX α ∣ A-B*P := (dvd_pow_self _ (by omega : m+4 ≠ 0)).trans ht
  have hp := Polynomial.dvd_iff_isRoot.mp hh'
  rw [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,hh,sub_eq_zero,mul_comm] at hp
  refine ⟨P,(mul_left_cancel₀ hb hp).symm,fun i => ?_⟩
  have hf := above_congr ((pow_dvd_pow (localX α) (by omega : m+i.val≤m+4)).trans ht)
  suffices state P i = Polynomial.derivative^[i.val] P by rw [this];exact hf
  fin_cases i <;> rfl

end Aster71.Spire
end
end UnitSpireApprox

section UnitSpireShift
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P A B : Polynomial k} {W : Coord → Polynomial k}

theorem shift_moves (α : k) :
    moves (lineX α) 0 (fun i => tube α 0 (xx i)) := by
  unfold moves Contact.defect
  refine ⟨6*xx 3,?_⟩
  simp [tube_X,lead]
  ring

theorem shifted_aux {M : Type} [CommRing M] (π : Form k →+* M)
    (hz : π (lineX α ^ m)=0) [CharP k 2130706433]
    (hp : P.eval α=β) (hw : ∀ i : Coord,localX α ^ m ∣ W i - B^(i.val+1)*state P i)
    (ht : lineX α ^ m ∣ tube α β F) :
    π (tube α 0 (changeJet B W (F.totalDegree+Raw.index F) F))=0 := by
  let φ := π.comp cc
  let ψ := π.comp (tube α 0).toRingHom
  have hc : ∀ a, ψ (cc a)=φ a := by
    intro a
    change π (tube α 0 (cc a)) = π (cc a)
    rw [tube_C]
  let ys := fun i => ψ (xx i) + φ (state P i)
  have he : ∀ i, ψ (bump B W i)=φ B^(i.val+1)*ys i := by
    intro i
    have hh : φ (W i) = φ (B^(i.val+1)*state P i) := by
      apply sub_eq_zero.mp
      rw [←map_sub]
      obtain ⟨U,hU⟩ := hw i
      rw [hU,map_mul,map_pow]
      change π (lineX α)^m * _ = 0
      rw [←map_pow,hz,zero_mul]
    rw [bump,map_add,map_mul,hc,hc,hh,map_mul,map_pow]
    unfold ys
    ring
  have hm : moves (φ (localX α)) (φ (Polynomial.C β)) ys := by
    have hs := state_moves α P
    rw [hp] at hs
    have h0 := moves.map (N:=M) (shift_moves α) π
    have h1 := moves.map (N:=M) hs φ
    have hr := moves.add (M:=M) h0 h1
    rw [map_zero,zero_add] at hr
    exact hr
  have hh := moves.passes (M:=M) (α:=α) (β:=β) (v₁:=ys) φ hm ht
  have hz' : φ (localX α)^m = 0 := by rw [←map_pow];simpa only [lineX,φ,RingHom.comp_apply,map_pow] using hz
  rw [hz',zero_dvd_iff] at hh
  have hh' := change_value (B:=B) (W:=W) ψ φ hc ys he F le_rfl
  rw [hh,mul_zero] at hh'
  exact hh'

theorem divides_via {R : Type} [CommRing R] {x y : R}
    (h : ∀ {M : Type} [CommRing M], ∀ π : R →+* M, π x=0 → π y=0) :
    x ∣ y := by
  let I : Ideal R := Ideal.span {x}
  have hh : Ideal.Quotient.mk I x=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hz := h (Ideal.Quotient.mk I) hh
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem shifted_divides [CharP k 2130706433]
    (hp : P.eval α=β) (hw : ∀ i : Coord,localX α ^ m ∣ W i - B^(i.val+1)*state P i)
    (ht : lineX α ^ m ∣ tube α β F) :
    lineX α ^ m ∣ tube α 0 (changeJet B W (F.totalDegree+Raw.index F) F) := by
  apply divides_via
  intro M _ π hh
  exact shifted_aux π hh hp hw ht

theorem shifted_at [CharP k 2130706433] (hb : B.eval α ≠ 0) (hh : A.eval α = β*B.eval α)
    (ht : lineX α ^ m ∣ tube α β F) :
    lineX α ^ m ∣ tube α 0 (changeJet B (headJet A B) (F.totalDegree+Raw.index F) F) := by
  obtain ⟨P,hp,hw⟩ := approximate hb hh m
  exact shifted_divides hp hw ht

end Aster71.Spire
end
end UnitSpireShift

section UnitSpireOrigin
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {A B : Polynomial k} {W : Coord → Polynomial k}

theorem first_term (hn : ¬xx 0 ∣ F) : ∃ x ∈ F.support, x 0=0 := by
  by_contra! h
  apply hn
  conv => rhs;rw [F.as_sum]
  refine Finset.dvd_sum fun x hx => ?_
  have hd : Finsupp.single (0:Coord) 1 ≤ x := Finsupp.single_le_iff.mpr (by
    have := h x hx
    omega)
  refine ⟨monomial (x-Finsupp.single 0 1) (F.coeff x),?_⟩
  rw [MvPolynomial.X,monomial_mul,one_mul,add_tsub_cancel_of_le hd]

theorem excludes_linear {E : Type} [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] (hp : Prime F) (hl : 2 ≤ F.totalDegree) (r : E) :
    ¬ MvPolynomial.X (0:Coord) - C r ∣ MvPolynomial.map (algebraMap (Polynomial k) E) F := by
  let U := (MvPolynomial.X (0:Coord) - C r)
  have he : ¬IsUnit U := by
    intro ht
    have hc := ht.map (MvPolynomial.eval fun _ => r)
    rw [show MvPolynomial.eval (fun _ => r) U=0 by simp [U]] at hc
    exact hc.ne_zero rfl
  have hn : U ≠ 0 := by
    intro h
    have hc := congrArg (MvPolynomial.eval (fun _ => r+1)) h
    simp [U] at hc
  rintro ⟨Q,hq⟩
  have hh := (Raw.local_prime (E:=E) hp (by omega)).irreducible
  have hx := (hh.isUnit_or_isUnit hq).resolve_left he
  have hd : MvPolynomial.map (algebraMap (Polynomial k) E) F ∣ U := by
    rw [hq]
    exact by simpa only [mul_one] using mul_dvd_mul_left U (show Q ∣ 1 from hx.dvd)
  have h := totalDegree_le_of_dvd_of_isDomain hd hn
  rw [base_degree] at h
  have hl' : U.totalDegree ≤ 1 :=
    (totalDegree_sub_C_le ..).trans_eq (totalDegree_X _)
  omega

theorem cast_eval {E : Type} [Field E] (ν : Polynomial k →+* E) (F : Form k) :
    eval₂Hom ((C (σ:=Coord)).comp ν) MvPolynomial.X F = MvPolynomial.map ν F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,map_C]; rfl
  | add F G hf hg => rw [map_add,map_add,hf,hg]
  | mul_X F i hf => rw [map_mul,map_mul,eval₂Hom_X',map_X,hf]

theorem no_first_aux (E : Type) [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] (hp : Prime F) (hl : 2 ≤ F.totalDegree) (hb : B≠0) (W : Coord → Polynomial k) :
    ¬xx 0 ∣ changeJet B W (F.totalDegree+Raw.index F) F := by
  let ν := algebraMap (Polynomial k) E
  let r := fun i : Coord => ν (W i)/(ν B^(i.val+1))
  let xs := MvPolynomial.X (σ:=Coord) (R:=E)
  let φ := (C (σ:=Coord)).comp ν
  let ψ := eval₂Hom φ (fun i => xs i - C (r i))
  have hc : ∀ a, ψ (cc a)=φ a := fun _ => eval₂Hom_C ..
  have hu : ν B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  have hy : ∀ i, ψ (bump B W i)=φ B^(i.val+1)*xs i := by
    intro i
    have he : ν B^(i.val+1)*r i = ν (W i) := mul_div_cancel₀ _ (pow_ne_zero _ hu)
    have ht : φ B^(i.val+1)*C (r i) = φ (W i) := by
      change C (ν B)^(i.val+1)*C (r i) = C (ν (W i))
      rw [←map_pow,←map_mul,he]
    rw [bump,map_add,map_mul,hc,hc,map_pow,show ψ (xx i)=_ from eval₂Hom_X' ..,
      mul_sub,ht,sub_add_cancel]
  intro hd
  have he := map_dvd ψ hd
  rw [change_value ψ φ hc xs hy F le_rfl,show ψ (xx 0)=_ from eval₂Hom_X' ..] at he
  have hv : IsUnit (φ B) := (isUnit_iff_ne_zero.mpr hu).map (C (σ:=Coord))
  change xs 0 - C (r 0) ∣ φ B^(F.totalDegree+Raw.index F) *
    eval₂Hom ((C (σ:=Coord)).comp ν) MvPolynomial.X F at he
  rw [cast_eval,(hv.pow _).dvd_mul_left] at he
  exact excludes_linear hp hl (r 0) he

theorem no_first (hp : Prime F) (hl : 2 ≤ F.totalDegree) (hb : B≠0) (W : Coord → Polynomial k) :
    ¬xx 0 ∣ changeJet B W (F.totalDegree+Raw.index F) F :=
  no_first_aux (FractionRing (Polynomial k)) hp hl hb W

end Aster71.Spire
end
end UnitSpireOrigin

section UnitSpireHom
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


theorem tube_hom (α : k) (x : Shape) (P : Polynomial k) :
    IsHomogeneous (tube α 0 (monomial x P)) x.degree := by
  have ht (i : Coord) : IsHomogeneous (tube α 0 (xx i)) 1 := by
    rw [tube_X]
    fin_cases i
    · simpa using lead_hom α
    · exact isHomogeneous_X (Polynomial k) _
    · have h : IsHomogeneous (-(2:Form k)) 0 := by
        simpa only [map_ofNat,map_neg] using isHomogeneous_C Coord (-(2:Polynomial k))
      exact h.mul (isHomogeneous_X _ _)
    · have h : IsHomogeneous (6:Form k) 0 := by
        simpa only [map_ofNat] using isHomogeneous_C Coord (6:Polynomial k)
      exact h.mul (isHomogeneous_X _ _)
  have he : monomial x P = cc P * ((xx 0)^(x 0)*(xx 1)^(x 1)*(xx 2)^(x 2)*(xx 3)^(x 3)) := by
    simp only [MvPolynomial.X_pow_eq_monomial,monomial_mul,C_mul_monomial,mul_one]
    congr 2
    ext i
    fin_cases i <;> simp [Finsupp.single_apply]
  rw [he,map_mul,tube_C,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,deg_eq]
  simpa only [one_mul,zero_add] using (isHomogeneous_C Coord P).mul
    (((((ht 0).pow (x 0)).mul ((ht 1).pow (x 1))).mul ((ht 2).pow (x 2))).mul ((ht 3).pow (x 3)))

theorem part_pass (ht : lineX α ^ m ∣ tube α 0 F) (n : ℕ) :
    lineX α ^ m ∣ tube α 0 (homogeneousComponent n F) := by
  have he : tube α 0 (homogeneousComponent n F) = homogeneousComponent n (tube α 0 F) := by
    rw [F.as_sum,map_sum,map_sum,map_sum,map_sum]
    refine sum_congr rfl fun x hx => ?_
    have hf := isHomogeneous_monomial (R:=Polynomial k) (F.coeff x) (rfl : x.degree=x.degree)
    rw [homogeneousComponent_of_mem hf,homogeneousComponent_of_mem (tube_hom ..)]
    split
    · rfl
    exact map_zero _
  rw [he,line_coeff]
  intro y
  rw [coeff_homogeneousComponent]
  split
  · exact line_coeff.mp ht y
  exact dvd_zero _

theorem leading_piece [CharP k 2130706433] (hx : x ∈ F.support)
    (ht : lineX α^m ∣ tube α 0 F) (hi : Raw.index F ≤ ord x) :
    localX α ^ (m-x.degree) ∣ F.coeff x := by
  have h := plain (j₀:=triplet x) (hi.trans (triplet_load x).ge) ht (x 0)
  rw [localCoeff,map_zero (Polynomial.C (R:=k)),Polynomial.taylor_zero,pencil_coeff,
    Nat.sub_sub,triplet_degree] at h
  exact h

theorem low_piece [CharP k 2130706433] (hx : x ∈ F.support)
    (ht : lineX α^m ∣ tube α 0 F) (hi : Raw.index (homogeneousComponent x.degree F) ≤ ord x) :
    localX α ^ (m-x.degree) ∣ F.coeff x := by
  have hs : (homogeneousComponent x.degree F).coeff x=F.coeff x := by
    rw [coeff_homogeneousComponent,if_pos rfl]
  have hx' : x ∈ (homogeneousComponent x.degree F).support :=
    MvPolynomial.mem_support_iff.mpr (hs.symm ▸ MvPolynomial.mem_support_iff.mp hx)
  rw [←hs]
  exact leading_piece hx' (part_pass ht _) hi

end Aster71.Spire
end
end UnitSpireHom

section UnitSpireLine
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P A B : Polynomial k} {W : Coord → Polynomial k}

theorem top_piece (hx : x ∈ F.support) (hn : x 0=0) :
    ∃ y ∈ F.support, y.degree ≤ Raw.index F ∧ Raw.index (homogeneousComponent y.degree F) ≤ ord y := by
  let G := homogeneousComponent x.degree F
  have hx' : x ∈ G.support := by
    rw [MvPolynomial.mem_support_iff]
    simpa only [G,coeff_homogeneousComponent,if_true] using MvPolynomial.mem_support_iff.mp hx
  obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_sup (s:=G.support) ⟨x,hx'⟩ ord
  have hd := MvPolynomial.mem_support_iff.mp hy
  rw [show G = homogeneousComponent x.degree F by rfl,coeff_homogeneousComponent] at hd
  split at hd
  next hy' =>
    refine ⟨y,MvPolynomial.mem_support_iff.mpr hd,?_,?_⟩
    · have h : ord x ≤ Raw.index F := Finset.le_sup (f:=ord) hx
      rw [ord_eq] at h
      rw [hy',deg_eq]
      omega
    rw [hy']
    exact he.le
  contradiction

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {J : Finset ι}

theorem line_sum [CharP k 2130706433] (hp : Prime F) (hl : 2 ≤ F.totalDegree)
    (hi : Function.Injective pin) (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) F)
    (hb : B≠0) (ha : A.natDegree ≤ d+e) (hb' : B.natDegree ≤ e)
    (hh : ∀ i ∈ J,B.eval (pin i)≠0 ∧ A.eval (pin i)=msg i * B.eval (pin i))
    (hj : J.card ≤ d+s) :
    ∑ i ∈ J,μ i ≤ altitude d F + (F.totalDegree+Raw.index F)*e + s*Raw.index F := by
  let G := changeJet B (headJet A B) (F.totalDegree+Raw.index F) F
  have hg := (modest_jet ha hb').translated F
  obtain ⟨x,hx,hx₀⟩ := first_term (no_first hp hl hb (headJet A B))
  obtain ⟨y,hy,h₁,h₂⟩ := top_piece hx hx₀
  have hdiv (i) (h : i ∈ J) : localX (pin i)^(μ i-y.degree) ∣ G.coeff y :=
    low_piece hy (shifted_at (hh i h).1 (hh i h).2 (ht i)) h₂
  have he := roots_bound hi (MvPolynomial.mem_support_iff.mp hy) hdiv
  have hc : ∑ i ∈ J,μ i ≤ (∑ i ∈ J,(μ i-y.degree))+J.card*y.degree := by
    rw [←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  have hu : y.degree ≤ Raw.index F := h₁.trans hg.2
  have hJ := Nat.mul_le_mul_right y.degree hj
  rw [add_mul] at hJ
  have hd := hg.1 y hy
  have hs := Nat.mul_le_mul_left s hu
  omega

end Aster71.Spire
end
end UnitSpireLine

section UnitSpireLinear
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact Raw
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Curve k} {H : Form k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {J : Finset ι}
variable {A B P : Polynomial k}

def Comparison (pin msg : ι → k) (d : ℕ) :=
  ∀ A B : Polynomial k,B ≠ 0 → ∃ P : Polynomial k,P.natDegree ≤ d ∧ P*B ≠ A ∧
  ∃ J : Finset ι, 178315 ≤ J.card ∧ ∀ i ∈ J,P.eval (pin i)=msg i

theorem linear_height (d : ℕ) (hn : F≠0) (hd : F.natDegree=1) :
    F.coeff 1 ≠ 0 ∧ (F.coeff 1).natDegree ≤ excess d F ∧
      (-(F.coeff 0)).natDegree ≤ d + excess d F := by
  have hb : F.coeff 1 ≠ 0 := by rw [←hd];exact leadingCoeff_ne_zero.mpr hn
  have ht := ridge_iff.mp (ridge_split d hn).le
  have he := ht 1 hb
  rw [hd,mul_one] at he ht
  refine ⟨hb,by omega,?_⟩
  rw [natDegree_neg]
  by_cases ha : F.coeff 0=0
  · rw [ha,natDegree_zero];exact Nat.zero_le _
  simpa using ht _ ha

theorem linear_local (hf : F ≠ 0) (hp : F.IsPrimitive) (hd : F.natDegree=1)
    (ht : plainAt α β F=1) :
    (F.coeff 1).eval α≠0 ∧ (-(F.coeff 0)).eval α = β*(F.coeff 1).eval α := by
  have hm := pitch_dvd (by decide : 0<1) hf ht.ge (j:=0) (m:=1)
    (fun i hi => by omega)
  rw [localCoeff,pow_one,taylor_coeff_zero,localX,dvd_iff_isRoot,IsRoot.def] at hm
  have hx := eq_X_add_C_of_natDegree_le_one hd.le
  have he' : (F.eval (C β)).eval α =
      (F.coeff 1).eval α * β + (F.coeff 0).eval α := by
    conv => lhs;arg 2;arg 2;rw [hx]
    simp only [eval_add,eval_mul,eval_C,eval_X]
  rw [he'] at hm
  have he : (-(F.coeff 0)).eval α = β*(F.coeff 1).eval α := by
    rw [eval_neg,mul_comm]
    exact (eq_neg_of_add_eq_zero_left hm).symm
  refine ⟨fun h => ?_,he⟩
  have hg : localX α ∣ F.coeff 1 := dvd_iff_isRoot.mpr h
  have hl : localX α ∣ F.coeff 0 := by
    rw [localX,dvd_iff_isRoot,IsRoot.def]
    rw [h,mul_zero,eval_neg,neg_eq_zero] at he
    exact he
  apply not_isUnit_X_sub_C α
  apply isPrimitive_iff_isUnit_of_C_dvd.mp hp (localX α)
  conv => rhs;rw [eq_X_add_C_of_natDegree_le_one hd.le]
  exact dvd_add (dvd_mul_of_dvd_left (_root_.map_dvd C hg) _) (_root_.map_dvd C hl)

theorem compare_count (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (h : Comparison pin msg d) (hb : B≠0) (ha : A.natDegree ≤ d+e) (hb' : B.natDegree ≤ e)
    (hh : ∀ i ∈ J,B.eval (pin i)≠0 ∧ A.eval (pin i)=msg i * B.eval (pin i)) :
    J.card ≤ d+(83829+e) := by
  obtain ⟨P,hp,hne,L,hl,hh'⟩ := h A B hb
  have hu : (P*B-A).natDegree ≤ d+e :=
    (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hp hb')) ha)
  have he : (J ∩ L).card ≤ d+e := by
    refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
      hi.injOn ?_) hu
    intro i hi
    have ⟨hj,hl⟩ := mem_inter.mp hi
    rw [eval_sub,eval_mul,hh' i hl,(hh i hj).2,sub_self]
  have hc := Finset.card_inter_add_card_union J L
  have hv := (Finset.card_le_univ (J ∪ L)).trans hn.le
  omega


def sites (pin msg : ι → k) (F : Curve k) :=
  Finset.univ.filter fun i => plainAt (pin i) (msg i) F=1

theorem sites_sum (pin msg : ι → k) (hf : F ≠ 0) (hp : F.IsPrimitive) (hd : F.natDegree=1)
    (ν : ι → ℕ) :
    ∑ i,plainAt (pin i) (msg i) F * ν i = ∑ i ∈ sites pin msg F,ν i := by
  rw [sites,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have h : plainAt (pin i) (msg i) F ≤ 1 :=
    (pitch_compare hf _ _).1.trans ((pitch_top hf hp _ _).trans hd.le)
  split
  next hh => rw [hh,one_mul]
  next hh => rw [show plainAt (pin i) (msg i) F=0 by omega,zero_mul]

theorem single_site [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d)
    (hf : F ≠ 0) (hF : F.IsPrimitive) (hd : F.natDegree=1) :
    (∑ i,plainAt (pin i) (msg i) F) ≤ d+(83829+excess d F) ∧
    (∑ i,plainAt (pin i) (msg i) F * μ i) ≤ altitude d H + 83829*Raw.index H +
      (H.totalDegree+2*Raw.index H)*excess d F := by
  obtain ⟨hb,hb',ha⟩ := linear_height d hf hd
  have hh (i) (hi : i ∈ sites pin msg F) :=
    linear_local hf hF hd (mem_filter.mp hi).2
  have he := compare_count hi hn h hb ha hb' hh
  constructor
  · have hs := sites_sum pin msg hf hF hd (fun _ => 1)
    simp only [mul_one,sum_const,smul_eq_mul] at hs
    exact hs.le.trans he
  rw [sites_sum pin msg hf hF hd]
  refine (line_sum hp hl hi ht hb ha hb' hh he).trans ?_
  exact le_of_eq (by ring)

end Aster71.Spire
end
end UnitSpireLinear

section UnitSpireCenter
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact Raw
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Curve k} {H : Form k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {J : Finset ι}
variable {A B P : Polynomial k}


theorem central_height (d : ℕ) (hn : F≠0) (hd : F.natDegree=n+1) :
    (C ((n+1:ℕ):k)*F.coeff (n+1)).natDegree ≤ excess d F ∧
      (-(F.coeff n)).natDegree ≤ d + excess d F := by
  have hb : F.coeff (n+1) ≠ 0 := by rw [←hd];exact leadingCoeff_ne_zero.mpr hn
  have ht := ridge_iff.mp (ridge_split d hn).le
  rw [hd,mul_add,mul_one] at ht
  have he := ht _ hb
  rw [mul_add,mul_one] at he
  constructor
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C];omega
  rw [natDegree_neg]
  by_cases ha : F.coeff n=0
  · rw [ha,natDegree_zero];exact Nat.zero_le _
  have := ht _ ha
  omega

theorem central_local [CharP k 2130706433] (hf : F ≠ 0) (hp : F.IsPrimitive)
    (hd : F.natDegree=n+1) (hs : n+1<2130706433) (hw : 0<w) (ht : n+1 ≤ pitch w α β F) :
    (C ((n+1:ℕ):k)*F.coeff (n+1)).eval α≠0 ∧
    (-(F.coeff n)).eval α = β*(C ((n+1:ℕ):k)*F.coeff (n+1)).eval α := by
  have ht₀ (j) (hj : j≤n) : localX α ∣ localCoeff β F j := by
    simpa only [pow_one] using
      pitch_dvd hw hf ht (j:=j) (m:=1) (fun i hi => by rw [show i=0 by omega,zero_mul];omega)
  simp only [eval_mul,eval_C,eval_neg]
  constructor
  · refine mul_ne_zero (mt (CharP.cast_eq_zero_iff k 2130706433 (n+1)).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) hs)) ?_
    intro he
    have hh : C (localX α) ∣ Polynomial.taylor (C β) F := by
      refine (Polynomial.C_dvd_iff_dvd_coeff ..).mpr fun j => ?_
      rcases lt_trichotomy j (n+1) with hj|rfl|hj
      · exact ht₀ j (by omega)
      · rw [←hd,←natDegree_taylor F (C β),←leadingCoeff,leadingCoeff_taylor,leadingCoeff,hd,
          localX,dvd_iff_isRoot,IsRoot.def]
        exact he
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,hd];exact hj)]
      exact dvd_zero _
    obtain ⟨G,hg⟩ := hh
    have ht := congrArg (Polynomial.taylor (-(C β))) hg
    rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
    exact not_isUnit_X_sub_C α (isPrimitive_iff_isUnit_of_C_dvd.mp hp (localX α) ⟨_,ht⟩)
  have he := ht₀ n le_rfl
  have hx : (hasseDeriv n F).natDegree ≤ 1 := (natDegree_hasseDeriv_le F n).trans (by omega)
  rw [localCoeff,taylor_coeff,localX,dvd_iff_isRoot,IsRoot.def,eq_X_add_C_of_natDegree_le_one hx,
    hasseDeriv_coeff,hasseDeriv_coeff,zero_add,add_comm 1 n,Nat.choose_self,Nat.choose_succ_self_right,
    eval_add,eval_mul,eval_C,eval_X,eval_C,eval_add,eval_mul,eval_mul,eval_C,eval_natCast,
    Nat.cast_one,one_mul] at he
  linear_combination -he

def fullAt (w : ℕ) (α β : k) (F : Curve k) : ℕ :=
  if F.natDegree ≤ pitch w α β F then 1 else 0

theorem central_sites [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d) (hw : 0<w)
    (hf : F ≠ 0) (hF : F.IsPrimitive) (hd : 0<F.natDegree) (hs : F.natDegree<2130706433) :
    (∑ i,fullAt w (pin i) (msg i) F) ≤ d+(83829+excess d F) ∧
    (∑ i,fullAt w (pin i) (msg i) F * μ i) ≤ altitude d H + 83829*Raw.index H +
      (H.totalDegree+2*Raw.index H)*excess d F := by
  obtain ⟨n,hf₀⟩ : ∃ n,F.natDegree=n+1 := ⟨F.natDegree-1,by omega⟩
  let L := univ.filter fun i => F.natDegree≤pitch w (pin i) (msg i) F
  have he (f : ι → ℕ) : ∑ i,fullAt w (pin i) (msg i) F*f i = ∑ i∈L,f i := by
    simp only [L,sum_filter,fullAt,ite_mul,one_mul,zero_mul]
  let B := C ((n+1:ℕ):k)*F.coeff (n+1)
  have hc : B ≠ 0 := mul_ne_zero (C_ne_zero.mpr
    (mt (CharP.cast_eq_zero_iff k 2130706433 (n+1)).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
    (by rw [←hf₀];exact leadingCoeff_ne_zero.mpr hf)
  obtain ⟨hb,ha⟩ := central_height d hf hf₀
  have hh (i) (hi : i ∈ L) := central_local hf hF hf₀ (by omega) hw
    (hf₀.ge.trans (mem_filter.mp hi).2)
  have hj := compare_count hi hn h hc ha hb hh
  constructor
  · have hh := he (fun _ => 1)
    simp only [mul_one,sum_const,smul_eq_mul] at hh
    exact hh.le.trans hj
  rw [he]
  refine (line_sum hp hl hi ht hc ha hb hh hj).trans ?_
  exact le_of_eq (by ring)
end Aster71.Spire
end
end UnitSpireCenter

section UnitThirdSystem
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {L : ℕ}

structure Split (ι : Type) where
  S : Finset ℕ
  rank : ℕ → ℕ
  slack : ℕ → ℕ
  vertical : ι → ℕ
  low : ℕ → ι → ℕ
  more : ℕ → ι → ℕ
  late : ℕ → ι → ℕ

namespace Split

variable (s : Split ι)

def mass := ∑ j ∈ s.S,j*s.rank j
def raw (i : ι) := ∑ j ∈ s.S,j*s.low j i
def full (i : ι) := ∑ j ∈ s.S,j*(s.low j i+s.more j i)
def last (i : ι) := ∑ j ∈ s.S,j*(s.low j i+s.more j i+s.late j i)
def center (j : ℕ) (i : ι) : ℕ := if s.rank j ≤ s.low j i+s.more j i+s.late j i then 1 else 0
def disc (j : ℕ) (i : ι) := s.low j i*(s.low j i-1) + s.more j i*s.more j i + s.late j i*s.late j i
def cross (j l : ℕ) (i : ι) := s.low j i*s.low l i + s.more j i*s.more l i + s.late j i*s.late l i

structure Valid (b u w d L : ℕ) (μ : ι → ℕ) : Prop where
  rank_pos : ∀ j ∈ s.S,0 < j ∧ 0 < s.rank j
  total : s.mass + w ≤ b
  cap : (∑ i,s.vertical i) + (∑ j ∈ s.S,j*s.slack j) + d*(s.mass+w) ≤ L
  sites : ∀ j ∈ s.S,∀ i,s.more j i ≤ s.low j i ∧ s.late j i ≤ s.more j i ∧ s.low j i+s.more j i+s.late j i ≤ s.rank j
  line : ∀ j ∈ s.S,
    (∑ i,s.center j i) ≤ d+(83829+s.slack j) ∧
    (∑ i,s.center j i*μ i) ≤ L+83829*u+(b+2*u)*s.slack j
  branch : ∀ j ∈ s.S,(∑ i,s.disc j i) ≤
    d*s.rank j*(s.rank j-1) + 2*(s.rank j-1)*s.slack j
  contact : ∀ j ∈ s.S,∀ l ∈ s.S,j≠l → (∑ i,s.cross j l i) ≤
    d*s.rank j*s.rank l + s.rank l*s.slack j + s.rank j*s.slack l
  first : ∀ i,μ i ≤ s.vertical i+s.raw i+w
  second : ∀ i,μ i ≤ 2*s.vertical i+s.full i+adjTwo w
  third : ∀ i,μ i ≤ 3*s.vertical i+s.last i+adjThree w

end Split

variable {F₀ : Curve k}

def observed (pin msg : ι → k) (d : ℕ) (M : LayersOf F₀) : Split ι where
  S := M.degrees
  rank := fun j => (M.terms j).natDegree
  slack := fun j => excess d (M.terms j)
  vertical := fun i => M.base.rootMultiplicity (pin i)
  low := fun j i => plainAt (pin i) (msg i) (M.terms j)
  more := fun j i => extraAt (pin i) (msg i) (M.terms j)

  late := fun j i => lateAt (pin i) (msg i) (M.terms j)

theorem data [CharP k 2130706433] (hb : H.totalDegree < 2130706433) (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d)
    (hf : F₀ ≠ 0) (hw : F₀.natDegree+w ≤ H.totalDegree)
    (he : excess d F₀+d*(F₀.natDegree+w) ≤ altitude d H)
    (hu : ∀ i,μ i ≤ pitch 1 (pin i) (msg i) F₀+w ∧ μ i ≤ pitch 2 (pin i) (msg i) F₀+adjTwo w ∧
      μ i ≤ pitch 3 (pin i) (msg i) F₀+adjThree w)
    (M : LayersOf F₀) :
    (observed pin msg d M).Valid H.totalDegree (Raw.index H) w d (altitude d H) μ := by
  have hh : (observed pin msg d M).mass=F₀.natDegree := M.sizes.symm
  constructor
  · exact fun j hj => ⟨M.positive j hj,M.large j hj⟩
  · rw [hh];exact hw
  · have hb := roots_bound (J:=univ) (μ:=fun i => M.base.rootMultiplicity (pin i)) hi
      M.nonzero (fun i _ => Polynomial.pow_rootMultiplicity_dvd M.base (pin i))
    rw [M.allowance d hf] at he
    rw [hh]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hb _) _).trans he
  · intro j hj i
    have hc := (M.members j hj)
    have h₁ := pitch_compare hc.ne (pin i) (msg i)
    have hc₀ := compare hc.ne (pin i) (msg i)
    have h₂ := top hc.ne hc.prim (pin i) (msg i)
    simp only [observed,extraAt,plainAt,lateAt]
    omega
  · intro j hj
    have hc := M.members j hj
    have ht₀ := single_le_sum (s:=M.degrees) (f:=fun i => i*(M.terms i).natDegree) (fun _ _ => Nat.zero_le _) hj
    have hd := Nat.le_mul_of_pos_left (M.terms j).natDegree (M.positive j hj)
    rw [←M.sizes] at ht₀
    have hc' := central_sites hp hl hi hn ht h (by decide : 0<3) hc.ne hc.prim (M.large j hj) (by omega)
    simp only [Split.center,observed,pitch_sum hc.ne,fullAt] at hc' ⊢
    exact hc'
  · intro j hj
    have hc := M.members j hj
    exact branch_bound d hc.ne hc.prim (M.large j hj) hi hc.res
  · intro j hj l hl hne
    have hf := M.members j hj
    have hg := M.members l hl
    exact pair_bound d hf.ne hg.ne hf.prim hg.prim hi
      (res_ne hf.ne le_rfl (M.disjoint _ hj _ hl hne))
  · intro i
    have hv := M.local_bound (by decide : 0<1) (pin i) (msg i)
    rw [mul_one] at hv
    exact (hu i).1.trans (Nat.add_le_add_right hv _)
  · intro i
    have hv := M.local_bound (by decide : 0<2) (pin i) (msg i)
    rw [mul_comm _ 2] at hv
    refine (hu i).2.1.trans (Nat.add_le_add_right (hv.trans ?_) _)
    apply Nat.add_le_add_left
    exact le_of_eq (sum_congr rfl fun j hj =>
      congrArg (fun a => j*a) (pitch_add (M.members j hj).ne (pin i) (msg i)).symm)

  · intro i
    have hv := M.local_bound (by decide : 0<3) (pin i) (msg i)
    rw [mul_comm _ 3] at hv
    refine (hu i).2.2.trans (Nat.add_le_add_right (hv.trans ?_) _)
    apply Nat.add_le_add_left
    exact le_of_eq (sum_congr rfl fun j hj =>
      congrArg (fun a => j*a) (pitch_sum (M.members j hj).ne (pin i) (msg i)).symm)

theorem collect [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hb : H.totalDegree < 2130706433)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hc : Ceiling H j₀.load j₀.size) (hk : Broad j₀) (hj : pencil H j₀ ≠ 0) :
    ∃ s : Split ι,s.Valid H.totalDegree (Raw.index H) j₀.size d (altitude d H) μ := by
  obtain ⟨F₀,hf,hw,he,hm⟩ := source d hu hc hk hj ht
  obtain ⟨M⟩ := layers_exist hf (by omega)
  exact ⟨_,data hb hp hl hi hn ht h hf hw he hm M⟩

end Aster71.Spire.Third
end
end UnitThirdSystem

section UnitCliffLocal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


def sample : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && sample n f

theorem sampled {f : ℕ → Bool} (h : sample n f=true) (hi : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sample,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    exact ih h.2 hlt

def gap (r p q : ℕ) :=
  Nat.max r (Nat.max (Nat.div (Nat.add p 1) 2) (Nat.div (Nat.add q 2) 3))

def cost (K M η τ a b c j : ℕ) :=
  Nat.add (Nat.add (Nat.mul K (Nat.mul (Nat.sub M j) (Nat.sub M j))) (Nat.mul τ j))
    (Nat.mul η (gap (Nat.sub j a) (Nat.sub j b) (Nat.sub j c)))

def checkAll (K M η τ a b c budget : ℕ) :=
  sample (Nat.add M 1) fun j => Nat.ble budget (cost K M η τ a b c j)

variable {K M η τ F : ℕ}
theorem small_cost (h₁ : j ≤ a+v) (h₂ : j ≤ b+2*v) (h₃ : j ≤ c+3*v) :
    cost K M η τ a b c (min j M) ≤ K*((M-j)*(M-j))+τ*j+η*v := by
  change K*((M-min j M)*(M-min j M))+τ*min j M+η*
    max (min j M-a) (max ((min j M-b+1)/2) ((min j M-c+2)/3)) ≤ _
  rw [show M-min j M=M-j by omega]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left ..)) _)
    (Nat.mul_le_mul_left _ (by omega))

theorem square_shift {α R D : ℕ} (ht : α*D ≤ η) (hr : j ≤ R + D*v) :
    4*K*((τ+α)*M) ≤
      4*K*(K*((M-j)*(M-j))+τ*j+η*v+α*R)+(τ+α)*(τ+α) := by
  have hc : α*j ≤ α*R+η*v := by
    refine (Nat.mul_le_mul_left α hr).trans ?_
    rw [mul_add,←mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right v ht) _
  have hx : (τ+α)*M ≤ (τ+α)*(M-j) + (τ*j+η*v+α*R) := by
    calc
      _ ≤ (τ+α)*((M-j)+j) := Nat.mul_le_mul_left _ (by omega)
      _ = (τ+α)*(M-j) + (τ*j+α*j) := by ring
      _ ≤ _ := by omega
  have hs : 4*K*((τ+α)*(M-j)) ≤ 4*K*(K*((M-j)*(M-j)))+(τ+α)*(τ+α) := by
    generalize M-j = x
    generalize τ+α = y
    zify
    nlinarith only [sq_nonneg ((2:ℤ)*K*x-y)]
  linarith only [Nat.mul_le_mul_left (4*K) hx,hs]

def tangent (K M η τ R D budget : ℕ) :=
  let α := Nat.min (Nat.div η D) (Nat.sub (Nat.mul (Nat.add K K) (Nat.sub M R)) τ)
  let A := Nat.add τ α
  let k := Nat.mul 4 K
  Nat.ble (Nat.add (Nat.mul k (Nat.add budget (Nat.mul α R))) (Nat.mul A A))
    (Nat.mul k (Nat.mul A M))

theorem tangent_ok {R D : ℕ} (hk : 0<K) (h : tangent K M η τ R D F=true)
    (hr : j ≤ R+D*v) : F ≤ K*((M-j)*(M-j))+τ*j+η*v := by
  let α := min (η / D) ((K+K)*(M-R)-τ)
  have ht : α*D ≤ η :=
    (Nat.mul_le_mul_right _ (show α ≤ η/D from min_le_left ..)).trans (Nat.div_mul_le_self ..)
  have he : 4*K*(F+α*R)+(τ+α)*(τ+α) ≤ 4*K*((τ+α)*M) := Nat.le_of_ble_eq_true h
  have hx := he.trans (square_shift (K:=K) (M:=M) (τ:=τ) ht hr)
  have hh := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hx)
    (show 0<4*K by omega)
  omega

def cover (K M η τ a b c budget : ℕ) : Bool :=
  tangent K M η τ a 1 budget || tangent K M η τ b 2 budget ||
    tangent K M η τ c 3 budget || checkAll K M η τ a b c budget

theorem cover_ok (hk : 0<K) (h : cover K M η τ a b c F=true)
    (h₁ : j ≤ a+v) (h₂ : j ≤ b+2*v) (h₃ : j ≤ c+3*v) :
    F ≤ K*((M-j)*(M-j))+τ*j+η*v := by
  simp only [cover,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact tangent_ok hk h (by omega)
  · exact tangent_ok hk h h₂
  · exact tangent_ok hk h h₃
  have hh := sampled h (show min j M < M+1 by omega)
  exact (Nat.le_of_ble_eq_true hh).trans (small_cost h₁ h₂ h₃)

end Aster71.Spire.Third.Cliff
end
end UnitCliffLocal

section UnitCliffPoint
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


structure Band where
  times : ℕ
  rank : ℕ
  disc : ℕ
  count : ℕ
  slope : ℕ
  ties : List (ℕ × ℕ)

def link (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,v)::t => bif Nat.beq x i then v else link i t

def Band.join (p q : Band) :=
  bif Nat.beq p.times q.times then 0 else link q.times p.ties

@[simp] theorem join_self (p : Band) : p.join p=0 := by
  simp [Band.join]

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Point
def second (p : Point) := Nat.add p.x p.y
def third (p : Point) := Nat.add p.second p.z
def dot (p q : Point) :=
  Nat.add (Nat.add (Nat.mul p.x q.x) (Nat.mul p.y q.y)) (Nat.mul p.z q.z)
def norm (p : Point) :=
  Nat.add (Nat.add (Nat.mul p.x (Nat.sub p.x 1)) (Nat.mul p.y p.y)) (Nat.mul p.z p.z)
def full (p : Point) (r : ℕ) := bif Nat.ble r p.third then 1 else 0
def fits (p : Point) (r w : ℕ) :=
  p.y ≤ p.x ∧ p.z ≤ p.y ∧ p.third ≤ r ∧ (w ≤ 3 → p.z=0)
end Point

def charge (p : Band) (x : Point) :=
  Nat.add (Nat.mul p.disc x.norm) (Nat.mul p.count (x.full p.rank))
def bonus (p : Band) (x : Point) := Nat.mul p.slope (x.full p.rank)
def pile {α : Type} (l : List α) (f : α → ℕ) := (l.map f).sum
@[simp] theorem pile_nil {α : Type} (f : α → ℕ) : pile [] f=0 := rfl
@[simp] theorem pile_cons {α : Type} (x : α) (l : List α) (f : α → ℕ) :
    pile (x::l) f=f x+pile l f := by simp [pile]
theorem pile_add {α : Type} (l : List α) (f g : α → ℕ) :
    pile l (fun i => f i+g i)=pile l f+pile l g := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [pile_cons,ih];omega
theorem pile_mul {α : Type} (l : List α) (f : α → ℕ) (x : ℕ) :
    pile l (fun i => f i*x)=pile l f*x := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [pile_cons,ih,add_mul]
theorem pile_mul_left {α : Type} (l : List α) (f : α → ℕ) (x : ℕ) :
    pile l (fun i => x*f i)=x*pile l f := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [pile_cons,ih,mul_add]
theorem pile_le {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ i ∈ l,f i ≤ g i) :
    pile l f ≤ pile l g := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pile_cons,pile_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

theorem pile_switch {α : Type} (xs ys : List α) (f : α → α → ℕ) :
    pile xs (fun x => pile ys (f x)) = pile ys (fun y => pile xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [pile,List.map_const']
  | cons i l ih =>
    simp only [pile_cons,pile_add,ih]

def lookup (p : Band) (x : Point) : List (Band × Point) → ℕ
  | [] => 0
  | (q,y)::t => Nat.add (Nat.mul (p.join q) (x.dot y)) (lookup p x t)

def choices (r w : ℕ) (test : Point → Bool) :=
  sample (Nat.add r 1) fun x =>
  sample (Nat.add (Nat.min x (Nat.sub r x)) 1) fun y =>
  sample (Nat.add (bif Nat.ble w 3 then 0 else Nat.min y (Nat.sub r (Nat.add x y))) 1)
    fun z => test ⟨x,y,z⟩

theorem picked {p : Point} {test : Point → Bool} (h : choices r w test=true)
    (hp : p.fits r w) : test p=true := by
  obtain ⟨x,y,z⟩ := p
  simp only [Point.fits,Point.third,Point.second] at hp
  change y ≤ x ∧ z ≤ y ∧ x+y+z ≤ r ∧ (w ≤ 3 → z=0) at hp
  have ha := sampled h (show x<r+1 by omega)
  have hb := sampled ha (show y<min x (r-x)+1 by omega)
  refine sampled hb (i:=z) ?_
  change z < (bif Nat.ble w 3 then 0 else min y (r-(x+y))) + 1
  cases h₀ : Nat.ble w 3
  · have hh : ¬w ≤ 3 := fun he => by rw [Nat.ble_eq.mpr he] at h₀;contradiction
    simp only [cond_false]
    omega
  · have hh : w ≤ 3 := Nat.le_of_ble_eq_true h₀
    simp only [cond_true]
    omega
end Aster71.Spire.Third.Cliff
end
end UnitCliffPoint

section UnitCliffSite
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


variable {K M η τ F : ℕ}

def hike (K M η w : ℕ) : List Band → List (Band × Point) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,a,b,c,τ,F => cover K M η τ a b c F
  | p::xs,ls,a,b,c,τ,F =>
    choices p.rank w fun x =>
      hike K M η w xs ((p,x)::ls)
        (Nat.add a (Nat.mul p.times x.x))
        (Nat.add b (Nat.mul p.times x.second))
        (Nat.add c (Nat.mul p.times x.third))
        (Nat.add τ (bonus p x))
        (Nat.sub F (Nat.add (charge p x) (lookup p x ls)))

def tag (π : Band → Point) (xs : List Band) := xs.map fun p => (p,π p)
def fare (π : Band → Point) (xs : List Band) (j : ℕ) (p : Band) :=
  charge p (π p)+bonus p (π p)*j+pile xs (fun q => p.join q*(π p).dot (π q))

def first (π : Band → Point) (p : Band) := p.times*(π p).x
def next (π : Band → Point) (p : Band) := p.times*(π p).second
def last (π : Band → Point) (p : Band) := p.times*(π p).third

theorem hike_ok (π : Band → Point) (ys xs : List Band) (hk : 0<K)
    (hx : ∀ p∈xs,(π p).fits p.rank w)
    (h : hike K M η w xs (tag π ys) a b c τ F=true)
    (h₁ : j ≤ a+pile xs (first π)+v)
    (h₂ : j ≤ b+pile xs (next π)+2*v)
    (h₃ : j ≤ c+pile xs (last π)+3*v) :
    F ≤ K*((M-j)*(M-j))+τ*j+η*v+pile xs (fare π (ys++xs) j) := by
  induction xs generalizing ys a b c τ F with
  | nil =>
    simp only [pile_nil,add_zero] at h₁ h₂ h₃ ⊢
    exact cover_ok hk h h₁ h₂ h₃
  | cons p xs ih =>
    rw [hike] at h
    have hh := picked h (hx p List.mem_cons_self)
    simp only [pile_cons,add_assoc] at h₁ h₂ h₃
    let x := π p
    have hs := ih (p::ys) (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hh
      (by change j ≤ a+first π p+pile xs (first π)+v;simpa only [add_assoc] using h₁)
      (by change j ≤ b+next π p+pile xs (next π)+2*v;simpa only [add_assoc] using h₂)
      (by change j ≤ c+last π p+pile xs (last π)+3*v;simpa only [add_assoc] using h₃)
    have hpp : ∀ q, fare π ((p::ys)++xs) j q = fare π (ys++p::xs) j q := by
      intro q
      simp only [fare,pile,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        List.cons_append]
      omega
    rw [funext hpp] at hs
    have hu : lookup p x (tag π ys) = pile ys (fun q => p.join q*x.dot (π q)) := by
      clear * - ys
      induction ys with
      | nil => rfl
      | cons q ys ih => rw [pile_cons];exact congrArg (fun t => p.join q*x.dot (π q)+t) ih
    have hv : charge p x+bonus p x*j+lookup p x (tag π ys) ≤ fare π (ys++p::xs) j p := by
      rw [hu]
      simp only [fare,pile,List.map_append,List.sum_append,x]
      omega
    change F-(charge p x+lookup p x (tag π ys)) ≤ K*((M-j)*(M-j))+(τ+bonus p x)*j+
      η*v+pile xs (fare π (ys++p::xs) j) at hs
    rw [add_mul] at hs
    rw [pile_cons]
    omega

end Aster71.Spire.Third.Cliff
end
end UnitCliffSite

section UnitCliffVisit
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


variable {ι : Type} [Fintype ι] {μ : ι → ℕ} {S : Split ι}
abbrev Part := List (ℕ × ℕ)

def scheme (S : Split ι) : Part :=
  (S.S.sort (· ≥ ·)).map fun j => (j,S.rank j)
def key (p : Band) := (p.times,p.rank)
def obs (S : Split ι) (w : ℕ) (i : ι) (p : Band) : Point :=
  ⟨S.low p.times i, S.more p.times i,if w≤3 then 0 else S.late p.times i⟩

variable {xs : List Band} {p q : Band}
theorem relate (hx : xs.map key = scheme S) (hp : p∈xs) :
    p.times ∈ S.S ∧ S.rank p.times=p.rank := by
  have hh : key p ∈ scheme S := hx ▸ List.mem_map_of_mem hp
  obtain ⟨j,hj,hj'⟩ := List.mem_map.mp hh
  rw [mem_sort] at hj
  change (j,S.rank j)=(p.times,p.rank) at hj'
  obtain ⟨rfl,h⟩ := Prod.mk.inj hj'
  exact ⟨hj,h⟩

theorem convert_sum (hx : xs.map key = scheme S) (f : ℕ → ℕ) :
    pile xs (fun p => f p.times)=∑ j∈S.S,f j := by
  have ht := congrArg (List.map (fun p : ℕ×ℕ => f p.1)) hx
  simp only [List.map_map,Function.comp_def,key,scheme] at ht
  rw [pile,ht,←List.sum_toFinset f (S.S.sort_nodup (· ≥ ·))]
  have he : (S.S.sort (· ≥ ·)).toFinset=S.S := by ext;simp
  rw [he]

theorem obs_fits (h : S.Valid b u w d L μ)
    (hx : xs.map key = scheme S) (i : ι) (hp : p∈xs) :
    (obs S w i p).fits p.rank w := by
  obtain ⟨hj,he⟩ := relate hx hp
  have hv := h.sites p.times hj i
  simp only [Point.fits,Point.third,Point.second,obs,←he]
  change S.more p.times i ≤ S.low p.times i ∧
    (if w≤3 then 0 else S.late p.times i) ≤ S.more p.times i ∧
    S.low p.times i+S.more p.times i+(if w≤3 then 0 else S.late p.times i) ≤ S.rank p.times ∧
    (w≤3 → (if w≤3 then 0 else S.late p.times i)=0)
  split <;> omega

theorem center_le (hx : xs.map key = scheme S) (i : ι) (hp : p∈xs) :
    (obs S w i p).full p.rank ≤ S.center p.times i := by
  obtain ⟨_,he⟩ := relate hx hp
  unfold Point.full Split.center
  cases h₀ : Nat.ble p.rank (obs S w i p).third
  · exact Nat.zero_le _
  have hn := Nat.le_of_ble_eq_true h₀
  change p.rank ≤ S.low p.times i+S.more p.times i+(if w≤3 then 0 else S.late p.times i) at hn
  rw [if_pos (by split at hn <;> omega)]
  exact le_rfl

theorem norm_le (S : Split ι) (i : ι) (p : Band) :
    (obs S w i p).norm ≤ S.disc p.times i := by
  have ht : (obs S w i p).z ≤ S.late p.times i := by dsimp only [obs];split <;> simp
  exact Nat.add_le_add_left (Nat.mul_le_mul ht ht) _

theorem dot_le (S : Split ι) (i : ι) (p q : Band) :
    (obs S w i p).dot (obs S w i q) ≤ S.cross p.times q.times i := by
  have ht (p) : (obs S w i p).z ≤ S.late p.times i := by dsimp only [obs];split <;> simp
  exact Nat.add_le_add_left (Nat.mul_le_mul (ht _) (ht _)) _

theorem visit_ok {K M η F : ℕ} (h : S.Valid b u w d L μ)
    (h₂ : ∀ i,μ i ≤ 2*S.vertical i+S.full i+v) (hk : 0<K)
    (hx : xs.map key = scheme S)
    (hp : hike K M η w xs [] w v (adjThree w) 0 F=true) (i : ι) :
    F ≤ K*((M-μ i)*(M-μ i))+η*S.vertical i+pile xs (fare (obs S w i) xs (μ i)) := by
  have hc : μ i ≤ adjThree w + pile xs (last (obs S w i)) + 3*S.vertical i := by
    by_cases hw : w≤3
    · have he : pile xs (last (obs S w i)) = S.full i := by
        rw [Split.full,←convert_sum hx]
        congr 1
        funext p
        change p.times*(S.low p.times i+S.more p.times i+(if w≤3 then 0 else S.late p.times i))=_
        rw [if_pos hw,add_zero]
      have ht := h.second i
      rw [adjTwo,if_pos hw] at ht
      omega
    have he : pile xs (last (obs S w i)) = S.last i := by
      rw [Split.last,←convert_sum hx]
      congr 1
      funext p
      change p.times*(S.low p.times i+S.more p.times i+(if w≤3 then 0 else S.late p.times i))=_
      rw [if_neg hw]
    have ht := h.third i
    omega
  have ha : pile xs (first (obs S w i)) = S.raw i := convert_sum hx (fun j => j*S.low j i)
  have hb : pile xs (next (obs S w i)) = S.full i :=
    convert_sum hx (fun j => j*(S.low j i+S.more j i))
  have hs := hike_ok (obs S w i) [] xs hk (fun _ hp => obs_fits h hx i hp) hp
    (by have := h.first i;omega) (by have := h₂ i;omega) hc
  simpa only [zero_mul,add_zero,List.nil_append] using hs

end Aster71.Spire.Third.Cliff
end
end UnitCliffVisit

section UnitCliffCharge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


variable {ι : Type} [Fintype ι] {μ : ι → ℕ} {S : Split ι}
variable {xs : List Band} {p q : Band} {A : ℕ}

theorem pile_sum {α : Type} (xs : List α) (f : ι → α → ℕ) :
    (∑ i,pile xs (f i)) = pile xs (fun x => ∑ i,f i x) := by
  induction xs with
  | nil => simp
  | cons i l ih => simp only [pile_cons,sum_add_distrib,ih]

def fixed (b u : ℕ) (p : Band) :=
   p.disc*(132104*p.rank*(p.rank-1))+p.count*215933+p.slope*(132104*b+83829*u)
def own (b u : ℕ) (p : Band) :=
   p.disc*(2*(p.rank-1))+p.count+p.slope*(b+2*u)
def pair (p q : Band) := p.join q*(132104*p.rank*q.rank)
def spread (p q : Band) := p.join q*q.rank

def flat (b u : ℕ) (xs : List Band) (p : Band) :=
  fixed b u p + pile xs (pair p)

def drift (b u : ℕ) (xs : List Band) (p : Band) :=
  own b u p + pile xs (spread p) + pile xs (fun q => q.join p*q.rank)

theorem basic (h : S.Valid b u w d L μ)
    (hd : d≤132104) (ha : L ≤ 132104*b+A)
    (hx : xs.map key = scheme S) (hp : p∈xs) :
    (∑ i,(charge p (obs S w i p) + bonus p (obs S w i p)*μ i)) ≤
      fixed b u p + p.slope*A + own b u p * S.slack p.times := by
  obtain ⟨hj,he⟩ := relate hx hp
  have hc := h.branch _ hj
  rw [he] at hc
  obtain ⟨hf,hg⟩ := h.line _ hj
  have h₁ := (sum_le_sum (s:=univ) (fun i _ => norm_le (w:=w) S i p)).trans hc
  have h₂ := (sum_le_sum (s:=univ) (fun i _ => center_le (w:=w) hx i hp)).trans hf
  have h₃ := (sum_le_sum (s:=univ) (fun i _ =>
    Nat.mul_le_mul_right (μ i) (center_le (w:=w) hx i hp))).trans hg
  have h₀ : d*p.rank*(p.rank-1)≤132104*p.rank*(p.rank-1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
  change (∑ i, ((p.disc*(obs S w i p).norm + p.count*(obs S w i p).full p.rank) +
    p.slope*(obs S w i p).full p.rank*μ i)) ≤ _
  simp only [sum_add_distrib,mul_assoc,←mul_sum]
  unfold fixed own
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
    (Nat.mul_le_mul_left _ h₃)).trans ?_
  linarith only [Nat.mul_le_mul_left p.disc h₀,Nat.mul_le_mul_left p.count hd,Nat.mul_le_mul_left p.slope ha]

theorem coupled (h : S.Valid b u w d L μ)
    (hd : d≤132104) (hx : xs.map key = scheme S) (hp : p∈xs) (hq : q∈xs) :
    (∑ i,p.join q*(obs S w i p).dot (obs S w i q)) ≤
      pair p q + spread p q * S.slack p.times + p.join q*p.rank*S.slack q.times := by
  by_cases hh : p.times=q.times
  · have he : p.join q=0 := by simp [Band.join,hh]
    simp [pair,spread,he]
  obtain ⟨hi,he⟩ := relate hx hp
  obtain ⟨hj,hj'⟩ := relate hx hq
  have hc := h.contact _ hi _ hj hh
  rw [he,hj'] at hc
  have hb := (sum_le_sum (s:=univ) (fun i _ => dot_le (w:=w) S i p q)).trans hc
  have h₀ : d*p.rank*q.rank ≤ 132104*p.rank*q.rank :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
  rw [←mul_sum]
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  unfold pair spread
  linarith only [Nat.mul_le_mul_left (p.join q) h₀]

theorem loose (h : S.Valid b u w d L μ)
    (hd : d≤132104) (ha : L ≤ 132104*b+A)
    (hx : xs.map key = scheme S) (hp : p∈xs) :
    (∑ i, fare (obs S w i) xs (μ i) p) ≤
      flat b u xs p + p.slope*A + (own b u p + pile xs (spread p)) * S.slack p.times +
      pile xs (fun q => p.join q*p.rank*S.slack q.times) := by
  simp only [fare,sum_add_distrib,pile_sum]
  have hc := pile_le (l:=xs) (fun q hq => coupled h hd hx hp hq)
  simp only [pile_add,pile_mul] at hc
  have hb := basic h hd ha hx hp
  rw [sum_add_distrib] at hb
  unfold flat
  rw [add_mul]
  omega

end Aster71.Spire.Third.Cliff
end
end UnitCliffCharge
