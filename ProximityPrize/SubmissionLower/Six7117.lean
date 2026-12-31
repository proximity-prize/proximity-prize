import ProximityPrize.SubmissionLower.SexticSupply
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.Diagonal6
import Mathlib.Algebra.BigOperators.Intervals
-- Each row records the low bits shared by consecutive certificates.
private def expandSteps (step last : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, x, _ => [(last,x)]
  | j+1, a, x, p =>
    let b := Nat.land p 511
    let u := Nat.shiftRight p 9
    let w := Nat.land u 511
    let r := Nat.shiftRight u 9
    let y := Nat.add (Nat.mod x (Nat.shiftLeft 1 b))
      (Nat.shiftLeft (Nat.mod r (Nat.shiftLeft 1 w)) b)
    (a,x) :: expandSteps step last j (Nat.add a step) y (Nat.shiftRight r w)

private def tq (n p : Nat) :=
  expandSteps (Nat.land (Nat.shiftRight p 14) 16383)
    (Nat.land (Nat.shiftRight p 28) 16383) n (Nat.land p 16383)
    (Nat.mod (Nat.shiftRight p 51) (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight p 42) 511)))
    (Nat.shiftRight p (Nat.add 51 (Nat.land (Nat.shiftRight p 42) 511)))



-- Sextic contact orders, vertical pivots and diagonal uniform receipts.
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E] {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* E} {δ : (Polynomial E)}
private theorem small_derivative6 {A : (Polynomial E)}
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 5 → (n : E) ≠ 0)
    (ha : 0 < A.natDegree) (hb : A.natDegree ≤ 5) : derivative A ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : (Polynomial E) => p.coeff (A.natDegree-1)) h
  change (derivative A).coeff _ = (0 : (Polynomial E)).coeff _ at h₀
  rw [coeff_derivative,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha] at h₀
  have hh : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
  exact (mul_ne_zero hh (hchar _ ha hb)) h₀

private theorem partial_derivative6 {A B : (Polynomial E)} (hc : IsCoprime A B)
    (hd : A*B ∣ δ * derivative (A*B)) : A ∣ δ * derivative A := by
  have hd' := (dvd_mul_right A B).trans hd
  rw [derivative_mul,mul_add,←mul_assoc] at hd'
  have hu : A ∣ δ * (A * derivative B) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact hc.dvd_of_dvd_mul_right ((dvd_add_left hu).mp hd')
theorem small_factors6 (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 5 → (n : E) ≠ 0)
    (hq : Q ≠ 0) (hq₄ : Q.natDegree ≤ 5)
    (hd : δ ≠ 0) (hd₂ : δ.natDegree ≤ 1)
    (hdiv : Q.map ρ ∣ δ * derivative (Q.map ρ)) :
    ∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1 := by
  intro R hr hRQ
  by_contra! h₂
  obtain ⟨A,rfl⟩ := hRQ
  have ha := right_ne_zero_of_mul hq
  rw [natDegree_mul hr.ne_zero ha] at hq₄
  have hr₀ : 0 < R.natDegree := by omega
  have hnr : (R.map ρ).natDegree = R.natDegree := natDegree_map_eq_of_injective hρ R
  have hrr : IsCoprime (R.map ρ) (derivative (R.map ρ)) := by
    rw [derivative_map]
    refine coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
    intro hrd
    have hne : derivative R ≠ 0 := by
      intro he
      have hh := small_derivative6 (A:=R.map ρ) hchar (by omega) (by omega)
      exact hh (by rw [derivative_map,he,Polynomial.map_zero])
    exact (natDegree_derivative_lt hr₀.ne').not_ge (natDegree_le_of_dvd hrd hne)
  have hdr : R.map ρ ∣ δ := by
    apply hrr.dvd_of_dvd_mul_right
    by_cases hrA : R ∣ A
    · obtain ⟨B,rfl⟩ := hrA
      rw [natDegree_mul hr.ne_zero (right_ne_zero_of_mul ha)] at hq₄
      have hnb : ¬R ∣ B := by
        intro hh
        have := natDegree_le_of_dvd hh (right_ne_zero_of_mul ha)
        omega
      have hs := coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr hnb)
      rw [←mul_assoc,←pow_two,Polynomial.map_mul,Polynomial.map_pow] at hdiv
      have hp := partial_derivative6 hs.pow_left hdiv
      rw [pow_two,derivative_mul] at hp
      have hne : R.map ρ ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (R.map ρ).natDegree)
      have ht : IsUnit (2 : Polynomial E) := by
        have hu : (2:E) ≠ 0 := by simpa using hchar 2 (by decide) (by decide)
        simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hu).map (C : E →+* Polynomial E)
      obtain ⟨v,hv⟩ := hp
      have hp' : R.map ρ ∣ (2 : Polynomial E)*(δ*derivative (R.map ρ)) := by
        refine ⟨v,mul_left_cancel₀ hne ?_⟩
        linear_combination hv
      exact (ht.dvd_mul_left).mp hp'
    have hs := coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr hrA)
    rw [Polynomial.map_mul] at hdiv
    exact partial_derivative6 hs hdiv
  have hle := natDegree_le_of_dvd hdr hd
  omega

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical
variable {K E : Type} [Field K] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E
theorem descend6 {P Q : (Polynomial (Polynomial K))} {ρ : (Polynomial K) →+* Param E} {w : Param E} {L J den : V₃}
    (hρ : Function.Injective ρ) (hw : w ≠ 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 5 → (n : E) ≠ 0)
    (hQ : Q.map ρ = C w * base E L) (hP : P.map ρ = C w * base E J)
    (hne : Q ≠ 0) (hc : IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdiv : L ∣ den*J^2*MvPolynomial.pderiv 0 L)
    (h₄ : MvPolynomial.degreeOf 0 L ≤ 5) (h₂ : MvPolynomial.degreeOf 0 den ≤ 1) :
    ∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1 := by
  have h₀ : base E L ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hL
  have hδ : base E den ≠ 0 := (map_ne_zero_iff _ (base_injective E)).mpr hd
  have hq₄ : Q.natDegree ≤ 5 := by
    rw [←natDegree_map_eq_of_injective hρ,hQ,natDegree_mul (C_ne_zero.mpr hw) h₀,
      natDegree_C,zero_add,base_degree]
    exact h₄
  have hc' (n : ℕ) (hn : 0 < n) (hn' : n ≤ 5) : (n : Param E) ≠ 0 := by
    have hi := (ι E).comp (MvPolynomial.C (σ:=Fin 2))
    simpa only [map_natCast] using (map_ne_zero_iff hi hi.injective).mpr (hchar n hn hn')
  by_cases pos : 0 < Q.natDegree
  case neg =>
    exact fun R _ h => (natDegree_le_of_dvd h hne).trans (by omega)
  refine small_factors6 hρ hc' hne hq₄ hδ (by rw [base_degree]; exact h₂) ?_
  apply cancel_numerator hρ pos hc.symm
  have h := map_dvd (base E) hdiv
  rw [_root_.map_mul,_root_.map_mul,_root_.map_pow,←base_derivative] at h
  rw [hQ,hP,derivative_mul,derivative_C,zero_mul,zero_add]
  obtain ⟨a,ha⟩ := h
  refine ⟨(C w)^2*a,?_⟩
  linear_combination (C w)^3 * ha

end Koala29.Contact.Rational
end
end

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open MvPolynomial
open scoped Polynomial Classical
variable {k E : Type} [Field k] [Field E]
local notation "V₃" => MvPolynomial (Fin 3) E

theorem classify_linear6 {P Q : (Polynomial (Polynomial (Param k)))} {ρ : (Polynomial (Param k)) →+* Param E}
    {A H F : Global E} {u w : E} {L J den : V₃}
    (hρ : Function.Injective ρ)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 5 → (n : E) ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0)
    (htr : A = MvPolynomial.C w * F) (he : H = MvPolynomial.C u * F)
    (hlin : H = rename (![0,3,4] : Fin 3 → Fin 5) L * MvPolynomial.X 1 +
      rename (![0,3,4] : Fin 3 → Fin 5) (-J))
    (hb : bi E A = Polynomial.C (Q.map ρ) * Polynomial.X + Polynomial.C (P.map ρ))
    (hrel : Q ≠ 0 ∧ IsRelPrime P Q)
    (hL : L ≠ 0) (hd : den ≠ 0)
    (hdv : L ∣ den*J^2*pderiv 0 L)
    (hd₄ : degreeOf 0 L ≤ 5)
    (hsmall : degreeOf 0 den ≤ 1) :
    ∀ R, Prime R → R ∣ Q → R.natDegree ≤ 1 := by
  have htr' : A = MvPolynomial.C (w/u) * H := by
    rw [htr,he,←mul_assoc,←map_mul,div_mul_cancel₀ w hu]
  rw [htr',hlin] at hb
  obtain ⟨hQ,hP⟩ := bi_base_linear (L:=L) (J:=-J) hb
  have hn : ι E (MvPolynomial.C (w/u)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.C_injective ..)).mpr (div_ne_zero hw hu))
  exact descend6 hρ hn hchar hQ hP hrel.1 hrel.2 hL hd (by rw [neg_sq]; exact hdv) hd₄ hsmall

end Koala29.Contact.Rational
end
end
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
open scoped Polynomial Classical
variable {K I : Type} [Field K] [Fintype I] {P Q R : K[X][X]}
variable {u : K[X]} {a b : I → K} {k x E n e : ℕ} {s : I → ℕ}
theorem weighted_factor6 (hu : u ≠ 0) (hR : R ≠ 0) (hdeg : R.natDegree = e)
    (hn : n = 1) (he : n*e ≤ 5)
    (hQ : weighted (C u * R^n) k (5*k+x)) :
    ∃ H : ℕ, weighted R k (e*k+H) ∧ u.natDegree+n*H ≤ (5-n*e)*k+x := by
  have hp (j : ℕ) (hj : (R^n).coeff j ≠ 0) :
      u.natDegree + ((R^n).coeff j).natDegree + j*k ≤ 5*k+x := by
    have hh := hQ j (by rw [coeff_C_mul]; exact mul_ne_zero hu hj)
    rw [coeff_C_mul,natDegree_mul hu hj] at hh
    exact hh
  have ht : R.coeff e ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hR
  subst n
  simp only [one_mul,pow_one] at he hp ⊢
  have hl := hp e ht
  have hd := Nat.mul_le_mul_right k he
  refine ⟨(5-e)*k+x-u.natDegree,?_,?_⟩
  · intro j hj
    have := hp j hj
    rw [Nat.sub_mul]
    omega
  · rw [Nat.sub_mul]
    omega
theorem centered6 (hp : P.natDegree ≤ 6)
    (hR : R ≠ 0) (hdeg : R.natDegree=e)
    (hn : 0 < n) (he : n*e ≤ 5)
    (hu : u ≠ 0) (heq : Q=C u * R^n) (hrel : IsRelPrime P Q)
    (hrow : smallRows P Q a b s) (i : I)
    {r : ℕ} (hr : r ≤ e) (hord : ExactAt (moved (a i) (b i) R) r) :
    let c := rootMultiplicity (a i) u
    let v := exception c n r (s i)
    let w := rootMultiplicity (a i) (resultant R P e 6)
    s i ≤ n*r+c+(if c+v=0 then 0 else 1) ∧
    (v=0 ∨ (v=1 ∧ c=0 ∧ ¬Sharp (moved (a i) (b i) R) r)) ∧
    s i*r ≤ w+v*r := by
  subst e
  intro c v w
  have hd : R ∣ Q := by rw [heq];exact dvd_mul_of_dvd_right (dvd_pow_self R hn.ne') _
  have hne := resultant_ne_of_relPrime hR (hrel.symm.of_dvd_left hd) hp
  have hs := hrow i
  rw [heq,map_mul,map_pow,moved_cast] at hs
  obtain ⟨hu₁,hu₂⟩ := xd_exact hu (a i)
  have deg : (moved (a i) (b i) R).natDegree ≤ R.natDegree := (moved_natDegree ..).le
  obtain ⟨hlim,hcase,hdiv⟩ := exact_charge hu₁ hu₂ hord hr deg hn
      (by omega : n * R.natDegree+1 ≤ 6) (hs 0) (hs 1)
  refine ⟨hlim,hcase,?_⟩
  rw [moved_resultant _ _ hp,xd_taylor] at hdiv
  have hw : r*(s i-v) ≤ w := (le_rootMultiplicity_iff hne).mpr hdiv
  rw [mul_comm,Nat.sub_mul] at hw
  exact Nat.sub_le_iff_le_add.mp hw

theorem sum_linear6 (hI : Fintype.card I = 262144) (ha : Function.Injective a)
    (hk : 132039 ≤ k) (hk' : k ≤ 132282) (hE : E ≤ 2422)
    (hp : P.natDegree ≤ 6) (wp : weighted P k (6*k+x))
    (hq : Q.natDegree ≤ 5) (wq : weighted Q k (5*k+x))
    (hQ : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hs : ∀ i, s i ≤ 7) (hrow : smallRows P Q a b s)
    (hlin : ∀ T, Prime T → T ∣ Q → T.natDegree ≤ 1) :
  20 * (∑ i, s i) + 29*E ≤ 20 * (3*262144 + 327700) + 29*x := by
  let R := Q.primPart
  let u := Q.content
  let e := R.natDegree
  have hR : R ≠ 0 := primPart_ne_zero Q
  have heq : Q = C u * R^1 := by rw [pow_one];exact eq_C_content_mul_primPart Q
  have hu : u ≠ 0 := by intro h;rw [h,map_zero,zero_mul] at heq;exact hQ heq
  have hd : R ∣ Q := primPart_dvd Q
  have he : e ≤ 5 := (natDegree_le_of_dvd hd hQ).trans hq
  have h1e : 1*e ≤ 5 := by omega
  obtain ⟨H,hwR,hH⟩ := weighted_factor6 hu hR (show R.natDegree=e by rfl)
    rfl h1e (show weighted (C u * R^1) k (5*k+x) by rw [← heq];exact wq)
  simp only [one_mul] at hH
  have hlocal (i : I) : ∃ r : ℕ, Sharp (moved (a i) (b i) R) r :=
    linear_moved _ _ (moved_full _ _ (isPrimitive_primPart Q))
      (fun T hT hi => hlin T hT (hi.trans hd))
  choose r hr using hlocal
  let c (i : I) := rootMultiplicity (a i) u
  let w (i : I) := rootMultiplicity (a i) (resultant R P e 6)
  have br (i : I) : r i ≤ e := by
    have hh := (hr i).bound
    rw [moved_natDegree] at hh
    exact hh
  have eqs (i : I) : s i ≤ r i + c i + (if c i + 0 = 0 then 0 else 1) ∧
      s i * r i ≤ w i + 0 * r i := by
    have h := centered6 hp hR (show R.natDegree=e by rfl) (by decide : 0 < 1) h1e hu heq
      hrel hrow i (br i) (hr i).exactAt
    have hv : exception (c i) 1 (r i) (s i) = 0 :=
      h.2.1.resolve_right (fun hn => hn.2.2 (hr i))
    exact ⟨by simpa only [hv,one_mul] using (show
        s i ≤ 1*r i + c i + (if c i + exception (c i) 1 (r i) (s i) = 0 then 0 else 1)
        from h.1),by rw [← hv];exact h.2.2⟩
  refine contactDual6 univ s r c (fun _ => 0) w e k x E H
    (by simpa using hI) he hk hk' hE (fun i _ => br i)
    (fun _ _ => .inl rfl) (fun i _ => hs i) (fun i _ => (eqs i).1)
    (fun i _ => (eqs i).2) ?_ ?_ (by simp)
  · exact le_trans (Nat.add_le_add_right (sum_multiplicities ha u) H) hH
  exact le_trans (sum_multiplicities ha _) (degree_resultant hwR wp)

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Polynomial Classical
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]
variable [Infinite K] [NeZero (2:K)] {F : Global K} {h x : ℕ}

theorem Sites.sextic (z : Sites K I J R h) (hl : 1004 ≤ h) (hu : h ≤ 1208)
    (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) (hq : F.support.sup jet=6)
    (hx : altitude (131071+h) F = 6*(131071+h)-1+x)
    (hc : ∀ T, Prime T → T ∣ Rational.bi K (layer 1 F) → T.natDegree ≤ 1) :
    ∀ s : I → ℕ, z.atOrder F 7 s →
      20*(∑ i, s i)+29*z.faults F ≤ 20*(3*262144+327700)+29*x := by
  intro s hs
  obtain ⟨hQ,hrel⟩ := Rational.relation hF hz
  obtain ⟨hp,wp,hd,wq⟩ := Rational.sextic_layers (by omega : 0 < 131071+h) hq hx
  let a := fun i => Rational.includeK K (z.x i)
  let b := fun i => Rational.includeK K (z.r i)
  have ha : Function.Injective a := by
    intro i j hij
    have h := (Rational.includeK K).injective hij
    have he : Sum.inl (β:=J ⊕ R) i = Sum.inl j := z.separate h
    exact Sum.inl.inj he
  have hrow : Syl.smallRows (Rational.bi K (layer 0 F)) (Rational.bi K (layer 1 F)) a b s :=
    fun i v => hs.rows hz i v
  have hs₀ : ∀ i, s i ≤ 7 := hs.upper hz hF hq
  have hk : 132039 ≤ 131071+h := by omega
  have hk' : 131071+h ≤ 132282 := by omega
  have hE : z.faults F ≤ 2422 := (z.faults_le F).trans (by omega)
  exact Syl.sum_linear6 z.size ha hk hk' hE hp wp hd wq hQ hrel hs₀ hrow hc
end Koala29.Contact
end


section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Sextic
variable {F : R} {H : Raw} {G : Root F} {a b : ℕ}
theorem rational_graph_witness [Fact (Irreducible (plane F))]
    (law : Law F (jetH H) (topH H) (botH H) G) (hf : F ∣ includeRaw H) (hh : Flow.Fits H 6 1 a b) :
    ∃ L T den num : V₃, Data F H G a b L T den num ∧
      includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots (-T) ∧
      L ∣ den*T^2*pderiv 0 L := by
  obtain ⟨L,T,h,hl,ht⟩ := split_linear (dims_raw hh)
  have h' : Flow.Fits (pderivX H) 6 1 a b := fun e he => hh e (support_pderivX_subset _ he)
  obtain ⟨U,W,hs,hu,hw⟩ := split_linear (dims_raw h')
  have hr := eq_root hf h
  have hn := numerator_eval h hs hr
  have hb := bottom_eq h
  have hd := law.bottom_ne
  rw [hb,residue_base] at hd
  have hm : (2:V₃)*L ≠ 0 := by intro hz;rw [hz,map_zero] at hd;contradiction
  have hL := right_ne_zero_of_mul hm
  have hnum := numerator_bound hl ht hu hw
  obtain ⟨den,num,g,hcop,hden,hN⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
  have hgd : g*den ≠ 0 := by rwa [hden]
  have hg := left_ne_zero_of_mul hgd
  have hde := right_ne_zero_of_mul hgd
  have hhg (x : Fin 3) : degreeOf x g + degreeOf x den = degreeOf x L := by
    rw [←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
      show (2:V₃)=C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  refine ⟨L,-T,den,num,?_,by rw [neg_neg]; exact h,Quintic.cleared_derivative L T U W g den num hden hN⟩
  refine ⟨hL,hde,hcop,hr,?_,?_,hl,fun x => by rw [degreeOf_neg]; exact ht x,?_,?_⟩
  · have hbal := law.balance.equation
    rw [hb,residue_base] at hbal
    have h₀ : inject F L ≠ 0 := inject_ne hL
    have h₁ : inject F den ≠ 0 := inject_ne hde
    have h₂ : inject F g ≠ 0 := inject_ne hg
    rw [map_div₀]
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
    apply mul_left_cancel₀ h₂
    rw [←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
    ring
  · intro z hz
    have hactive := hz.active
    rw [hb,eval_base,←hden,map_mul] at hactive
    exact right_ne_zero_of_mul hactive
  · intro x
    have := hhg x
    have := hl x
    omega
  intro x
  by_cases he : num = 0
  · simp [he]
  have hh' := hnum x
  rw [←hN,degreeOf_mul_eq hg he] at hh'
  have := hhg x
  omega

end Sextic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {P : Ideal R} {F : R} {H : Flow.Raw} {G : Root F}
  [Fact (Irreducible (plane F))]

theorem Data.classify {L T den num : V₃} {a b : ℕ} {k : Type} [Field k] {φ : Polynomial k →+* Ω}
    {f : Koala29.Contact.Global k} {w : Ω}
    (g : Data F H G a b L T den num)
    (hlin : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots (-T))
    (hdv : L ∣ den*T^2*pderiv 0 L)
    (hsmall : degreeOf 0 den ≤ 1)
    (graph : InGraph P F H)
    (hφ : Function.Injective φ)
    (hprime : Prime f) (hz : degreeOf 2 f = 1)
    (hw : w ≠ 0) (htr : transfer φ f = MvPolynomial.C w * F) :
    ∀ T, Prime T → T ∣ bi k (Koala29.Contact.layer 1 f) → T.natDegree ≤ 1 := by
  obtain ⟨u,hu,he⟩ := graph.lift.proportional graph.proportional
  exact classify_linear6 (coeffEmbed_inj φ hφ)
    (fun n hn hn' => Flow.nat_ne hn (by unfold p7000; omega))
    hw hu htr he hlin (bi_transfer φ hz) (relation hprime hz)
    g.lead g.live hdv (g.lead_bound 0) hsmall
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
open scoped Classical
variable {P : Ideal R} {F : R} {H : Flow.Raw} {d : ℕ}

namespace Wide
def Orthogonal (F : R) (H : Raw) : Prop :=
  ∃ G : Root F, ∃ law : Law F (jetH H) (topH H) (botH H) G,
    letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
    ∃ L T den num : MvPolynomial (Fin 3) Ω, Data F H G (planeA F) (planeB F) L T den num ∧
      2 ≤ degreeOf 0 den
end Wide

theorem factors_of_narrow {k : Type} [Field k] {φ : Polynomial k →+* Ω}
    {f : Koala29.Contact.Global k} {w : Ω}
    (hor : ¬ Wide.Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H)
    (hx : planeX F = 6) (hy : planeY F = 1)
    (hφ : Function.Injective φ) (hprime : Prime f) (hz : degreeOf 2 f = 1)
    (hw : w ≠ 0) (htr : transfer φ f = MvPolynomial.C w * F) :
    ∀ T, Prime T → T ∣ bi k (Koala29.Contact.layer 1 f) → T.natDegree ≤ 1 := by
  obtain ⟨G,law⟩ := make_law l graph (by omega)
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  have h := graph.lift.fits law.free
  rw [hx,hy] at h
  obtain ⟨L,T,den,num,g,hlin,hdv⟩ := rational_graph_witness law graph.proportional h
  have hsmall : degreeOf 0 den ≤ 1 := by
    by_contra! hbad
    exact hor ⟨G,law,L,T,den,num,g,hbad⟩
  exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end Iris71.Geo.Radial.Sextic
end
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h : ℕ} {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem small_price (hor : ¬ Orthogonal F H) (cutoff : 1024 ≤ h) (hu : h ≤ 1208)
    (hx : planeX F = 6) (hy : planeY F = 1)
    (ha' : planeA F ≤ 11000) (hb' : planeB F ≤ 24) (on₀ : On g s P Γ)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s)
    (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P) :
    Γ.card < 760*100000000000000 := by
  obtain ⟨c,hc,hprop⟩ := graph.lift.proportional graph.proportional
  obtain ⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩ :=
    Interp.descend (H:=H) law hy on₀ hc hprop
  have hsmall := factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
  rw [hx] at hq
  let m := B₀.natDegree - a
  have hl : 1004 ≤ m := by unfold m; omega
  have hu' : m ≤ 1208 := by unfold m; omega
  have heq : a + m = B₀.natDegree := by unfold m; omega
  have hm : m < K1.p := hu'.trans_lt (show 1208 < K1.p by decide)
  obtain ⟨D,hn,hg,hh⟩ := sites_available (h:=m) ch agree hm (by omega) heq.ge
  let z := poleSites D hm hn r
  let k := 131071 + m
  have hf := altitude_floor hz hq k (by unfold k; omega)
  let x := altitude k f₀ - (6*k-1)
  have hX : altitude (131071+m) f₀ = 6*(131071+m)-1+x := (Nat.add_sub_of_le hf).symm
  letI : NeZero (2:K1_14.L) := ⟨by
    intro h2
    have h2' := (CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
    exact (show ¬ K1.p ∣ 2 by decide) h2'⟩
  have order := z.sextic hl hu' hprime hz hq hX hsmall
  have bound := Q6.graph_reserve_24 z (by omega) (by omega) hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
    hX.ge order includePoly includePoly_injective Γ (fun t => K1_14.liftPoly (g t))
    (centered s) (fun t ht => hg t (hs ht)) hon (fun t ht => hh t (hs ht))
    (quote_from_chord ch agree heq hl hu' hs) (weight_nn72 m) (by
      have hq : quoteHeight71 m ≤ 1128 := by unfold quoteHeight71;split_ifs <;> omega
      have hq' : (quoteHeight71 m:ℚ) ≤ 1128 := by exact_mod_cast hq
      norm_num [weight72,p7000]
      linarith)
  exact lt_of_le_of_lt (Nat.le_add_right _ _) bound

end Iris71.Geo.Radial.Sextic.Wide.Catalog
end

section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option autoImplicit false

namespace Koala29.Vertical6
open Polynomial
open scoped Polynomial Classical

variable {K : Type*} [Field K] {L T den : (Polynomial K)} {d w j : ℕ}

/-- Divide in one variable and use the exact top degree on the first factor. -/
private lemma tight_split {u v N : ℕ} {A B P : (Polynomial K)} (ha : A ≠ 0)
    (hc : IsCoprime A B) (hu : A.natDegree = u) (hv : B.natDegree ≤ v)
    (hm : u + v ≤ N) (hp : P.natDegree ≤ N) :
    ∃ U V : (Polynomial K), U.natDegree + u ≤ N ∧ V.natDegree + v ≤ N ∧ P = A*U+B*V := by
  obtain ⟨a,b,hab⟩ := hc
  let V := (P*b) % A
  let U := P*a + B * ((P*b)/A)
  have heq : P = A*U+B*V := by
    dsimp only [U,V]
    linear_combination -P * hab - B * (EuclideanDomain.mod_add_div (P*b) A)
  have hV : V.natDegree ≤ u := by
    rw [←hu]
    exact natDegree_le_natDegree (Polynomial.degree_mod_lt (P*b) ha).le
  refine ⟨U,V,?_,by omega,heq⟩
  by_cases hU : U = 0
  · rw [hU,natDegree_zero]; omega
  have hprod : (B*V).natDegree ≤ N :=
    natDegree_mul_le.trans ((Nat.add_le_add hv hV).trans (by omega))
  have hA : (A*U).natDegree ≤ N := by
    rw [show A*U = P - B*V by linear_combination -heq]
    exact natDegree_sub_le _ _ |>.trans (max_le hp hprod)
  rw [natDegree_mul ha hU,hu] at hA
  omega

private lemma projection_split (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 5) (ht5 : T.natDegree ≤ 6)
    (hu : L.natDegree = 5 ∨ T.natDegree = 6) (hd : w+1+5 ≤ d)
    {P : (Polynomial K)} (hp : P.natDegree ≤ d+5*(w+1)) :
    ∃ U V : (Polynomial K), U.natDegree ≤ d+5*w ∧ V.natDegree ≤ d-1+5*w ∧ P = L*U+T*V := by
  rcases hu with h|h
  · obtain ⟨U,V,h₁,h₂,h₃⟩ := tight_split hl hc h ht5 (by omega) hp
    exact ⟨U,V,by omega,by omega,h₃⟩
  obtain ⟨V,U,h₁,h₂,h₃⟩ := tight_split ht hc.symm h hl4 (by omega) hp
  exact ⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩

/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem projection_mem {V : Type*} [AddCommGroup V] [Module K V]
    (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 5) (ht5 : T.natDegree ≤ 6)
    (hu : L.natDegree = 5 ∨ T.natDegree = 6) (hd : w+5 ≤ d)
    (q : (Polynomial K) →ₗ[K] V) (S : Submodule K V)
    (hgen : ∀ m n : ℕ, n ≤ w → m+n ≤ d → q (Polynomial.X^m*T^n*L^(w-n)) ∈ S)
    (P : (Polynomial K)) (hp : P.natDegree ≤ d+5*w) : q P ∈ S := by
  induction w generalizing d q P with
  | zero =>
    rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hx : q (Polynomial.X^i) ∈ S := by simpa using hgen i 0 le_rfl (by omega)
    rw [C_mul',map_smul]
    exact S.smul_mem _ hx
  | succ w ih =>
    obtain ⟨U,V,hU,hV,rfl⟩ := projection_split hl ht hc hl4 ht5 hu hd hp
    rw [map_add]
    apply S.add_mem
    · apply ih (d:=d) (by omega) (q.comp (Algebra.lmul K (Polynomial K) L)) _ U hU
      intro m n hn hmn
      change q (L * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m n (by omega) hmn
      rwa [show w+1-n=w-n+1 by omega,pow_succ,←mul_assoc,
        mul_comm _ L] at h
    · apply ih (d:=d-1) (by omega) (q.comp (Algebra.lmul K (Polynomial K) T)) _ V hV
      intro m n hn hmn
      change q (T * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m (n+1) (by omega) (by omega)
      rw [show w+1-(n+1)=w-n by omega,pow_succ] at h
      convert h using 2
      ring

/-- Select exactly the desired number of original indices. -/
private lemma select_indices {ι V : Type*} [AddCommGroup V] [Module K V]
    (A : Finset ι) (f : ι → V) {n : ℕ}
    (hr : n ≤ Module.finrank K (Submodule.span K (Set.range fun z : A => f z.val))) :
    ∃ I : Finset ι, I.card = n ∧ I ⊆ A ∧ LinearIndependent K (fun z : I => f z.val) := by
  obtain ⟨κ,a,ha,he,hli⟩ := exists_linearIndependent' K (fun z : A => f z.val)
  letI : Finite κ := Finite.of_injective _ ha
  letI : Fintype κ := Fintype.ofFinite _
  rw [←he,finrank_span_eq_card hli] at hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card κ by simpa using hr)
  let g : Fin n ↪ ι :=
    ⟨fun i => (a (e i)).val,Subtype.val_injective.comp (ha.comp e.injective)⟩
  let I := Finset.univ.map g
  have hx : ∀ z : I, ∃ i : Fin n, g i = z.val := by
    intro z
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp z.property
    exact ⟨i,hi⟩
  choose b hb using hx
  have hinj : Function.Injective b := by
    intro i j hij
    exact Subtype.ext ((hb i).symm.trans ((congrArg g hij).trans (hb j)))
  refine ⟨I,by simp [I],?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (a (e i)).property
  · have h := (hli.comp e e.injective).comp b hinj
    change LinearIndependent K (fun z : I => f (g (b z))) at h
    simpa only [hb] using h

theorem projection_independent (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 5) (ht5 : T.natDegree ≤ 6)
    (hu : L.natDegree = 5 ∨ T.natDegree = 6) (hd : w+5 ≤ d)
    (hden : 2 ≤ den.natDegree) :
    ∃ I : Finset (ℕ × ℕ), I.card = min (2*j) (d+5*w+1) ∧
      (∀ z ∈ I, z.2 ≤ w ∧ z.1+z.2 ≤ d) ∧
      LinearIndependent K (fun z : I => Ideal.Quotient.mk (Ideal.span {den^j})
        (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))) := by
  let n := min (2*j) (d+5*w+1)
  let J := Ideal.span ({den^j} : Set (Polynomial K))
  let q : (Polynomial K) →ₗ[K] ((Polynomial K) ⧸ J) := (Ideal.Quotient.mkₐ K J).toLinearMap
  let f := fun z : ℕ × ℕ => q (Polynomial.X^z.1*T^z.2*L^(w-z.2))
  let A := ((Finset.range (d+1)).product (Finset.range (w+1))).filter
    (fun z => z.1+z.2 ≤ d)
  have hA (z : ℕ × ℕ) : z ∈ A ↔ z.2 ≤ w ∧ z.1+z.2 ≤ d := by
    constructor
    · intro hz
      obtain ⟨hzl,hzg⟩ := Finset.mem_filter.mp hz
      have hzr := Finset.mem_range.mp (Finset.mem_product.mp hzl).2
      exact ⟨Nat.le_of_lt_succ hzr,hzg⟩
    · rintro ⟨ht,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,h⟩
  let S := Submodule.span K (Set.range fun z : A => f z.val)
  have hgen : ∀ m t : ℕ, t ≤ w → m+t ≤ d → q (Polynomial.X^m*T^t*L^(w-t)) ∈ S := by
    intro m t ht hm
    exact Submodule.subset_span ⟨⟨(m,t),(hA _).mpr ⟨ht,hm⟩⟩,rfl⟩
  have hmem : ∀ p : degreeLT K n, q p.val ∈ S := by
    intro p
    apply projection_mem hl ht hc hl4 ht5 hu hd q S hgen
    by_cases hp : p.val = 0
    · rw [hp,natDegree_zero]; omega
    have hu := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    unfold n at hu
    omega
  let φ : degreeLT K n →ₗ[K] S := (q.comp (degreeLT K n).subtype).codRestrict S hmem
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply Subtype.ext
    change P.val = 0
    by_contra hne
    have hv : Ideal.Quotient.mk J P.val = 0 := congrArg Subtype.val hP
    have hdvd : den^j ∣ P.val := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem).mp hv)
    have he := natDegree_le_of_dvd hdvd hne
    rw [natDegree_pow] at he
    have hm := Nat.mul_le_mul_left j hden
    rw [Nat.mul_comm j 2] at hm
    have hp := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp P.property)
    unfold n at hp
    omega
  haveI : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range _)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi_fintype] at hr
  have hn : n ≤ Module.finrank K S := by simpa using hr
  obtain ⟨I,hI,hsub,hind⟩ := select_indices A f hn
  exact ⟨I,hI,fun z hz => (hA z).mp (hsub hz),hind⟩

end Koala29.Vertical6
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
namespace Koala29.Vertical6

section
open Polynomial IsLocalization
open scoped nonZeroDivisors Polynomial

private theorem coprime_of_common_degree_zero {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] {L T : (Polynomial R)}
    (hl : L ≠ 0) (hcop : ∀ D, D ∣ L → D ∣ T → D.natDegree = 0) :
    IsCoprime (L.map (algebraMap R K)) (T.map (algebraMap R K)) := by
  have inj := IsFractionRing.injective R K
  apply IsRelPrime.isCoprime
  intro p hp hq
  have hp₀ : p ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hp
    apply hl
    apply Polynomial.map_injective _ inj
    rw [Polynomial.map_zero]
    exact hp
  let q := integerNormalization R⁰ p
  obtain ⟨c,hc,(he : q.map _ = _)⟩ := integerNormalization_spec R⁰ p
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  have hc₀ : algebraMap R K c ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hc (inj (h.trans (map_zero _).symm))
  have hc₁ : IsUnit (C (algebraMap R K c)) := (isUnit_iff_ne_zero.mpr hc₀).map _
  have hd : q.primPart.map (algebraMap R K) ∣ p := by
    apply hc₁.dvd_mul_left.mp
    rw [← he]
    conv_rhs => rw [q.eq_C_content_mul_primPart,Polynomial.map_mul]
    exact dvd_mul_left _ _
  have hq₀ := hcop _ ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hp)) ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hq))
  rw [natDegree_primPart] at hq₀
  apply Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=R) hp₀
  change IsUnit q.primPart
  rw [eq_C_of_natDegree_eq_zero hq₀]
  exact isUnit_primPart_C _
end

open MvPolynomial
private def seedSum {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω) :
    MvPolynomial (Fin 2) Ω :=
  ∑ a, ∑ b, C (f a b) * (MvPolynomial.X 0 ^ a.val * MvPolynomial.X 1 ^ b.val)

private theorem seedSum_zero {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω)
    (h : seedSum f = 0) : ∀ a b, f a b = 0 := by
  classical
  let M (a : Fin A) (b : Fin B) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 a.val + Finsupp.single 1 b.val
  intro a b
  have hi (u : Fin A) (v : Fin B) : M u v = M a b ↔ u = a ∧ v = b := by
    constructor
    · intro he
      have h₀ := DFunLike.congr_fun he 0
      have h₁ := DFunLike.congr_fun he 1
      simp [M,Finsupp.single_apply] at h₀ h₁
      exact ⟨Fin.ext h₀,Fin.ext h₁⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have hc := congrArg (fun (P : MvPolynomial (Fin 2) Ω) => P.coeff (M a b)) h
  simp only [seedSum, coeff_sum,coeff_C_mul,X_pow_eq_monomial,monomial_mul,one_mul,
    coeff_monomial] at hc
  change (∑ u, ∑ v, f u v * if M u v = M a b then 1 else 0) = 0 at hc
  simpa [hi,ite_and] using hc

private theorem image_seedSum {Ω K : Type*} [Field Ω] [Field K] {A B : ℕ}
    (κ : MvPolynomial (Fin 2) Ω →+* K)
    (L T : MvPolynomial (Fin 3) Ω) (f : Fin A → Fin B → Ω) (m n w : ℕ) :
    let ρ := (Polynomial.mapRingHom κ).comp (MvPolynomial.finSuccEquiv Ω 2).toRingHom
    ρ (∑ a, ∑ b, C (f a b) *
      (MvPolynomial.X 0 ^ m * T ^ n * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-n))) =
      κ (seedSum f) • (Polynomial.X ^ m * ρ T ^ n * ρ L ^ (w-n)) := by
  intro ρ
  have h₀ : ρ (MvPolynomial.X 0) = Polynomial.X := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X 0)).map κ) = _
    rw [finSuccEquiv_X_zero,Polynomial.map_X]
  have h₁ (i : Fin 2) : ρ (MvPolynomial.X i.succ) = Polynomial.C (κ (MvPolynomial.X i)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X i.succ)).map κ) = _
    rw [finSuccEquiv_X_succ,Polynomial.map_C]
  have hc (c : Ω) : ρ (C c) = Polynomial.C (κ (C c)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (C c)).map κ) = _
    rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  rw [Polynomial.smul_eq_C_mul]
  simp only [seedSum,map_sum,Finset.sum_mul,map_mul,map_pow,hc,h₀]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,h₁,h₁]
  ring

section
open scoped Polynomial
private theorem quotient_coefficients {K ι : Type*} [Field K] [Fintype ι]
    {M : ι → (Polynomial K)} {q : (Polynomial K)}
    (hi : LinearIndependent K (fun i => Ideal.Quotient.mk (Ideal.span {q}) (M i)))
    (f : ι → K) (hd : q ∣ ∑ i, f i • M i) : ∀ i, f i = 0 := by
  apply Fintype.linearIndependent_iff.mp hi
  have hz : Ideal.Quotient.mkₐ K (Ideal.span {q}) (∑ i, f i • M i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  simpa only [map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hz
end
theorem lift_independent {Ω : Type*} [Field Ω] {L T den : MvPolynomial (Fin 3) Ω}
    {d w j : ℕ} (hl : L ≠ 0) (ht : T ≠ 0)
    (hcop : ∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0)
    (hl4 : degreeOf 0 L ≤ 5) (ht5 : degreeOf 0 T ≤ 6)
    (hu : degreeOf 0 L = 5 ∨ degreeOf 0 T = 6) (hd : w+5 ≤ d)
    (hden : 2 ≤ degreeOf 0 den) :
    ∃ I : Fin (min (2*j) (d+5*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (2*j) (d+5*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0 := by
  classical
  let R := MvPolynomial (Fin 2) Ω
  let K := FractionRing R
  let κ := algebraMap R K
  have inj : Function.Injective κ := IsFractionRing.injective _ _
  let E := MvPolynomial.finSuccEquiv Ω 2
  let ρ := (Polynomial.mapRingHom κ).comp E.toRingHom
  have deg (P : MvPolynomial (Fin 3) Ω) : (ρ P).natDegree = degreeOf 0 P := by
    change ((E P).map κ).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective inj]
    exact MvPolynomial.natDegree_finSuccEquiv P
  have nonzero (P : MvPolynomial (Fin 3) Ω) (hp : P ≠ 0) : ρ P ≠ 0 := by
    intro h
    apply hp
    apply E.injective
    apply Polynomial.map_injective κ inj
    change ρ P = ρ 0
    rw [map_zero,h]
  have hc : IsCoprime (ρ L) (ρ T) := by
    letI : NormalizedGCDMonoid R := Classical.choice inferInstance
    apply coprime_of_common_degree_zero (show E L ≠ 0 from (map_ne_zero_iff _ E.injective).mpr hl)
    intro D hL hT
    have hd (P : MvPolynomial (Fin 3) Ω) (h : D ∣ E P) : E.symm D ∣ P := by
      simpa using map_dvd E.symm h
    have h := hcop _ (hd L hL) (hd T hT)
    rw [← MvPolynomial.natDegree_finSuccEquiv] at h
    exact (congrArg Polynomial.natDegree (E.apply_symm_apply D)).symm.trans h
  obtain ⟨S,hS,hb,hi⟩ :=
    projection_independent (K:=K) (L:=ρ L) (T:=ρ T) (d:=d) (w:=w) (j:=j) (den:=ρ den)
      (nonzero L hl) (nonzero T ht) hc
      (by rw [deg]; exact hl4) (by rw [deg]; exact ht5)
      (by rw [deg,deg]; exact hu) hd (by rw [deg]; exact hden)
  let e := (Finset.equivFinOfCardEq hS).symm
  let I := fun i => (e i).val
  refine ⟨I,fun i => hb _ (e i).property,?_⟩
  intro A B f hf
  have hf' := map_dvd ρ hf
  rw [map_pow,map_sum] at hf'
  have hrel : ρ den ^ j ∣ ∑ i, κ (seedSum (f i)) •
      (Polynomial.X ^ (I i).1 * ρ T ^ (I i).2 * ρ L ^ (w-(I i).2)) := by
    convert hf' using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (image_seedSum κ L T (f i) _ _ _).symm
  have hzero := quotient_coefficients (hi.comp e e.injective) _ hrel
  intro i
  exact seedSum_zero _ (inj ((hzero i).trans (map_zero κ).symm))

end Koala29.Vertical6
end

end

section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open MvPolynomial
open scoped Classical

/-- A rational presentation over the three base coordinates must retain the full
plane width. Cancelling a common divisor cannot decrease that width. -/
private theorem free_core_of_width {k E : Type} [Field k] [Field E]
    (b : Fin 3 → Fin 5) (hb : Function.Injective b) (hzero : b 0 = 0)
    (hskip : ∀ i, b i ≠ 1 ∧ b i ≠ 2)
    (p : MvPolynomial (Fin 5) k →+* E)
    (hbase : ∀ A : MvPolynomial (Fin 3) k, A ≠ 0 → p (rename b A) ≠ 0)
    (hwidth : ∀ Q, degreeOf 2 Q = 0 → Q ≠ 0 → p Q = 0 →
      6 ≤ Q.support.sup (fun m => m 0 + m 1 + m 2))
    {L T : MvPolynomial (Fin 3) k}
    (hL : L ≠ 0)
    (hr : p (rename b L) * p (MvPolynomial.X 1) = p (rename b T))
    (hl : degreeOf 0 L ≤ 5) (ht : degreeOf 0 T ≤ 6) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 5 ∨ degreeOf 0 T = 6) := by
  have missing (A : MvPolynomial (Fin 3) k) (j : Fin 5) (hj : j = 1 ∨ j = 2) :
      degreeOf j (rename b A) = 0 := by
    by_contra hn
    obtain ⟨i,_,hi⟩ := mem_vars_rename b A (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    rcases hj with rfl | rfl
    · exact (hskip i).1 hi
    exact (hskip i).2 hi
  have d₀ (A : MvPolynomial (Fin 3) k) :
      degreeOf 0 (rename b A) = degreeOf 0 A :=
    hzero ▸ degreeOf_rename_of_injective (p:=A) hb 0
  have d₁ (A : MvPolynomial (Fin 3) k) := missing A 1 (Or.inl rfl)
  have d₂ (A : MvPolynomial (Fin 3) k) := missing A 2 (Or.inr rfl)
  have lower (A B : MvPolynomial (Fin 3) k) (ha : A ≠ 0)
      (he : p (rename b A) * p (MvPolynomial.X 1) = p (rename b B)) :
      6 ≤ max (degreeOf 0 A + 1) (degreeOf 0 B) := by
    let U := rename b A * MvPolynomial.X 1
    have hA : rename b A ≠ 0 := (map_ne_zero_iff _ (rename_injective _ hb)).mpr ha
    have degree (j : Fin 5) :
        degreeOf j U = degreeOf j (rename b A) + (if j = 1 then 1 else 0) := by
      unfold U
      rw [degreeOf_mul_eq hA (X_ne_zero _),degreeOf_X]
    have hu₀ : degreeOf 0 U = degreeOf 0 A := by rw [degree,d₀,if_neg (by decide),add_zero]
    have hu₁ : degreeOf 1 U = 1 := by rw [degree,d₁,if_pos rfl,zero_add]
    have hu₂ : degreeOf 2 U = 0 := by rw [degree,d₂,if_neg (by decide)]
    have hn : U - rename b B ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,d₁] at hu₁
      contradiction
    have hfree : degreeOf 2 (U - rename b B) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (degreeOf_sub_le _ _ _).trans (max_le hu₂.le (d₂ B).le)
    have hz : p (U - rename b B) = 0 := by
      change p (rename b A * MvPolynomial.X 1 - rename b B) = 0
      rw [map_sub,map_mul,he,sub_self]
    refine (hwidth _ hfree hn hz).trans (Finset.sup_le ?_)
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hm | hm
    · have h₀ := (monomial_le_degreeOf 0 hm).trans hu₀.le
      have h₁ := (monomial_le_degreeOf 1 hm).trans hu₁.le
      have h₂ := (monomial_le_degreeOf 2 hm).trans hu₂.le
      exact le_max_of_le_left (by omega)
    have h₀ := (monomial_le_degreeOf 0 hm).trans (d₀ B).le
    have h₁ := (monomial_le_degreeOf 1 hm).trans (d₁ B).le
    have h₂ := (monomial_le_degreeOf 2 hm).trans (d₂ B).le
    exact le_max_of_le_right (by omega)
  have hT : T ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hr
    have hu := (mul_eq_zero.mp hr).resolve_left (hbase L hL)
    have hw := lower 1 0 one_ne_zero (by rw [hu,mul_zero,map_zero,map_zero])
    rw [degreeOf_one,degreeOf_zero] at hw
    omega
  refine ⟨hT,?_,?_⟩
  · rintro D ⟨A,rfl⟩ ⟨B,rfl⟩
    have hd := left_ne_zero_of_mul hL
    have ha := right_ne_zero_of_mul hL
    have hb' := right_ne_zero_of_mul hT
    simp only [map_mul,mul_assoc] at hr
    have hw := lower A B ha (mul_left_cancel₀ (hbase D hd) hr)
    rw [degreeOf_mul_eq hd ha] at hl
    rw [degreeOf_mul_eq hd hb'] at ht
    omega
  have hw := lower L T hL hr
  omega
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {P : Ideal R} {F : R} {H : Flow.Raw} {G : Root F}
  [Fact (Irreducible (plane F))] {L T den num : V₃} {d : ℕ}

/-- The two coefficients are coprime in the horizontal variable, and one
of them attains its full degree. Seed-only common factors are allowed. -/
theorem Data.free_core (g : Data F H G (planeA F) (planeB F) L T den num)
    (l : PlaneLaw P F d) (hx : planeX F = 6) (hy : planeY F = 1) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 5 ∨ degreeOf 0 T = 6) := by
  refine free_core_of_width baseSlots base_inj rfl (by decide) (residue F) ?_ ?_
    g.lead ?_ (g.lead_bound 0) (g.top_bound 0)
  · intro A ha
    rw [residue_base]
    exact inject_ne ha
  · intro Q hfree hn hz
    change 6 ≤ planeX Q
    have hf := residue_dvd l.prime l.free (by omega : 0 < planeY F) hfree hz
    exact hx.ge.trans (Flow.width_dvd hf hn)
  · have he : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
      change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
      rw [plane_X]
      rfl
    rw [residue_base,residue_base,he]
    exact g.root
end Iris71.Geo.Radial.Sextic
end
end
end

noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def wideCharge (d w A B a b K₀ k p : ℕ) (s : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), let r := dims d w A B a b K₀ j;
                             ticket (r 0) (r 1+p*r 2) (s j)

theorem Data.slice_prefix {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {den num L T : V₃} {p i τ t c n k K₀ d w A B a b : ℕ} {μ : ℚ}
    {m : ℕ → ℕ} {u s : ℕ → ℚ} {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (hm : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n)
    (hcap : k ≤ K₀) (hd : K₀ ≤ d) (hw : 2*K₀ ≤ w)
    (hfact : ∀ j ≤ k, (j.factorial : Ω) ≠ 0)
    (Q : V →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ K₀)
    (hon : ∀ v, ∃ q, vertical F q = vertical F (Q v) ∧
      ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
    (ha : ∀ j ≤ k, A + a*width d w j (K₀-j) < p)
    (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hμ : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*(dims d w A B a b K₀ j 0)) ≤ u j*m j)
    (hend : ∀ v, (∀ i < k+1, JetVolume7111.Graph.jet den num i (project L T (min w (d+K₀)) (Q v)) = 0) → project L T (min w (d+K₀)) (Q v) = 0)
    (hcut : ∀ j ≤ k, let r := dims d w A B a b K₀ j;
                      JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    let P := (project L T (min w (d+K₀))).comp Q
    (finrank Ω (LinearMap.range P):ℚ) ≤ wideCharge d w A B a b K₀ k p s := by
  let P := (project L T (min w (d+K₀))).comp Q
  have hp (v) : (P v).natDegree ≤ K₀ := (project_degree _ _ _ (Q v)).trans (hk v)
  refine joint_slice_prefix (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp hcap hend (increment a b)
    (ceiling d (min w (d+K₀)) A B a b) (divisor a b) (dims d w A B a b K₀)
    g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz => g.regular _ (reg z hz)) ?_
    hi hprice hμ hm' hu hl hs hcut
  · intro v x l
    simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
      project_bound (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
  · intro j hj x
    have h := size (δ:=K₀-j) ((hj.trans hcap).trans hd) (by omega : 2*j ≤ w) A B a b x
    rw [clearing,add_assoc d j _,Nat.add_sub_of_le (hj.trans hcap)] at h
    exact h
  intro j hj v hjets z hz
  have hk' : degreeOf 2 (Q v) ≤ 0+K₀ := by simpa using hk v
  obtain ⟨M,hM⟩ := g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
    (by simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
  have hscale := project_eq (j:=0) (δ:=K₀) (hq v) hk' g.lead g.root
  simp only [clearing,Nat.add_zero] at hscale
  obtain ⟨q,heq,hwq⟩ := hon v
  rw [←heq] at hscale hM
  exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
    (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
    (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le (hj.trans hcap)).symm.le)
    (le_min (by omega) (by omega) : 2*j ≤ min w (d+K₀)) g.graph hscale


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def cutWeight (q : Tray) (i j k : ℕ) : ℕ :=
  if j ≤ k ∧ q.room i - 2*k + 5 ≤ q.depth i - k then
    min (2*j) (q.depth i - k + 5*(q.room i - 2*k) + 1) * (q.A - q.a*i) * (q.B - q.b*i)
  else 0
def Pivots (L T den : V₃) : Prop :=
  ∀ {d w j : ℕ}, w+5 ≤ d →
    ∃ I : Fin (min (2*j) (d+5*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (2*j) (d+5*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0

variable {q : Tray} {i j k m A B : ℕ} {L T den num : V₃}

def powers (I : Fin m → ℕ × ℕ) (k : ℕ) (z : Fin m) (a : Fin A) (b : Fin B) : Vector5 :=
  Finsupp.equivFunOnFinite.symm ![(I z).1, (I z).2, k, a.val, b.val]

def block (I : Fin m → ℕ × ℕ) (k A B : ℕ) :
    (Fin m → Fin A → Fin B → Ω) →ₗ[Ω] R where
  toFun f := ∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)
  map_add' := by
    intro f g
    simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_monomial]

theorem block_coeff (L T : V₃) (I : Fin m → ℕ × ℕ) (k U : ℕ)
    (f : Fin m → Fin A → Fin B → Ω) :
    (project L T U (block I k A B f)).coeff k =
      ∑ z, ∑ a, ∑ b, C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-2*k-(I z).2)) := by
  change (project L T U (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b))).coeff k = _
  simp only [map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [monomial_project]
  change (Polynomial.C (C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-((I z).2+2*k)))) * Polynomial.X ^ k).coeff k = _
  rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,add_comm (I z).2, ← Nat.sub_sub]

theorem block_mem (I : Fin m → ℕ × ℕ) (k : ℕ)
    (hI : ∀ z, (I z).2 + 2*k + q.y*i ≤ q.capW ∧ (I z).1 + (I z).2 + k + q.x*i ≤ q.capD)
    (f : Fin m → Fin (q.A-q.a*i) → Fin (q.B-q.b*i) → Ω) :
    block I k _ _ f ∈ fringe q i (k+1) := by
  change (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)) ∈ fringe q i (k+1)
  apply Submodule.sum_mem
  intro z _
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  constructor
  · apply mono_bin
    change (I z).1 + (I z).2 + k + q.x*i + 0 ≤ q.capD ∧
      (I z).2+2*k+q.y*i+2*0 ≤ q.capW ∧ a.val + q.a*i < q.A ∧ b.val + q.b*i < q.B
    have := hI z
    omega
  apply (mem_restrictSupport_iff Ω).mpr
  intro e he
  rw [mem_singleton.mp (support_monomial_subset he)]
  exact Nat.lt_succ_self k

theorem project_below {v : R} (hv : v ∈ fringe q i k) (L T : V₃) (U : ℕ) :
    (project L T U v).coeff k = 0 := by
  by_cases h : v = 0
  · rw [h,map_zero,Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((project_degree ..).trans_lt (low_degree h hv))

theorem fringe_mono (q : Tray) (i : ℕ) (h : j ≤ k) : fringe q i j ≤ fringe q i k := by
  intro v hv
  refine ⟨hv.1,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  exact lt_of_lt_of_le ((mem_restrictSupport_iff Ω).mp hv.2 he) h


abbrev divisorLine (den num : V₃) :=
  Polynomial.C den * Polynomial.X - Polynomial.C num

theorem top_divisible {P : Polynomial V₃} (hn : den ≠ 0)
    (hp : P.natDegree ≤ k) (hv : divisorLine den num ^ j ∣ P) :
    den^j ∣ P.coeff k := by
  rcases lt_or_eq_of_le hp with h|h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    exact dvd_zero _
  rw [← h]
  change den^j ∣ P.leadingCoeff
  obtain ⟨Q,rfl⟩ := hv
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
    divisorLine,Polynomial.leadingCoeff_sub_of_degree_lt
      (Polynomial.degree_C_lt_degree_C_mul_X hn),Polynomial.leadingCoeff_C_mul_X]
  exact dvd_mul_right _ _

lemma full_space (v : R) (hv : v ∈ bin q i 0) : v ∈ fringe q i (limit q i+1) := by
  refine ⟨hv,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  have ha := mem_bin.mp hv e he
  change e 2 < limit q i + 1
  unfold limit Tray.depth Tray.room
  unfold allowed at ha
  omega
end Iris71.Geo.Radial.Sextic
end
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω

/-- Only retain pivot blocks through twice the current jet depth plus a fixed allowance.
This bounds the extra degree needed to clear a projected jet. -/
def pivotCap (q : Tray) (i j : ℕ) := min (limit q i) (2*(j-1)+2)
def pivotSize (q : Tray) (i j : ℕ) := min (q.room i) (q.depth i + pivotCap q i j)
structure halfWideRow (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i (pivotCap q i (k+1)) j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i (pivotCap q i (k+1)) j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i (pivotCap q i (k+1)) j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def halfWideRow.pay (r : halfWideRow q i τ t c n p M μ) :=
  wideCharge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b (pivotCap q i (r.k+1)) r.k p r.s


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure halfWidePricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : halfWideRow q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def halfDiscount (q : Tray) (i j : ℕ) : ℕ :=
  ∑ k ∈ range (pivotCap q i j+1), cutWeight q i j k

def halfSaving (q : Tray) (I₀ : ℕ) : ℕ :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q 0), halfDiscount q i (j+1)

variable {q : Tray} {i j k m A B : ℕ} {L T den num : V₃}

theorem halfBlock_exists (hp : Pivots L T den) (q : Tray) (i j k : ℕ) (hj : 0 < j) (hk : k ≤ pivotCap q i j) :
    ∃ V : System, V ≤ fringe q i (k+1) ∧ cutWeight q i j k ≤ finrank Ω V ∧
      (∀ v ∈ V, den^j ∣ (project L T (pivotSize q i j) v).coeff k → v = 0) := by
  by_cases h : j ≤ k ∧ q.room i - 2*k + 5 ≤ q.depth i - k
  · obtain ⟨I,hI,hf⟩ := hp (j:=j) h.2
    let Φ := block I k (q.A-q.a*i) (q.B-q.b*i)
    have hsize : pivotSize q i j = q.room i := by unfold pivotSize; omega
    have elim : ∀ f, den^j ∣ (project L T (pivotSize q i j) (Φ f)).coeff k → f = 0 := by
      intro f hdiv
      rw [hsize,show Φ f = block I k _ _ f from rfl,block_coeff] at hdiv
      funext z a b
      exact hf _ _ f hdiv z a b
    have hinj : Function.Injective Φ := by
      apply (injective_iff_map_eq_zero Φ).mpr
      intro f he
      exact elim f (by rw [he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
    refine ⟨LinearMap.range Φ,?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      apply block_mem
      intro z
      have := hI z
      unfold pivotCap limit Tray.depth Tray.room at *
      omega
    · rw [cutWeight,if_pos h,LinearMap.finrank_range_of_inj hinj]
      rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      exact le_of_eq (by ring)
    · rintro _ ⟨f,rfl⟩ hd
      rw [elim f hd,map_zero]
  refine ⟨⊥,bot_le,by simp [cutWeight,h],?_⟩
  intro v hv _
  simpa only [Submodule.mem_bot] using hv

lemma halfSelected_space_partial (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j)
    (N : ℕ) (hN : N ≤ pivotCap q i j+1) :
    ∃ E : System, E ≤ fringe q i (max j N) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + ∑ k ∈ range N, cutWeight q i j k ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (pivotSize q i j) v → v ∈ fringe q i j) := by
  induction N with
  | zero =>
    refine ⟨fringe q i j, fringe_mono q i (le_max_left ..), le_rfl, ?_, fun v hv _ => hv⟩
    simp
  | succ k ih =>
    obtain ⟨E,hE,hsmall,hsize,hh⟩ := ih (by omega)
    rw [sum_range_succ]
    by_cases h : k < j
    · refine ⟨E, hE.trans (fringe_mono q i (by omega)), hsmall, ?_, hh⟩
      simpa [cutWeight,not_le.mpr h] using hsize
    have hlow : E ≤ fringe q i k := by rwa [max_eq_right (by omega : j ≤ k)] at hE
    obtain ⟨V,hV,hgain,helim⟩ := halfBlock_exists hp q i j k hj (by omega)
    have hEV : E ⊔ V ≤ fringe q i (k+1) :=
      sup_le (hlow.trans (fringe_mono q i (Nat.le_succ k))) hV
    have finE := Submodule.finiteDimensional_of_le hlow
    have finV := Submodule.finiteDimensional_of_le hV
    have hd : E ⊓ V = ⊥ := by
      apply le_bot_iff.mp
      intro v hv
      rw [Submodule.mem_bot]
      exact helim v hv.2 (by rw [project_below (hlow hv.1)];exact dvd_zero _)
    refine ⟨E ⊔ V,hEV.trans (fringe_mono q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
    · have hr := Submodule.finrank_sup_add_finrank_inf_eq E V
      rw [hd,finrank_bot,add_zero] at hr
      omega
    intro v hv hdiv
    have hdeg : degreeOf 2 v ≤ k := (fringe_size (hEV hv)).2
    have ht := top_divisible hn ((project_degree ..).trans hdeg) hdiv
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,Polynomial.coeff_add,project_below (hlow hu),zero_add] at ht
    have hz := helim w hw ht
    rw [hz,add_zero] at hdiv ⊢
    exact hh u hu hdiv

lemma halfSelected_space (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j) :
    ∃ E : System, E ≤ fringe q i (pivotCap q i j+1) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + halfDiscount q i j ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (pivotSize q i j) v → v ∈ fringe q i j) := by
  obtain ⟨E,hE,hsmall,hsize,hh⟩ := halfSelected_space_partial hp hn num q i j hj (pivotCap q i j+1) le_rfl
  refine ⟨E,?_,hsmall,hsize,hh⟩
  by_cases ht : j ≤ pivotCap q i j+1
  · exact hE.trans (fringe_mono q i (by omega))
  have he : pivotCap q i j=limit q i := by unfold pivotCap at *;omega
  rw [he]
  exact fun _ hv => full_space _ (hE hv).1


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {P : Ideal R} {L T den num : V₃} {A B d₀ w₀ d : ℕ} {U : System}

def halfNetStrip (q : Tray) (i j : ℕ) : ℚ := strip q i j - halfDiscount q i j

theorem Data.halfProject_ann (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {q : Tray} {i j : ℕ} {v : R} (hv : v ∈ fringe q i (pivotCap q i j+1)) (hf : F ∣ v) :
    project L T (pivotSize q i j) v = 0 := by
  have hq := fringe_size hv
  have eq := project_eq (j:=0) (δ:=pivotCap q i j) hq.1 (by simpa using hq.2) g.lead g.root
  have hz : vertical F v = 0 := by
    obtain ⟨u,rfl⟩ := hf
    have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    rw [map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
  rw [hz, Polynomial.zero_comp, mul_zero] at eq
  simp only [clearing,Nat.add_zero] at eq
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
    ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)

theorem Data.halfRoom (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i j : ℕ) (hj : 0 < j) :
    let q := tray F A B d₀ w₀
    let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
    ∃ E : System, E ≤ fringe q i (pivotCap q i j+1) ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (pivotSize q i j) v → v ∈ fringe q i j) ∧
      E ⊓ times F V = ⊥ ∧ E ⊔ times F V ≤ bin q i 0 ∧
      (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + halfNetStrip q i j := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  obtain ⟨E,hE,_,hsize,hh⟩ := halfSelected_space hp g.live num q i j hj
  have finE := Submodule.finiteDimensional_of_le hE
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : E ⊔ times F V ≤ bin q i 0 :=
    sup_le (hE.trans inf_le_left) (h₀.trans (le_sup_right.trans_eq (split_jet q i j)))
  have h₇ : E ⊓ times F V = ⊥ := by
    apply le_bot_iff.mp
    intro v hv
    have hF : F ∣ v := by
      obtain ⟨w,_,hw⟩ := hv.2
      exact ⟨w,hw.symm⟩
    have hlow := hh v hv.1 (by rw [g.halfProject_ann law (hE hv.1) hF];exact dvd_zero _)
    exact (le_of_eq (cut_disjoint q i j (bin q i j))) (show v ∈ _ from ⟨hlow,h₀ hv.2⟩)
  refine ⟨E,hE,hh,h₇,h₁,?_⟩
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  have h₈ : finrank Ω V = finrank Ω (bin q (i+1) j) := rank_times hw _
  have hdim : finrank Ω (bin q i 0) + finrank Ω (bin q (i+1) j) + halfDiscount q i j ≤
      finrank Ω ↥(E ⊔ times F V) + finrank Ω (bin q i j) := by omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + halfNetStrip q i j
  unfold halfNetStrip strip
  linarith only [hr]

theorem Data.halfNet_nonneg (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i k : ℕ) :
    0 ≤ halfNetStrip (tray F A B d₀ w₀) i (k+1) := by
  obtain ⟨E,_,_,_,h₁,hr⟩ := g.halfRoom law l hp A B d₀ w₀ i (k+1) (by omega)
  have hf := Submodule.finiteDimensional_of_le h₁
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
  exact nonneg_of_le_add_right (h₂.trans hr)

theorem Data.halfWide_bound (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i k : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i (pivotCap (tray F A B d₀ w₀) i (k+1)+1)) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (∀ v : S, (∀ j < k+1, JetVolume7111.Graph.jet den num j
          (project L T (pivotSize (tray F A B d₀ w₀) i (k+1)) (Q v)) = 0) →
        project L T (pivotSize (tray F A B d₀ w₀) i (k+1)) (Q v) = 0) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      halfNetStrip (tray F A B d₀ w₀) i (k+1) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ (k+1)) (bin q (i+1) (k+1))
  obtain ⟨E,hE,hred,hd,hsub,hr⟩ := g.halfRoom law l hp A B d₀ w₀ i (k+1) (by omega)
  let S := (E ⊔ times F V) ⊓ successive U F i
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have finE := Submodule.finiteDimensional_of_le hE
  have h₁ : (E ⊔ times F V) ⊔ successive U F i ≤ bin q i 0 := sup_le hsub hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (E ⊔ times F V) (successive U F i)
  obtain ⟨Q,hQ⟩ := take_left _ _ S hd inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => hE (hQ v).1)
    (fun v => vertical_sub law (hQ v).2) (by
      intro v hz
      have hdiv := JetVolume7111.Graph.factor (P:=project L T (pivotSize q i (k+1)) (Q v))
        (j:=k+1) g.live g.cop hz
      have hsmall := hred _ (hQ v).1 hdiv
      exact JetVolume7111.Graph.finish_partial_jet
        ((project_degree ..).trans (fringe_size hsmall).2) hz)
  have hdim : finrank Ω ↥(E ⊔ times F V) + finrank Ω (successive U F i) ≤
      finrank Ω (bin q i 0) + finrank Ω S := by
    dsimp only [S]
    omega
  have hc := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hc
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + halfNetStrip q i (k+1) at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      halfNetStrip q i (k+1) + M
  linarith only [hr,hc,h₃]


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

theorem Data.halfWide_step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : halfWideRow (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      halfNetStrip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine g.halfWide_bound law l hp hU i r.k r.pay ?_
  intro S inst hs Q hq hv hdone
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  let q := tray F A B d₀ w₀
  have hlim : r.k ≤ limit q i := le_min r.hd (by have := r.hw; change 2*r.k ≤ q.room i at this;omega)
  have hcap : 2*pivotCap q i (r.k+1) ≤ q.room i := by unfold pivotCap limit; omega
  have hmax : pivotCap q i (r.k+1) ≤ q.depth i := by unfold pivotCap limit; omega
  have hwithin : r.k ≤ pivotCap q i (r.k+1) := by unfold pivotCap; omega
  have hproj := g.slice_prefix law reg tag ht hc r.ht hwithin hmax hcap r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def halfNetUpfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => halfNetStrip q i (j+1))

lemma halfNet_early {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ halfNetStrip q i (j+1)) (h : n < a) :
    strip q i 0 ≤ halfNetUpfront q i a c n := by
  unfold halfNetUpfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => halfNetStrip q i (j+1))
    (fun j _ => hpos j) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma halfNet_late {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ halfNetStrip q i (j+1)) (hc : 0 < c) (h : a ≤ n) :
    halfNetStrip q i (min (limit q i) ((n-a)/c)+1) ≤ halfNetUpfront q i a c n := by
  unfold halfNetUpfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,halfNetStrip,strip_end q i _ le_rfl]
    refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
    exact course_nn (fun j _ => hpos j) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun j _ => hpos j) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def halfNetAmount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  halfNetUpfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.halfWide_level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, halfNetAmount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold halfNetAmount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (halfNet_early (g.halfNet_nonneg law l hp A B d₀ w₀ i) h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.halfWide_step law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact halfNet_late (g.halfNet_nonneg law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma halfNet_amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (hpos : ∀ j, 0 ≤ halfNetStrip q i (j+1))
    (pr : halfWidePricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, halfNetAmount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), halfNetStrip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold halfNetAmount halfNetUpfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => halfNetStrip q i (j+1)) (N:=limit q i)
      (fun j _ => hpos j) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun j _ _ => hpos j)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _


end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma halfNet_charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (hpos : ∀ i j, 0 ≤ halfNetStrip q i (j+1))
    (pr : ∀ i < I₀, halfWidePricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, halfNetAmount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b - (c:ℚ) * halfSaving q I₀ := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => halfNet_amount_sum (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start halfSaving
  simp only [halfNetStrip,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
    sum_add_distrib,mul_assoc,←mul_sum]
  rw [mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]
  apply sub_le_sub_right
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem halfTotal_pivots {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hp : Pivots L T den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * halfSaving (tray F A B d₀ w₀) I₀ := by
  refine le_trans (sum_le_sum ?_) (halfNet_charges_sum (g.halfNet_nonneg law l hp A B d₀ w₀) hpay H₀)
  intro n _
  exact g.halfWide_level law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay

end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem halfTotal_orthogonal {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hx : planeX F = 6) (hy : planeY F = 1) (hden : 2 ≤ degreeOf 0 den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * halfSaving (tray F A B d₀ w₀) I₀ := by
  obtain ⟨htop,hcop,hfull⟩ := g.free_core l hx hy
  have hp : Pivots L T den := by
    intro d w j hd
    exact Koala29.Vertical6.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
      (g.lead_bound 0) (g.top_bound 0) hfull hd hden
  exact halfTotal_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀

end Iris71.Geo.Radial.Sextic
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Sextic.Page
def spurfullWidth (a : Page) (s v u : ℕ) :=
  let x := a.D-s-5*v
  let y := a.W+v-2*s
  let t := a.radius850 s v u
  min (y+(t-u)) (x+2*t)

def spurinitWidth (a : Page) (s v u : ℕ) :=
  min (a.spurfullWidth s v u) (a.W+v-2*s+2)

def spurPivotSurface (a : Page) (s v u : ℕ) :=
  let y := a.spurinitWidth s v u
  {a with D := max (a.D-s-5*v) y + 6*v, W := y+v, τ := 2*a.τ}

def spurPivotRadius (a : Page) (s v u : ℕ) := a.spurfullWidth s v u - a.spurinitWidth s v u

def spurPointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.spurPivotSurface s v u).evalD850 v 0 (a.spurPivotRadius s v u) z
def spurRowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.spurPointD850 s (s+1-b) l z + spurRowT101 a s e h b xs else reject

def spurPackT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.spurRowT101 s t (a.high850 s t) (a.low850 s) w + spurPackT101 a e ds t ws

/-- Diagonal strip audit certificates verified purely by kernel reduction on spurPackT101. -/
inductive spurDiagStamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | spurPackT101 {s e v : ℕ} (ds : ℕ) (xs : List (List (ℕ × ℕ)))
      (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧ a.spurPackT101 e ds s xs ≤ v) :
      spurDiagStamped a s e v
  | append {i j k u v : ℕ} (l : spurDiagStamped a i j u) (r : spurDiagStamped a j k v) :
      spurDiagStamped a i k (u + v)

inductive spurDStamp (a : Page) : ℕ → ℕ → ℕ → Prop where
  | diag {j u v : ℕ} (h : spurDiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      spurDStamp a 0 a.stop v
end Iris71.Geo.Radial.Sextic.Page
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h : ℕ} {q : Tray} {μ : ℚ}

structure SpurTable (q : Tray) (i τ c cut p M R₀ : ℕ) (μ : ℚ) (b : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ b j m
  price : ∀ j k m : ℕ, j ≤ k → k ≤ limit q i → c*(k-j) < τ*(m+1) →
    let r := q.sizes i (pivotCap q i (k+1)) j
    r 1 < p ∧ PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m < R₀ then b j m else 0)
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def spurCovers (q : Tray) (lo hi τ₀ c₀ cut p M h i j m v : ℕ) : Prop :=
  ∃ i₀ j₀ m₀ δ l u K : ℕ, i₀ ≤ i ∧ j₀ ≤ j ∧ m₀ ≤ m ∧
    (j+2*shift τ₀ c₀ m+2 ≤ δ ∨ limit q i₀-j₀ ≤ δ) ∧
    let d := jetCap q i₀ j₀ δ
    let e := tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
    Stamp d e (cut+m₀+1) M p h l u K ∧ units d e l ≤ v

theorem spurOfCells (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hc₀ : 0 < c₀) (hc : 0 < c) (ht : τ*c₀ ≤ τ₀*c)
    (hm : 0 ≤ μ) (hr : μ ≤ rate p h) (b : ℕ → ℕ → ℕ)
    (hcell : ∀ j ≤ limit q i, ∀ m, spurCovers q lo hi τ₀ c₀ cut p M h i j m
      (if m < R₀ then b j m else 0)) :
    SpurTable q i τ c cut p (p*M) R₀ μ (fun j m => quoteUnits p (b j m)) := by
  refine ⟨fun _ _ _ _ => by unfold quoteUnits;positivity,?_⟩
  intro j k m hj hk hcost
  obtain ⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩ := hcell j (hj.trans hk) m
  have hs : pivotCap q i (k+1)-j ≤ δ := by
    rcases hδ with hδ|hδ
    · have := shift_le ht hc hc₀ hcost
      unfold pivotCap; omega
    · have hd : q.depth i ≤ q.depth i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
      have hw : q.room i ≤ q.room i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
      have hx : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
      unfold pivotCap; omega
  obtain ⟨hA,hD,hE⟩ := sizes_le hl hu ha ha' hb hi₀ hj₀ (show pivotCap q i (k+1) ≤ limit q i by apply min_le_left) hs
  refine ⟨hA,?_⟩
  obtain ⟨u',s',hu',hl',ha'',hc',hpay⟩ :=
    a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
  refine ⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hv
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
    (by norm_num : (0:ℚ) ≤ 1024^2)
  by_cases hh : m < R₀
  · simpa [hh,quoteUnits] using h₂
  simpa [hh] using h₂

end Iris71.Geo.Radial.Sextic
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j m n z r δ s e x h l b u v k : ℕ}
variable {I₀ : ℕ}
def spurPaysAt (a : Page) (q : Tray) (i j n v : ℕ) :=
  spurCovers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

def spurPaid (a : Page) (q : Tray) (i j m v : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∑ k ∈ range a.length, b k) ≤ v ∧
    ∀ k, m ≤ k → a.spurPaysAt q i j k (if k < a.length then b k else 0)

theorem spurPaysAt.mono (h : a.spurPaysAt q i j n u) (hu : u ≤ v) : a.spurPaysAt q i j n v := by
  obtain ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩ := h
  exact ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem spurPaid.extend (h : a.spurPaid q i j (m+a.step) v) (hm : m+a.step ≤ a.length)
    (hs : ∀ k, m ≤ k → k < m+a.step → a.spurPaysAt q i j k u) :
    a.spurPaid q i j m (a.step*u+v) := by
  obtain ⟨b,hb,hd⟩ := h
  let r := fun k => if k ∈ Ico m (m+a.step) then u else 0
  refine ⟨fun k => r k+b k,?_,?_⟩
  · rw [sum_add_distrib]
    refine Nat.add_le_add ?_ hb
    unfold r
    rw [← sum_filter]
    have hx : (range a.length).filter (fun k => k ∈ Ico m (m+a.step)) = Ico m (m+a.step) := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
  intro k hk
  by_cases h : k < m+a.step
  · rw [ite_eq_left (h.trans_le hm)]
    apply (hs k hk h).mono
    dsimp only [r]
    rw [ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
    omega
  refine (hd k (by omega)).mono ?_
  split
  · exact Nat.le_add_left _ _
  · exact le_rfl

def spurLeast (a : Page) (q : Tray) (i j : ℕ) :=
  sInf {v | a.spurPaid q i j 0 v ∨ reject ≤ v}

theorem spurLeast_paid (h : a.spurLeast q i j < reject) : a.spurPaid q i j 0 (a.spurLeast q i j) := by
  have hne : {v | a.spurPaid q i j 0 v ∨ reject ≤ v}.Nonempty := ⟨reject,Or.inr le_rfl⟩
  exact (show a.spurPaid q i j 0 (a.spurLeast q i j) ∨ reject ≤ a.spurLeast q i j from
    Nat.sInf_mem hne).resolve_right h.not_ge

def spurLine (a : Page) (q : Tray) (i : ℕ) := ∑ y ∈ range (a.cap i+1), a.spurLeast q i y

def spurAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.spurLine q x ≤ v

theorem spurAudit.afford (h : a.spurAudit 0 a.stop v) (hv : v < reject)
    (hq : a.Matches q) (hi : I₀ ≤ a.stop) :
    ∃ b : ℕ → ℕ → ℕ → ℕ, sumUnits q I₀ a.length b ≤ v ∧
      ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, a.spurPaysAt q i j m (if m < a.length then b i j m else 0) := by
  have hh : ∑ x ∈ range I₀, a.spurLine q x ≤ v := by
    refine le_trans ?_ (h.2 q hq)
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
  have paid (i : ℕ) (hi : i < I₀) (j : ℕ) (hj : j ≤ limit q i) :
      a.spurPaid q i j 0 (a.spurLeast q i j) := by
    rw [hq.max] at hj
    have hx : a.spurLine q i ≤ ∑ x ∈ range I₀, a.spurLine q x :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    have hy : a.spurLeast q i j ≤ a.spurLine q i :=
      single_le_sum (f:=a.spurLeast q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact spurLeast_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
  unfold spurPaid at paid
  choose! b hb hc using paid
  refine ⟨b,?_,fun i hi j hj m => hc i hi j hj m (Nat.zero_le _)⟩
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  unfold spurLine
  rw [← hq.max]
  exact sum_le_sum fun j hj => hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem spurdoubleShift (t c m : ℕ) (hc : 0 < c) :
    2*shift t c m ≤ shift (2*t) c m := by
  unfold shift
  apply (Nat.le_div_iff_mul_le hc).mpr
  rw [Nat.mul_assoc,Nat.mul_assoc 2 t]
  have h := Nat.div_mul_le_self (t*(m+1)-1) c
  omega

theorem spurPivotSlot_paid (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (hm : m ≤ n) (hc : 0 < a.c)
    (hd' : shift (2*a.τ) a.c n ≤ δ ∨ a.spurPivotRadius s v u ≤ δ)
    (ht : (a.spurPivotSurface s v u).slot v 0 m δ l < reject) :
    a.spurPaysAt q i j n ((a.spurPivotSurface s v u).slot v 0 m δ l) := by
  let b := a.spurPivotSurface s v u
  let t := a.spurPivotRadius s v u
  let y := a.spurinitWidth s v u
  let x := max (a.D-s-5*v) y
  let g := y+δ
  let D := x+5*g
  let E := a.B+a.hi*(g-v)-a.lo*(v-g)
  have heq : b.slot v 0 m δ l =
      if b.stampTest D E (a.cut+m+1) l then units D E l else reject := by
    have hx : b.D-6*v-0=x := by unfold b spurPivotSurface x y;dsimp only;omega
    have hy : b.W-v-2*0=y := by unfold b spurPivotSurface y;dsimp only;omega
    rw [slot,hx,hy]
    rw [show min (y+(δ-0)) (x+2*δ) = g by unfold x g;omega]
    rfl
  change b.slot v 0 m δ l < reject at ht
  change a.spurPaysAt q i j n (b.slot v 0 m δ l)
  rw [heq] at ht ⊢
  have good : b.stampTest D E (a.cut+m+1) l = true := by
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  rw [ite_eq_left good]
  obtain ⟨Q,K,cert⟩ := stamp_ok (Nat.succ_pos _) good
  let r := j+2*shift a.τ a.c n+2
  refine ⟨i,j,m,r,l,Q,K,le_rfl,le_rfl,hm,Or.inl le_rfl,?_⟩
  have hh : reach q i j r + v ≤ g+i := by
    have hδ := spurdoubleShift a.τ a.c n hc
    have hp : min (a.spurfullWidth s v u) (a.W+v-2*s+(2*shift a.τ a.c n+2)) ≤ g := by
      unfold g y spurinitWidth
      unfold spurPivotRadius spurinitWidth at hd'
      omega
    apply le_trans _ (Nat.add_le_add_right hp _)
    unfold reach width
    rw [h.max]
    simp only [Tray.room,Tray.depth,h.six,h.linear,h.total,h.room,one_mul]
    have hsmall : min (a.cap i-j) r ≤ a.radius850 s v u :=
      (min_le_left _ _).trans (cap_diag850 hs hi hj)
    have hcut : min (a.cap i-j) r ≤ j+2*shift a.τ a.c n+2 :=
      min_le_right _ _
    unfold spurfullWidth
    dsimp only
    generalize min (a.cap i-j) r = e at hsmall hcut ⊢
    generalize a.radius850 s v u = f at hsmall ⊢
    generalize 2*shift a.τ a.c n = d at hcut ⊢
    clear * - hj0 hs hi hj hsmall hcut
    omega
  have hd : jetCap q i j r ≤ D := by
    unfold jetCap D x
    simp only [Tray.depth,h.six,h.total]
    omega
  have he : tagCap q.B a.lo a.hi i (reach q i j r) ≤ E := by
    rw [tagCap,h.tags]
    unfold E
    have h₁ := Nat.mul_le_mul_left a.hi (show reach q i j r-i ≤ g-v by omega)
    have h₂ := Nat.mul_le_mul_left a.lo (show v-g ≤ i-reach q i j r by omega)
    omega
  exact shrink850 hd he cert

theorem spurPivotScan_paid (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : (a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) f m z prior < reject) :
    a.spurPaid q i j m ((a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scanD850] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let b := a.spurPivotSurface s v u
    let t := a.spurPivotRadius s v u
    let δ := min t ((2*a.τ*(m+a.step)-1)/a.c)
    rw [scanD850] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := spurPivotSlot_paid h hj0 hs hi hj hk hc (Or.inr le_rfl) ht
      have he : b.slot v 0 m t 0 = 0 := by
        change b.slot v 0 m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      change a.spurPaysAt q i j k (b.slot v 0 m t 0) at hy
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      change a.step*b.slot v 0 m δ (z%2048) +
        b.scanD850 v 0 t f (m+a.step) (advance z prior) (z%2048) < reject at ht
      have ht₀ : b.slot v 0 m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine spurPaid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine spurPivotSlot_paid h hj0 hs hi hj hk hc ?_ ht₀
      have hh : shift (2*a.τ) a.c k ≤ (2*a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left (2*a.τ) hk') _)
      change shift (2*a.τ) a.c k ≤ δ ∨ t ≤ δ
      omega

theorem spurLeastD850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c) (z : ℕ) :
    a.spurLeast q i j ≤ a.spurPointD850 s v u z := by
  rw [spurPointD850, evalD850_eq (a.spurPivotSurface s v u) (show 0 < (a.spurPivotSurface s v u).c from hc)]
  apply Nat.sInf_le
  by_cases hn : (a.spurPivotSurface s v u).scanD850 v 0 (a.spurPivotRadius s v u) 144 0 z 0 < reject
  · exact Or.inl (spurPivotScan_paid h hj0 hs hi hj ha hc 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

def spurLineD850 (a : Page) (q : Tray) (s : ℕ) :=
  ∑ j ∈ Ico (a.low850 s) (a.high850 s (s+1)), a.spurLeast q (s-j) j

theorem spurReindex850 (a : Page) (q : Tray)
    (ht : a.stop ≤ min (a.D/6) a.W + 1) :
    ∑ i ∈ Ico 0 a.stop, a.spurLine q i = ∑ s ∈ Ico 0 a.maxD850, a.spurLineD850 q s := by
  unfold spurLine spurLineD850
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ),Finset.sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩) (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,high850] at hp
    simp only [Nat.sub_add_cancel (show j ≤ s by omega)]
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]

def spurDiagAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.spurLineD850 q x ≤ v

theorem spurDiagAudit.append (h : a.spurDiagAudit i j u) (h' : a.spurDiagAudit j k v) :
    a.spurDiagAudit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem spurDiagAudit.done (h : a.spurDiagAudit 0 j u)
    (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
    a.spurAudit 0 a.stop v := by
  refine ⟨Nat.zero_le _,fun q hm => ?_⟩
  rw [spurReindex850 a q ok.1,← ok.2.1]
  exact (h.2 q hm).trans ok.2.2

theorem spurRowT101_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ e) (w : List (ℕ × ℕ))
    (hr : a.spurRowT101 s e (a.high850 s e) l w < reject) :
    ∑ x ∈ Ico s e, ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.spurLeast q (x-j) j ≤
      a.spurRowT101 s e (a.high850 s e) l w := by
  induction w generalizing l with
  | nil =>
    rw [spurRowT101] at hr
    split at hr
    · have he : ∀ x ∈ Ico s e, a.high850 x (x+1) ≤ max l (a.low850 x) := by
        intro x hx
        rw [mem_Ico] at hx
        unfold high850 at *
        omega
      rw [sum_eq_zero (fun x hx => by rw [Ico_eq_empty_of_le (he x hx),sum_empty])]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons w ws ih =>
    rcases w with ⟨b,z⟩
    rw [spurRowT101] at hr ⊢
    have hb : l ≤ b := by
      by_contra hb
      rw [if_neg hb] at hr
      exact (lt_irrefl _) hr
    rw [if_pos hb] at hr ⊢
    have htail := ih ((Nat.le_add_left _ _).trans_lt hr)
    refine le_trans ?_ (Nat.add_le_add le_rfl htail)
    rw [weight_eq101 hs hb, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [mem_Ico] at hx
    let lns := max l (a.low850 x)
    let hnx := a.high850 x (x+1)
    let yn := max b (a.low850 x)
    change ∑ j ∈ Ico lns hnx, a.spurLeast q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.spurPointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact spurLeastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn hnx high850;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

theorem spurGatherT101 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      a.spurRowT101 s e (a.high850 s e) (a.low850 s) w ≤ v) : a.spurDiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  refine ⟨hs.le,fun q hm => le_trans ?_ hw⟩
  refine le_trans ?_ (spurRowT101_ok hm ha hc hs.le w (hw.trans_lt hv))
  apply sum_le_sum
  intro x hx
  rw [mem_Ico] at hx
  have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
  rw [max_eq_right he]
  exact le_rfl

theorem spurPackT101_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.spurPackT101 e ds s xs ≤ v) : a.spurDiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [spurPackT101] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [spurPackT101] at hw
    let t := min (s+ds) e
    let b := a.spurRowT101 s t (a.high850 s t) (a.low850 s) w
    let u := a.spurPackT101 e ds t ws
    change b+u ≤ v at hw
    have hb : a.spurDiagAudit s t b :=
      spurGatherT101 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.spurDiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

theorem spurDiagStamped.audit (h : a.spurDiagStamped s e v) : a.spurDiagAudit s e v := by
  induction h with
  | spurPackT101 ds xs cert => exact spurPackT101_ok ds xs cert
  | append _ _ hl hr => exact hl.append hr

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
variable {a : Page} {i j v : ℕ}
theorem spurDStamp.audit (h : a.spurDStamp i j v) : a.spurAudit i j v := by
  cases h with
  | diag hd ok => exact hd.audit.done ok
end Iris71.Geo.Radial.Sextic.Page
end
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Finset
open Iris71.Geo.Radial.Quintic (blocks blocks_eq)

namespace SpurCost
open Finset
open Iris71.Geo.Radial.Quintic (blocks blocks_eq)

def quad (a b n : ℕ) :=
  n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))

theorem quad_eq (a b n : ℕ) :
    quad a b n = 6*∑ k ∈ range n, (a+b*k)*(a+b*k+1) := by
  induction n with
  | zero => simp [quad,mul_assoc]
  | succ n ih =>
    rw [sum_range_succ,mul_add,← ih]
    cases n with
    | zero => simp [quad,mul_assoc]
    | succ n =>
      unfold quad
      rw [show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
        show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
      ring

theorem sum_min (k v : ℕ) :
    2*(∑ j ∈ range k, min (j+1) v) + (k-v)*((k-v)+1) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add]
    by_cases hv : k < v
    · rw [min_eq_left (by omega : k+1≤v),show k+1-v=0 by omega]
      rw [show k-v=0 by omega] at ih
      nlinarith
    · rw [min_eq_right (by omega : v≤k+1),show k+1-v=k-v+1 by omega]
      have hm : k-v+v=k := by omega
      nlinarith

def unit (d w j k : ℕ) : ℕ :=
  if j ≤ k ∧ w - 2*k + 5 ≤ d - k then min (2*j) (d - k + 5*(w - 2*k) + 1) else 0

theorem one (d w L k : ℕ) (hl : k≤L) (hd : k≤d) (hw : 2*k≤w)
    (ha : w+5-d ≤ k) :
    2*(k*(k+1)) ≤ 2*(∑ j ∈ range L, unit d w (j+1) k) +
      2*((7*k-(d+5*w+1)/2)*((7*k-(d+5*w+1)/2)+1)) := by
  let v := (d-k+5*(w-2*k)+1)/2
  have h : 2 * (∑ j ∈ range k, min (j+1) v) ≤ ∑ j ∈ range L, unit d w (j+1) k := by
    rw [mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    unfold unit v
    rw [if_pos (by omega)]
    omega
  have ht := show k-v ≤ 7*k-(d+5*w+1)/2 by unfold v;omega
  have he := Nat.mul_le_mul ht (Nat.add_le_add_right ht 1)
  have h₁ := sum_min k v
  omega

def lower (d w : ℕ) : ℕ :=
  let a := w+5-d
  let T := (d+5*w+1)/2
  let b := max a (T/7+1)
  let U := min d (w/2)+1
  quad a 1 (U-a) - quad (7*b-T) 7 (U-b)

theorem lower_le (d w L : ℕ) (hl : min d (w/2) ≤ L) :
    lower d w ≤ 6*(∑ k ∈ range (min d (w/2)+1), ∑ j ∈ range L, unit d w (j+1) k) := by
  let a := w+5-d
  let T := (d+5*w+1)/2
  let b := max a (T/7+1)
  let U := min d (w/2)+1
  let g (k : ℕ) := ∑ j ∈ range L, unit d w (j+1) k
  have hq : quad a 1 (U-a) = 6*(∑ k ∈ Ico a U, k*(k+1)) := by
    simp [quad_eq,sum_Ico_eq_sum_range]
  have hb : quad (7*b-T) 7 (U-b) = 6*(∑ k ∈ Ico a U, (7*k-T)*((7*k-T)+1)) := by
    have he : ∑ k ∈ Ico b U, (7*k-T)*((7*k-T)+1) =
        ∑ k ∈ Ico a U, (7*k-T)*((7*k-T)+1) := by
      apply sum_subset
      · intro k hk
        simp only [mem_Ico] at *
        unfold b at *
        omega
      · intro k hk hn
        have h : 7*k-T=0 := by
          simp only [mem_Ico] at hk hn
          unfold b at hn
          omega
        rw [h,zero_mul]
    rw [← he,quad_eq,sum_Ico_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [show 7*(b+k)-T = 7*b-T + 7*k by unfold b; omega]
  have hSum : 2*(∑ k ∈ Ico a U, k*(k+1)) ≤ 2*(∑ k ∈ Ico a U, g k)
      + 2*(∑ k ∈ Ico a U, (7*k-T)*((7*k-T)+1)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    unfold U at hk
    exact one d w L k (by omega) (by omega) (by omega) hk.1
  have ht : ∑ k ∈ Ico a U, g k ≤ ∑ k ∈ range U, g k := by
    apply sum_le_sum_of_subset
    exact fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  change quad a 1 (U-a) - quad (7*b-T) 7 (U-b) ≤ 6*(∑ k ∈ range U, g k)
  rw [hq,hb]
  omega

def retained (d w : ℕ) :=
  lower d w - (quad 0 1 (min d (w/2)+1-0)+3)/4

def earn (d w j k : ℕ) :=
  if k ≤ 2*j+2 then unit d w (j+1) k else 0

theorem earn_le (d w L k : ℕ) :
    24 * (∑ j ∈ range L, unit d w (j+1) k) ≤
      24 * (∑ j ∈ range L, earn d w j k) + 6*((k-0)*(k-0+1)) := by
  let t := (k-1)/2
  have hp : (∑ j ∈ range L, unit d w (j+1) k) ≤
      (∑ j ∈ range L, earn d w j k) + 2 * (∑ j ∈ range t, (j+1)) := by
    have hb : (∑ j ∈ range L, if j < t then j+1 else 0) ≤ ∑ j ∈ range t, (j+1) := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset; intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hb) _)
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold earn
    split
    · omega
    next h =>
      rw [if_pos (show j < t by unfold t; omega)]
      unfold unit
      split <;> omega
  have hs : 2 * (∑ j ∈ range t, (j+1)) = t*(t+1) := by
    have hh := sum_min t t
    rw [show (∑ j ∈ range t, min (j+1) t) = ∑ j ∈ range t, (j+1) from
      by apply sum_congr rfl; intro j hj; exact min_eq_left (mem_range.mp hj)] at hh
    simpa using hh
  by_cases hh : k ≤ 1
  · have ht : t = 0 := by unfold t;omega
    rw [ht] at hp
    simp only [range_zero,sum_empty,mul_zero,add_zero] at hp
    omega
  have hr : (2*t)*(2*(t+1)) ≤ (k-0)*(k-0+1) :=
    Nat.mul_le_mul (by unfold t;omega) (by unfold t;omega)
  rw [show 2*t*(2*(t+1)) = 4*(t*(t+1)) by ring] at hr
  omega

theorem retained_le (d w L : ℕ) (hL : min d (w/2) ≤ L) :
    retained d w ≤ 6*(∑ k ∈ range (min d (w/2)+1), ∑ j ∈ range L, earn d w j k) := by
  let U := min d (w/2)+1
  have ht : 6 * (∑ k ∈ range U, (k-0)*(k-0+1)) = quad 0 1 (U-0) := by
    rw [quad_eq]
    congr 1
    have hf : (∑ k ∈ range U, (k-0)*(k-0+1)) = ∑ k ∈ Ico 0 U, (k-0)*(k-0+1) := by
      symm
      apply sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      intro k hk hn
      simp only [mem_range,mem_Ico] at hk hn
      rw [show k-0 = 0 by omega,zero_mul]
    rw [hf,sum_Ico_eq_sum_range]
    simp
  have hm := sum_le_sum (s:=range U) (fun k _ => earn_le d w L k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ht] at hm
  have hl := lower_le d w L hL
  unfold retained
  unfold U at hm
  omega

theorem earnings (q : Tray) (i j : ℕ) :
    halfDiscount q i (j+1) = ∑ k ∈ range (limit q i+1),
      earn (q.depth i) (q.room i) j k * (q.A-q.a*i) * (q.B-q.b*i) := by
  unfold halfDiscount
  have he : pivotCap q i (j+1) = min (limit q i) (2*j+2) := by simp [pivotCap]
  rw [he]
  let f := fun k => earn (q.depth i) (q.room i) j k * (q.A-q.a*i) * (q.B-q.b*i)
  trans ∑ k ∈ range (min (limit q i) (2*j+2)+1), f k
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold f earn
    rw [if_pos (by omega)]
    unfold unit cutWeight
    split <;> simp
  apply sum_subset (range_mono (by omega))
  intro k hk hn
  simp only [mem_range] at hk hn
  simp [f,earn,show ¬ k ≤ 2*j+2 by omega]

theorem lower_discount (q : Tray) (i : ℕ) :
    retained (q.depth i) (q.room i) * (q.A-q.a*i) * (q.B-q.b*i) ≤
      6 * (∑ j ∈ range (limit q 0), halfDiscount q i (j+1)) := by
  have hL : min (q.depth i) (q.room i/2) ≤ limit q 0 := by
    unfold limit Tray.depth Tray.room
    omega
  have h := retained_le (q.depth i) (q.room i) (limit q 0) hL
  simp_rw [earnings,← Finset.sum_mul]
  rw [Finset.sum_comm,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

end SpurCost

namespace SpurCost

def tally (D W A B a b n : ℕ) : ℕ :=
  blocks (fun i => retained (D-6*i) (W-i) * (A-a*i) * (B-b*i)) n

theorem tally_le {D W A B a b ahi bhi n : ℕ} (ha : a ≤ ahi) (hb : b ≤ bhi) (hb₀ : 0 < b) :
    tally D W A B ahi bhi n ≤
      6 * halfSaving ⟨6,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)) := by
  let f (i : ℕ) := retained (D-6*i) (W-i) * (A-ahi*i) * (B-bhi*i)
  have he : ∑ i ∈ range (min n ((B-1)/b+1)), f i = ∑ i ∈ range n, f i := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro i hi hno
    simp only [mem_range] at hi hno
    have hlt : B-1 < i*b := (Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
    have := Nat.mul_le_mul_right i hb
    rw [mul_comm i b] at hlt
    simp only [f, show B-bhi*i=0 by omega, mul_zero]
  rw [tally,blocks_eq,← he,halfSaving,mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (lower_discount ⟨6,1,a,b,A,B,D,W⟩ i)
  simp only [f,Tray.depth,Tray.room,one_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)

end SpurCost

end Iris71.Geo.Radial.Sextic
end

section
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j k τ t c cut p M m n R₀ d e : ℕ} {μ : ℚ} {q : Tray}


theorem SpurTable.wide {b : ℕ → ℕ → ℚ} (tab : SpurTable q i τ c cut p7000 M R₀ μ b)
    (hc : 0 < c) (hu : 0 < τ) (hw : q.capW < p7000) (t : ℕ) :
    halfWidePricing q i τ t c cut p7000 M R₀ μ b := by
  refine ⟨tab.nonneg,?_⟩
  intro n hn
  let k := min (limit q i) ((n-start i τ t cut)/c)
  let m := fun j => (n-(start i τ t cut+c*j))/τ
  have hk : k ≤ limit q i := min_le_left _ _
  have hh (j : ℕ) (hj : j ≤ k) := pricing_time (q:=q) hc hu hn hj
  have hp (j : ℕ) (hj : j ≤ k) := tab.price j k (m j) hj hk (hh j hj).2.2.1
  have hprice (j : ℕ) (hj : j ≤ k) := (hp j hj).2
  unfold PriceAt at hprice
  choose! u s hs using hprice
  have hkd : k ≤ q.depth i := hk.trans (min_le_left _ _)
  have hkw : 2*k ≤ q.room i := by unfold limit at hk;omega
  let row : halfWideRow q i τ t c (n+1) p7000 M μ :=
    ⟨k,fun j => cut+m j+1,u,s,hkd,hkw,fun j hj => factorial_ne
      (by unfold Tray.room at hkw;omega),fun j hj => (hh j hj).2.2.2,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨row,rfl,?_⟩
  unfold halfWideRow.pay wideCharge residual
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun j hj _ => course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (hs j hj').2.2.2.2.trans ?_
  have hn' := tab.nonneg j (hj'.trans hk)
  split
  next h => exact course_le hn' h (hh j hj').1 (hh j hj').2.1
  exact course_nn hn' _ _ _
end Iris71.Geo.Radial.Sextic
end
end

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ t c d₀ w₀ cut R₀ I₀ M : ℕ} {μ : ℚ}

/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Γ, WOrd (jetWeights τ t c) (point g s z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥) (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i)) (H₀ : ℕ)
    (hsurplus : bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ)*halfSaving (tray F A B d₀ w₀) I₀ < ∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) :
    Γ.card < M + 5000*p7000*planeB F := by
  obtain ⟨G,law,Hg⟩ := hor
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let ok (z : K) := Smooth F (jetH H) (botH H) (point g s z)
  let good := Γ.filter ok
  let bad := Γ.filter fun z => ¬ok z
  have hbad' := sextic_nonsmooth_price hprice hμ hr (show bad ⊆ Γ from filter_subset _ _) l graph
    law light (fun z hz => on₀ z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2) hx hy ha ha' hb
  have hbad : bad.card ≤ 5000*p7000*planeB F := by exact_mod_cast hbad'
  have hcount : good.card + bad.card = Γ.card := card_filter_add_card_filter_not ok
  by_contra! hh
  obtain ⟨Δ,hsub,hcard⟩ := exists_subset_card_eq (show M ≤ good.card by omega)
  have hΓ : Δ ⊆ Γ := hsub.trans (filter_subset _ _)
  have hok (z : K) (hz : z ∈ Δ) : Smooth F (jetH H) (botH H) (point g s z) :=
    (mem_filter.mp (hsub hz)).2
  apply hsurplus.not_ge
  obtain ⟨L,T,den,num,gdata,hden⟩ := Hg
  exact halfTotal_orthogonal (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l gdata hx hy hden
    (fun z hz => (hok z hz).1) (fun z hz => (hok z hz).2) hc₀ ht hc (fun z _ => seeds_eq g s z)
    (fun z _ => rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
    (fun n v hv z hz => hon n v hv z (hΓ hz)) hend b (by rw [hcard];exact hpay) H₀
end Iris71.Geo.Radial.Sextic.Wide
end
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Iris71.Geo.Radial.Quintic (drift depthTail blocks_eq)
section
namespace Iris71.Geo.Radial.Sextic.Wide
variable {q : Tray} {τ t c cut p I₀ R₀ : ℕ}
lemma surplus {R : ℤ} {b : ℕ → ℕ → ℕ → ℕ}
    (h : 36 * (spending q τ t c cut p I₀ R₀ b:ℤ) <
      6*1024^2*R + 36*6*1024^2*c*halfSaving q I₀) :
    36 * (bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) -
      (c:ℚ)*halfSaving q I₀) < (R:ℚ) := by
  have hh : 36 * (spending q τ t c cut p I₀ R₀ b:ℚ) <
      6*1024^2*(R:ℚ) + 36*6*1024^2*c*halfSaving q I₀ := by exact_mod_cast h
  rw [spending_eq] at hh
  linarith only [hh]
end Iris71.Geo.Radial.Sextic.Wide
end
-- Uniform estimates for the first price band
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Wide
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed

structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 6*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 5000*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, spurCovers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * principal S q.capD q.capW J (q.A-1) (q.B-1) h + 36*6*1024^2*c*halfSaving q I₀

variable {a : Page} {q : Tray} {h J S τ c fee I₀ v : ℕ}
theorem fromAudit (ok : a.spurAudit 0 a.stop v) (hv : v < Page.reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ c c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h + 36*6*1024^2*c*halfSaving q I₀) :
    ∃ b, Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ c c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ c c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Sextic.Wide
end
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Wide
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ
  rebate : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47236+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*gross r.x r.J r.A r.p.B h + 36*6*1024^2*z*r.rebate -
    36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 6*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47236+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+5000*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo 1026 : ℕ) ∧ 0 < r.margin r.p.top ∧ 1026 < r.p.top ∧
  r.save = 0
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.spurAudit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready
  paid : 6*r.rebate ≤ SpurCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin gross Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : 1026 ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop,_⟩ := ok.ready
  have hl : ((max r.lo 1026 : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo 1026 : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo 1026 : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo 1026 : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Sextic.Wide
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Wide.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : 1026 ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Sextic.Wide.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Wide.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h + 36*6*1024^2*r.breadth h*halfSaving (r.panel a b) (r.rail b) := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    have h₅ : 0 ≤ (r.p.c:ℤ)+3*((h:ℤ)-r.lo) := by omega
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  have hb : 0 < b := lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
  have hsav : 6*r.rebate ≤ 6*halfSaving (r.panel a b) (r.rail b) :=
    ok.paid.trans (SpurCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
  have hsav' : (r.rebate:ℤ) ≤ halfSaving (r.panel a b) (r.rail b) := by omega
  have hsav'' := mul_le_mul_of_nonneg_left hsav' (show (0:ℤ) ≤ r.breadth h by omega)
  have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
  rw [h₂] at hsav'' ⊢
  linarith only [hh,hx,hs,hsav'']

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact fromAudit ok.audit hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Sextic.Wide.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Sextic.Wide.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'


def Lane (l t s k : ℕ) : Prop :=
  Row l t s k 760 1 900 1 24 ∧ Row l t s k 810 901 3000 1 24 ∧
  Row l t s k 860 3001 6000 1 24 ∧ Row l t s k 930 6001 11000 1 24

theorem Lane.find (u : Lane l t s k) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 24) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=Sextic.Catalog.charge a ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold Sextic.Catalog.charge
  split_ifs with r n q
  · exact u.1 a b ha r hb hb'
  · exact u.2.1 a b (by omega) n hb hb'
  · exact u.2.2.1 a b (by omega) q hb hb'
  · exact u.2.2.2 a b (by omega) ha' hb hb'

end Iris71.Geo.Radial.Sextic.Wide.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 6*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * (bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b - (c:ℚ)*halfSaving (tray F A B d₀ w₀) I₀) <
      (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 5000*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound hor l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
    (bundle g s U₀ A B d₀ w₀ τ c c) (fun _ => bundle_box_six F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Sextic.Wide
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (spurOfCells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).wide hc hτ rc.char c
end Iris71.Geo.Radial.Sextic.Wide
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (hor : Orthogonal F H) (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'

end Iris71.Geo.Radial.Sextic.Wide
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (hor : Orthogonal F H) (u : Lane 1026 1042 667 0)
    (hl : 1026 ≤ h) (hu : h ≤ 1042) (low : 667 ≤ m) (hm' : m ≤ h)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 24) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < Sextic.Catalog.charge (planeA F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,hl,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.breadth Book.tangent
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr
end Iris71.Geo.Radial.Sextic.Wide.Catalog
end
end

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
namespace Iris71.Geo.Radial.Sextic.Wide.Catalog
open Finset
open Iris71.Geo.Radial.Quintic (drift depthTail blocks blocks_eq)
open Atlas71.Physical.Mixed.Numeric

structure Moments (f : ℕ → ℕ) (t n u v w : ℕ) : Prop where
  h0 : blocks f n = u
  h1 : blocks (fun i => f i*(i+t)) n = v
  h2 : blocks (fun i => f i*(i+t)*(i+t)) n = w

theorem Moments.price {f : ℕ → ℕ} {t n u v w A B a b R : ℕ}
    (q : Moments f t n u v w)
    (hc : a*(n-1+t) ≤ A ∧ b*(n-1+t) ≤ B ∧ R+(a*B+b*A)*v=A*B*u+a*b*w) :
    blocks (fun i => f i*(A-a*(i+t))*(B-b*(i+t))) n = R := by
  obtain ⟨hu,hv,hw⟩ := q
  obtain ⟨ha,hb,he⟩ := hc
  apply Nat.add_right_cancel (m:=(a*B+b*A)*v)
  rw [he,← hu,← hv,← hw]
  simp only [blocks_eq, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hx : i+t ≤ n-1+t := by rw [mem_range] at hi;omega
  have hA := Nat.sub_add_cancel ((Nat.mul_le_mul_left a hx).trans ha)
  have hB := Nat.sub_add_cancel ((Nat.mul_le_mul_left b hx).trans hb)
  generalize A-a*(i+t)=x at hA ⊢
  generalize B-b*(i+t)=y at hB ⊢
  rw [←hA,←hB]
  ring

def flow6 (i : ℕ) := jets6 (88021+1-6*(i+1)) (28892+1-(i+1))
def yield6 (i : ℕ) := SpurCost.retained (88021-6*i) (28892-i)
end Iris71.Geo.Radial.Sextic.Wide.Catalog

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option Elab.async false
namespace Iris71.Geo.Radial.Sextic.Wide.Catalog
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (depthTail)
private theorem flow6_ok : Moments flow6 1 14671 448373046459551118 1656942196311316200510 9804195937650384044607582 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
private theorem yield6_ok : Moments yield6 0 14671 29060556910005162 132907726121317092297 924294590006225563155639 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := by decide +kernel
def plan0 : Page := ⟨88021,28892,580000,1,3,35653921,1042,46928,3078,31,4,1128,3035,14671⟩
private theorem pd0_0 : plan0.spurDiagStamped 0 21135 401133175812290764008595176 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0x1db6d8924220a04924925028225128a2914ca6f0fbcf)],
[(2256,0x76db204924841028128144228228a2916596effbcc)],
tq 1 0x2015176db04094277a24208208208928944b25965a775de42b0d380574bdb,
tq 1 0x100a47b6d8840a04221044208928244a48a65a76bde226d1a01714bdb,
tq 1 0x4028bedb608824924221041125128a292653761de025560828b4bdb,
tq 2 0x21041040a218aca500a17b6c4208121108208224948325a461753ddda3da702f6cbdb,
tq 2 0x124921124928263421c027fedb220924840a04a08308a29949a745ddaa25ed82f6cbdb,
tq 2 0x494092492822514723880509db605067e8828108924a24a48a661733dd723a3402f6cbdb,
tq 3 0x5040a05044a25245986271c5a074124924928241929a44612c0273edb124124841028225145966271fdd29f67a82f6cbdb,
tq 3 0x828140a08a28a4934db82ee6cc400908208845128b29a5112433009b7b6c810812484422512ca4a1707dce1dec102f6cbdb,
tq 4 0x2e000b924921141145249a89b9f71e5c0040267edb204840908844a2596626ebdc81c70782f6cbdb,
tq 4 0x2b000ad0492502912cb4db6c3dc0158010097bb6c090804102512596626c7dc09af4e02f6cbdb,
tq 4 0x28000a12110892914cc6da576da500040258edb120824841045249469bdb71979482f6cbdb,
tq 4 0x250009521041145269c65bdaa928010096bb6c804327a04925149b661dab19f7952f6cbdb,
tq 3 0x1100044a04a05869b6c17b344300f62010490512d3615d9b14332d2f6d11e,
tq 3 0x1d8007724928a6daccec107600804024845a5a7d83906ec52f6d667,
tq 2 0x19000652494944e5d5b8caa5d2f6dbb1,
tq 1 0x4d219393d1309a5f513ee0fa,
[(8589,0x2007892)]] (by decide +kernel)
theorem audit0 : plan0.spurDStamp 0 plan0.stop 401133175812290764008595176 :=
  Page.spurDStamp.diag pd0_0 (by decide +kernel)
def b0 : Book := ⟨plan0,x88021_64474,4818,2091702233,1,900,1026,667,0,760,540493702533690146892194872588752,443663901883923216,401133175812290764008595176,5725834338789359000747148817949⟩
theorem c0 : b0.Checked :=
  ⟨valid88021_64474,audit0.audit,flow6_ok.price (A:=2091702233) (B:=580000) (a:=1) (b:=1) (R:=540493702533690146892194872588752) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=580000) (a:=900) (b:=3) (R:=34355006032736154004482892907697) (by decide +kernel)).ge⟩
def plan1 : Page := ⟨88021,28892,580000,4,6,35638921,1042,46928,3078,39,4,1128,3035,14671⟩
private theorem pd1_0 : plan1.spurDiagStamped 0 21135 377079268368374066212045728 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0x3b6db624921040924924921128141208a28a2924ec3bbd)],
[(2256,0x1db6d8124921040940924925041208a2524524eabbb8)],
tq 1 0x100a77b6db205021108204940928208a091291492749dd9a9cd380574bdb,
tq 1 0x40297edb6c8204921105024a04a08944a28a491739dd6a851a01714bdb,
tq 1 0x100a3bb6db108124208140924a082289452459729dd326d60828b4bdb,
tq 2 0x9211242249485c4f80511db6c0a04841024924924a24a291492717dcf249a702f6cbdb,
tq 2 0x414092492820919912013ff6db02492092490884492514522cb701dca231ed82f6cbdb,
tq 2 0x940928128224a487434804f3db6c022092104092814494522d16e7dc521a3402f6cbdb,
tq 3 0x4205025044944b25a49b63edf0ca0092492492814512923f14c0273edb640841008841108a0c94cb6cbdbe9f67a82f6cbdb,
tq 3 0x20928124a24a45249a6a3db697c0141028144308a2ca6991833009abb6d882490492104492914926a7db71dec102f6cbdb,
tq 4 0xb2002cc841044228949249b3ced6cb200804c9db608108121041048329267ddae1bb0782f6cbdb,
tq 4 0xa60029c90820892914934c87b4429802012df6db124108124924b0d2649da29a34e02f6cbdb,
tq 4 0x250009524908a0c32d3601d93928010094bb6c80402042249492607d9417f9482f6cbdb,
tq 4 0x1100044a0820894ca6b57b024300c0249edb620824124308b5b5d821677952f6cbdb,
tq 3 0x3b000ee4844a2cb53bd688ec01db0041049251547d6a12b32d2f6d11e,
tq 3 0x10000409422fb0596937a8a200038820040a4afd478eeec52f6d667,
tq 2 0x580016484193a3d0e0b2a5d2f6dbb1,
tq 1 0x104a1e7ca98825f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit1 : plan1.spurDStamp 0 plan1.stop 377079268368374066212045728 :=
  Page.spurDStamp.diag pd1_0 (by decide +kernel)
def b1 : Book := ⟨plan1,x88021_64474,4818,2091702233,1,900,1026,667,0,760,530096242870349046464019478195008,443663901883923216,377079268368374066212045728,5587248577599406106821217855899⟩
theorem c1 : b1.Checked :=
  ⟨valid88021_64474,audit1.audit,flow6_ok.price (A:=2091702233) (B:=580000) (a:=1) (b:=4) (R:=530096242870349046464019478195008) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=580000) (a:=900) (b:=6) (R:=33523491465596436640927307135394) (by decide +kernel)).ge⟩
def plan2 : Page := ⟨88021,28892,580000,7,9,35623921,1042,46928,3078,49,4,1128,3035,14671⟩
private theorem pd2_0 : plan2.spurDiagStamped 0 21135 337036248931917835902674160 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0xedb6d8841028108908205028141044941208a44a4e5bba4)],
[(2256,0x76db6c4221028108908208208844928944a28b2e37b9c)],
tq 1 0x402a0edb6d8121105024908844208224944944b0ca709dca2b4d380574bdb,
tq 1 0x2014bf6db6c0908204924844208224925144a2926f5dc5a911a01714bdb,
tq 1 0x8051ddb6db201108124841041041124a25228a6dddc0a7960828b4bdb,
tq 2 0x4124924924a42e27c0288edb6d8841024841025025041144a2c36c3dbaa55a702f6cbdb,
tq 2 0x82812812814518112013ff6db62102484092492112504514526a3db3a31ed82f6cbdb,
tq 2 0x105024a04a0894c6e34804eddb6db024204908204a05125145267fdaba1a3402f6cbdb,
tq 3 0x28140925028944a4532c9fb43310024924924928241a43d12c0270edb6c10242049082082251292655da21f67a82f6cbdb,
tq 3 0x12492484814514596c3bb2c5800d024928144948a2d90033009cbb6db2083b744124208208a252623d971fec102f6cbdb,
tq 4 0x530014e094092822522925dfd8894c010097bb6d8204124824940a2595e5d891af0782f6cbdb,
tq 4 0x940025492492512594964f5dc9201804abdb6c4821008205045159bd7898b4e02f6cbdb,
tq 4 0x1100044a04925128a6a6bac422002012676db608024201125153fd639739482f6cbdb,
tq 4 0x3b000ee1028228b4bdd470ec010090fb6db10404084114c9d4894f7952f6cbdb,
tq 3 0xd40035905044b421d238d401db6216ba175c9049433d2616b32d2f6d11e,
tq 3 0x2c000b209411a3e790ac03c40041361cf50caec52f6d667,
tq 2 0x230008e091fdca608ea5d2f6dbb1,
tq 1 0x64208325f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit2 : plan2.spurDStamp 0 plan2.stop 337036248931917835902674160 :=
  Page.spurDStamp.diag pd2_0 (by decide +kernel)
def b2 : Book := ⟨plan2,x88021_64474,4818,2091702233,1,900,1026,667,0,760,519698783207007946035844083801264,443663901883923216,337036248931917835902674160,5448662816409453212895286893848⟩
theorem c2 : b2.Checked :=
  ⟨valid88021_64474,audit2.audit,flow6_ok.price (A:=2091702233) (B:=580000) (a:=1) (b:=7) (R:=519698783207007946035844083801264) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=580000) (a:=900) (b:=9) (R:=32691976898456719277371721363091) (by decide +kernel)).ge⟩
def plan3 : Page := ⟨88021,28892,480000,10,12,35608921,1042,46928,3078,49,4,1128,3035,14671⟩
private theorem pd3_0 : plan3.spurDiagStamped 0 21135 285923271208788671532782688 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0x76db6d812110502492110820814422120892906194e53ba2)],
[(2256,0x3b6db6c4924208124908841041044928308948a4e2fb9a)],
tq 1 0x402a0edb6db124908124924208208208928244a291701dc8ab4d380574bdb,
tq 1 0x2014bf6db6c492420492110814094110c14894596e9dc32911a01714bdb,
tq 1 0x100a3bb6db621104924208124924a08244964b6cfdbd26d60828b4bdb,
tq 2 0x28140928168504f8050bdb6db040921024924221044a0912926afdb6249a702f6cbdb,
tq 2 0x2814092812915112013e76db6c0908124840924925044a44b68bdae231ed82f6cbdb,
tq 2 0x4924924240a48c06b009cfb6db608041021040928144a25965fda4a0e3402f6cbdb,
tq 3 0x4840940a089451492627d9897001281249410483486e25804d5db6db10482490812494112c362dd991ea7a82f6cbdb,
tq 3 0x2422104492912cb5e9d8a2900649242281483292390d40261edb6d810804092422114515efd8b9c6c102f6cbdb,
tq 4 0x134004da08205048248b59dd7926006012c76db6c0904840908928a5a5d7a9a30782f6cbdb,
tq 4 0x8800224221044a29253fd64910010093fb6db1010049081418549d6617f4e02f6cbdb,
tq 4 0xf8003e82490c229a65ea507c008048ddb6d812082092514d7d4b95b9482f6cbdb,
tq 4 0xd40035824a08b435d2833014023dedb6c08208242445d2a1377952f6cbdb,
tq 3 0xb0002c808946eb9f916003b600100938bcff0ef32d2f6d11e,
tq 3 0x260009a4924d397e130038847e01289cc28deec52f6d667,
tq 2 0x74001da0d9c62076a5d2f6dbb1,
tq 1 0x18065f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit3 : plan3.spurDStamp 0 plan3.stop 285923271208788671532782688 :=
  Page.spurDStamp.diag pd3_0 (by decide +kernel)
def b3 : Book := ⟨plan3,x88021_64474,4818,2091702233,1,900,1026,667,0,760,415515198988240894969464091007520,443663901883923216,285923271208788671532782688,4298970141429963785405031831798⟩
theorem c3 : b3.Checked :=
  ⟨valid88021_64474,audit3.audit,flow6_ok.price (A:=2091702233) (B:=480000) (a:=1) (b:=10) (R:=415515198988240894969464091007520) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=480000) (a:=900) (b:=12) (R:=25793820848579782712430190990788) (by decide +kernel)).ge⟩
def plan4 : Page := ⟨88021,28892,480000,13,15,35593921,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd4_0 : plan4.spurDiagStamped 0 21135 274315966516741015483488620 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6db6c8124924205024844844221121205125128a2de7b88)],
[(3142,0x3b6db6c4924840924921040a04a0510894114514da3b78)],
tq 1 0x8052fdb6db6c4204924204a0112422484820906126a9db32a92690dd8ef3,
tq 1 0x100a23b6db6c4920924908124924924a08a251677da826d88c2664ef3,
tq 2 0x211210442211288618491635d999ac01009f3b6db6c4908124204924921128228a63bd9a23deaf3bccef3,
tq 2 0x4924844844a09048a4bd3b102f8020136f6db6c420420492102814106125efd88a024d23bccef3,
tq 2 0x281409410451291587d72290060130f6db6c4204824905024944958fd731d2af53bccef3,
tq 3 0x23d024924a2514a13aaa4600c0252edb6d8920824904a051513d561971183bccef3,
tq 3 0x1f49082089451874ba3e0040243edb6d8120824204946fd3016773b3bccef3,
tq 3 0xca5024946f79f060028046fdb6db100901038dcfb12b9a23bccef3,
tq 3 0x4c001349248df2b6260076d884ee40253cb110337f3bcd3d3,
tq 2 0x1a821e1c03400e071c3d876d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit4 : plan4.spurDStamp 0 plan4.stop 274315966516741015483488620 :=
  Page.spurDStamp.diag pd4_0 (by decide +kernel)
def b4 : Book := ⟨plan4,x88021_64474,4818,2091702233,1,900,1026,667,0,760,405117739324899794541288696613776,443663901883923216,274315966516741015483488620,4160384380240010891479100869747⟩
theorem c4 : b4.Checked :=
  ⟨valid88021_64474,audit4.audit,flow6_ok.price (A:=2091702233) (B:=480000) (a:=1) (b:=13) (R:=405117739324899794541288696613776) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=480000) (a:=900) (b:=15) (R:=24962306281440065348874605218485) (by decide +kernel)).ge⟩
def plan5 : Page := ⟨88021,28892,350000,16,19,35573921,1042,46928,3078,59,4,1128,3035,14671⟩
private theorem pd5_0 : plan5.spurDiagStamped 0 21135 211112161025352032580459264 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0xedb6db6c4840924921040924924844909025125128a2ddfb86)],
[(2256,0x76db6db608840924841024924908844925044a2514dabb7a)],
tq 1 0x100a8fb6db6db041024841024924208221108a08a2516b5db62ccd380574bdb,
tq 1 0x8052fdb6db6d9028044124921040940941048228a691dadaa91a01714bdb,
tq 1 0x80517db6db6c4921024841024844224925128a667da427960828b4bdb,
tq 2 0x84104106c444f80505db6db6c41242049082049249251289635d99249a702f6cbdb,
tq 2 0x25024924982521c0276edb6db621021024905024924a0c25fbd8ba25ed82f6cbdb,
tq 2 0x828124941a271ac026dedb6db60492090812422112835b5d7b1f63402f6cbdb,
tq 3 0x49082088482291555d66278064224221129a170960130f6db6db020920920924925155fd679d27a82f6cbdb,
tq 3 0x24a01140a28a4ebd4e11c0121041044a2a0b8330098fb6db6c81374082420110894f7d4f9cec102f6cbdb,
tq 4 0x3e000fa4221125128cfa601f002012676db6d81041209242477d319730782f6cbdb,
tq 4 0x35000d64205048f0f426350040256edb6db00ee83072402483d5d0c1a74e02f6cbdb,
tq 4 0x2c000b24844976e6c0ac03008dfb6db6c01009307cdb11f9482f6cbdb,
tq 4 0x1180047248ede4c0460080457db6db60001f9c9b8fb7952f6cbdb,
tq 3 0x34000d41f71181a0076db10a7c4a8b332d2f6d11e,
tq 3 0x800030080380003eec52f6d667,
tq 2 0x40001806a5d2f6dbb1,
tq 1 0x18065f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit5 : plan5.spurDStamp 0 plan5.stop 211112161025352032580459264 :=
  Page.spurDStamp.diag pd5_0 (by decide +kernel)
def b5 : Book := ⟨plan5,x88021_64474,4818,2091702233,1,900,1026,667,0,760,272798317739504958283447324300032,443663901883923216,211112161025352032580459264,2661164377393676205944238257013⟩
theorem c5 : b5.Checked :=
  ⟨valid88021_64474,audit5.audit,flow6_ok.price (A:=2091702233) (B:=350000) (a:=1) (b:=16) (R:=272798317739504958283447324300032) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=350000) (a:=900) (b:=19) (R:=15966986264362057235665429542081) (by decide +kernel)).ge⟩
def plan6 : Page := ⟨88021,28892,350000,20,23,35553921,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd6_0 : plan6.spurDiagStamped 0 21135 284733260633401583693954420 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x3b6db6db604924908140924221040940940a08224a08a2514e1bb93)],
[(3142,0xedb6db6c492102812110812492492112492504506114dd3b83)],
tq 1 0x402a0edb6db6c412492102492104094092494112506186bbdb7ae52690dd8ef3,
tq 1 0x100a47b6db6d82081210249241409249409449451683daaa9d88c2664ef3,
tq 2 0x24921044221141128a28b637d9935006013ff6db6db640908124204921108224944a63dd9aa61eaf3bccef3,
tq 2 0x140940925044a0c94d767610b601804e1db6db6c102412482492104104835e1d8521a4d23bccef3,
tq 2 0x24924224928a28aadeb413c030097bb6db6d81080402049210412567d691deaf53bccef3,
tq 3 0x8340924a0906967a8220802012d76db6db02082422b5d040a4c1d429c31183bccef3,
tq 3 0x1ac2081451e2e8506a008047bdb6db6c402082413d9d0c95b73b3bccef3,
tq 3 0x26908134e5cc4c0080489db6db601fc914dc1289cbd16b9a23bccef3,
tq 3 0x34000d41cf10c1a0076db009fc488b337f3bcd3d3,
tq 2 0x40001806d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit6 : plan6.spurDStamp 0 plan6.stop 284733260633401583693954420 :=
  Page.spurDStamp.diag pd6_0 (by decide +kernel)
def b6 : Book := ⟨plan6,x88021_64474,4818,2091702233,1,900,1026,667,0,760,258935038188383491045880131775040,443663901883923216,284733260633401583693954420,2476383362473739014042996974279⟩
theorem c6 : b6.Checked :=
  ⟨valid88021_64474,audit6.audit,flow6_ok.price (A:=2091702233) (B:=350000) (a:=1) (b:=20) (R:=258935038188383491045880131775040) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=350000) (a:=900) (b:=23) (R:=14858300174842434084257981845677) (by decide +kernel)).ge⟩
def plan7 : Page := ⟨88021,28892,360000,24,24,35548921,1042,46928,3078,59,4,1397,3520,14671⟩
private theorem pd7_0 : plan7.spurDiagStamped 0 21135 300448139815351696234986400 :=
  Page.spurDiagStamped.spurPackT101 1397 [[(1397,0x1db6db6d8908140924208204924908908844224941125128a2e2bb97)],
[(2794,0x3b6db6db041024908828124224208141041044a08a24a4defb89)],
tq 1 0x100aa7b6db6db204921024924208125008924a05125128a6d1dbc2fd05f0a7cdc0,
tq 1 0x100a97b6db6d8920a04220944b7a2420502502884822896a3db22ed5d42050dc0,
tq 1 0x4028bedb6db624840921024921028128208945166bda5285b493624dc0,
tq 2 0x828124928141144948c4b0ec0287edb6db624141ffa20921024924924a091625d952760be3700dc0,
tq 2 0x5105040a2492c2452e1ebf96003009b7b6db6d812092102102492492895cbd80a0e6333700dc0,
tq 3 0x9b0812814430914a9bac926802012f76db6db0408248248409282559d661d2ba83700dc0,
tq 3 0x20d024925129258ea01f80a012d76db6db2083d00802484104bfd429c311d3700dc0,
tq 3 0x1ad024a091eee87c6a0080481db6db62082012093f1d1215b6923700dc0,
tq 4 0x1480053248456799514802012976db6d883de44ef249a72cfcce1a3a4b3700dc0,
tq 3 0x1d90fdc640e0064257124380fedb6d80129c690d74d63701105,
tq 2 0x30080380003ef613701791,
tq 1 0x18069ec2f3de1d,
[(9335,0x1)],
[(7938,0x1)]] (by decide +kernel)
theorem audit7 : plan7.spurDStamp 0 plan7.stop 300448139815351696234986400 :=
  Page.spurDStamp.diag pd7_0 (by decide +kernel)
def b7 : Book := ⟨plan7,x88021_64474,4818,2091702233,1,900,1026,667,0,760,254450371092804618872133399090048,443663901883923216,300448139815351696234986400,2531298800122708369424119063596⟩
theorem c7 : b7.Checked :=
  ⟨valid88021_64474,audit7.audit,flow6_ok.price (A:=2091702233) (B:=360000) (a:=1) (b:=24) (R:=254450371092804618872133399090048) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2091702233) (B:=360000) (a:=900) (b:=24) (R:=15187792800736250216544714381576) (by decide +kernel)).ge⟩
def plan8 : Page := ⟨88021,28892,580000,1,3,38000560,1042,46928,3078,39,4,1571,3827,14671⟩
private theorem pd8_0 : plan8.spurDiagStamped 0 21135 322399245505235686009057072 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6d892484102502492504120896124532e83bb0)],
[(3142,0xedb624908204924924941048309164b4e63ba9)],
tq 1 0x8050bdb6c4220a04844844225045065165371ddd02492690dd8ef3,
tq 1 0x4027fedb640924840a04a0822514522cb705dcb22588c2664ef3,
tq 2 0x2102812820894512ca4cc6e7dc49ac01009dbb6d804102490822112514514cb6e9dc520deaf3bccef3,
tq 2 0x824924a05125148b2d26c0ac0f804dbdb6c084102110890c22592d36c7dbd9ea4d23bccef3,
tq 2 0x12102822120c32926da676d05c0040264edb008824208208241949269bdb49c6af53bccef3,
tq 3 0x15a1025028244a4cb4cc3b512b002012df6d81242042211252299665da91a31183bccef3,
tq 3 0x9b40a04a24b2936c33b304c00da03933b6c0904208128325a61fd9997f73b3bccef3,
tq 3 0x44924925145a6b6bb064300c92a04075db62412084424525bdd8415b9a23bccef3,
tq 3 0x3b000ee4844a293527d641d007b020824208b533d6511f37f3bcd3d3,
tq 2 0x17c844b287fa6217802023f111c1209455d3392ed5c3bcdb30,
tq 1 0x8e49277cca88e73912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit8 : plan8.spurDStamp 0 plan8.stop 322399245505235686009057072 :=
  Page.spurDStamp.diag pd8_0 (by decide +kernel)
def b8 : Book := ⟨plan8,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,516120722516926194709719262410552,443663901883923216,322399245505235686009057072,5450208970173357936721968994199⟩
theorem c8 : b8.Checked :=
  ⟨valid88021_64474,audit8.audit,flow6_ok.price (A:=2000692433) (B:=580000) (a:=901) (b:=1) (R:=516120722516926194709719262410552) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=580000) (a:=3000) (b:=3) (R:=32701253821040147620331813965197) (by decide +kernel)).ge⟩
def plan9 : Page := ⟨88021,28892,580000,4,6,37985560,1042,46928,3078,39,4,1571,3827,14671⟩
private theorem pd9_0 : plan9.spurDiagStamped 0 21135 371333058405532637489988704 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0xedb6d8924921040924a04925041208a28a4524eafbb9)],
[(3142,0x76db604921040924924844941048929225a4e8bbb1)],
tq 1 0x8051ddb6d8908204908841041124944a44b292731dd4a792690dd8ef3,
tq 1 0x40285edb6c812490812492492820c2292293719dcf25588c2664ef3,
tq 2 0x5108841044241144b25a4937c3183a013e76db60820484102812504506194926fbdc9231eaf3bccef3,
tq 2 0x84092502822514524926dabb82340020139f6db04412420502494120922996d7dc1a024d23bccef3,
tq 2 0x24140a0822894594d26a7db797c01009abb6d9024840908908a0914ca6abdb81deaf53bccef3,
tq 3 0x5692492492906524d336ed58ac00804bddb6c42010249211289653673dab9bb1183bccef3,
tq 3 0x4d9082249451693621d9a934011102899db604824824928245a627d9b18b73b3bccef3,
tq 3 0x8924925061a4d6df60c8601925b080ebb6d811f41dfa0414094595bfd849bf9a23bccef3,
tq 3 0x76001dc208228b6a3fac41d803b100904141952bd6391f37f3bcd3d3,
tq 2 0x5f24865214e9605e00839e0100a441d2e8f6d5c3bcdb30,
tq 1 0x8e48247cc008e73912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit9 : plan9.spurDStamp 0 plan9.stop 371333058405532637489988704 :=
  Page.spurDStamp.diag pd9_0 (by decide +kernel)
def b9 : Book := ⟨plan9,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,506202128116310311193899833482208,443663901883923216,371333058405532637489988704,5318641671089289501790617208399⟩
theorem c9 : b9.Checked :=
  ⟨valid88021_64474,audit9.audit,flow6_ok.price (A:=2000692433) (B:=580000) (a:=901) (b:=4) (R:=506202128116310311193899833482208) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=580000) (a:=3000) (b:=6) (R:=31911850026535737010743703250394) (by decide +kernel)).ge⟩
def plan10 : Page := ⟨88021,28892,580000,7,9,37970560,1042,46928,3078,49,4,1571,3827,14671⟩
private theorem pd10_0 : plan10.spurDiagStamped 0 21135 330017037699594391767762956 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x3b6db6c1121024924908841044224944944a4514e3fb9e)],
[(3142,0x3b6db608828124221028140a0822822832524e0fb93)],
tq 1 0x40291edb6d8204908828124924228144944b0ca6e9dc32852690dd8ef3,
tq 1 0x40285edb6c4844124908204a05044a0914526c7dbba5588c2664ef3,
tq 2 0x4844841108928241864b45a62f83e013e76db6c4921024844205044928a29269ddb2231eaf3bccef3,
tq 2 0x140940928144945148b2ccbb4d32802013876db62490492420502504512c9669da72024d23bccef3,
tq 2 0x82812812892584924c4bb302e002013276db120921024221124a28b62bd989d2af53bccef3,
tq 3 0x142110884494832cae8ec293c0300963b6db040840908208244a5d9d869af1183bccef3,
tq 3 0x23c124928244b4acbada4600c0262edb6c097a04220fd105045156dd6e1d773b3bccef3,
tq 3 0xfa50249451499fa963d00d5038ebb6d804012092514dbd4c94f9a23bccef3,
tq 3 0x32000ca8124a47fba346002ed8100824240fd1d90737f3bcd3d3,
tq 2 0x9a42256399f130038873e082cfcd30ded5c3bcdb30,
tq 1 0x3503dc3e06a73912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit10 : plan10.spurDStamp 0 plan10.stop 330017037699594391767762956 :=
  Page.spurDStamp.diag pd10_0 (by decide +kernel)
def b10 : Book := ⟨plan10,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,496283533715694427678080404553864,443663901883923216,330017037699594391767762956,5187074372005221066859265422598⟩
theorem c10 : b10.Checked :=
  ⟨valid88021_64474,audit10.audit,flow6_ok.price (A:=2000692433) (B:=580000) (a:=901) (b:=7) (R:=496283533715694427678080404553864) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=580000) (a:=3000) (b:=9) (R:=31122446232031326401155592535591) (by decide +kernel)).ge⟩
def plan11 : Page := ⟨88021,28892,480000,10,12,37955560,1042,46928,3078,49,4,1571,3827,14671⟩
private theorem pd11_0 : plan11.spurDiagStamped 0 21135 280510979116927618732438864 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6db60492484102492112110890c141209064b2e37b9c)],
[(3142,0x1db6db624220924921040940a0512494824522dffb90)],
tq 1 0x2014e76db6d820484412895744908844925128a28b6dfdc0ab12690dd8ef3,
tq 1 0x40285edb6d884092420812422492504830ca6b7db825588c2664ef3,
tq 2 0x108840a0884504830cb29a076b2680040279edb6d88409081249211211449491685dad225eaf3bccef3,
tq 2 0x921108224941864b4590f67c5f004026dedb6d8924124840925028948a649d9f9f64d23bccef3,
tq 2 0x5028124a08a28a657d7636560040261edb6c1008121024925048b5fdd8e1c6af53bccef3,
tq 3 0x12a492492512924b23aee4900c0255edb6c4820924124a091599d781971183bccef3,
tq 3 0x1068840a2514d42f562410040246edb6c08209209411515d5a16773b3bccef3,
tq 3 0x1ac125049228e971980a0122f6db6008089d7442461d309639a23bccef3,
tq 3 0x2c000b282089a6e79c5800edb025e48cbe48363cf614737f3bcd3d3,
tq 2 0x10411b7c943a03820e45471dbc9a0e6d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit11 : plan11.spurDStamp 0 plan11.stop 280510979116927618732438864 :=
  Page.spurDStamp.diag pd11_0 (by decide +kernel)
def b11 : Book := ⟨plan11,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,396808573685688057515997917225520,443663901883923216,280510979116927618732438864,4093131854083665326470444536798⟩
theorem c11 : b11.Checked :=
  ⟨valid88021_64474,audit11.audit,flow6_ok.price (A:=2000692433) (B:=480000) (a:=901) (b:=10) (R:=396808573685688057515997917225520) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=480000) (a:=3000) (b:=12) (R:=24558791124501991958822667220788) (by decide +kernel)).ge⟩
def plan12 : Page := ⟨88021,28892,480000,13,15,37940560,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd12_0 : plan12.spurDiagStamped 0 21135 251653434579215101028790276 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x76db6db620a04921041024924921125028925144a4dc7b80)],
[(3142,0x76db6db12827f44828124908841041044a0894514d7fb70)],
tq 1 0x20148f6db6db1082048441409249089282091252695daea912690dd8ef3,
tq 1 0x2014176db6db121104921028124924a08a0c3661da2a6188c2664ef3,
tq 2 0x28908841121828a2522986f64e650040276edb6db0088248409249211282252621d94225eaf3bccef3,
tq 2 0x4908908844a08a41a5cbd812d806013af6db6d81419fa20908204940a2515d1d822224d23bccef3,
tq 2 0x1049409251252295975a89e01804b7db6db040204840924241156dd6b1baaf53bccef3,
tq 3 0x892422112514538753086018049fdb6db040824824908a4edd4d18b1183bccef3,
tq 3 0xee49249412433d2239014024bedb6d8900908a6f410441d2598773b3bccef3,
tq 3 0x2f840a08d0f3b02f004024aedb6d8177422b9048357cee9779a23bccef3,
tq 3 0x1180047248fae4f04600edb6000211ca18d737f3bcd3d3,
tq 2 0xc8481402e01fc2a876d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit12 : plan12.spurDStamp 0 plan12.stop 251653434579215101028790276 :=
  Page.spurDStamp.diag pd12_0 (by decide +kernel)
def b12 : Book := ⟨plan12,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,386889979285072174000178488297176,443663901883923216,251653434579215101028790276,3961564554999596891539092750997⟩
theorem c12 : b12.Checked :=
  ⟨valid88021_64474,audit12.audit,flow6_ok.price (A:=2000692433) (B:=480000) (a:=901) (b:=13) (R:=386889979285072174000178488297176) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=480000) (a:=3000) (b:=15) (R:=23769387329997581349234556505985) (by decide +kernel)).ge⟩
def plan13 : Page := ⟨88021,28892,350000,16,19,37920560,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd13_0 : plan13.spurDiagStamped 0 21135 206776044624347703204315196 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x3b6db6db021108124921040a04924928141128244a2dbfb7f)],
[(3142,0x76db6db620a04220a0492110820510892892906d6fb6c)],
tq 1 0x2014776db6db121024921024924221108941144a685dab2912690dd8ef3,
tq 1 0x40282edb6db6242048409249082082249452647d9ca5588c2664ef3,
tq 2 0x824a04925045048a297cf62a5f0040273edb6db620921024204924224a0915f9d8b225eaf3bccef3,
tq 2 0x84420822494514963f5cca401804c9db6db6c81209241242088482597d749ea4d23bccef3,
tq 2 0x20924941129150bd5591c0100957b6db6d81241081210411517d571aeaf53bccef3,
tq 3 0x1f420814120d17f4b0f00500947b6db6c410866f24840946dd2f99f1183bccef3,
tq 3 0x65249249371cf630014023aedb6db1040210385cf913773b3bccef3,
tq 3 0x9a102443951130020120f6db6c421f22bf923fcac1539a23bccef3,
tq 3 0x34000d412f0e83201edb6075c3f0a737f3bcd3d3,
tq 2 0x40001806d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit13 : plan13.spurDStamp 0 plan13.stop 206776044624347703204315196 :=
  Page.spurDStamp.diag pd13_0 (by decide +kernel)
def b13 : Book := ⟨plan13,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,260548109566248657844217083448832,443663901883923216,206776044624347703204315196,2535053705065438814535913873263⟩
theorem c13 : b13.Checked :=
  ⟨valid88021_64474,audit13.audit,flow6_ok.price (A:=2000692433) (B:=350000) (a:=901) (b:=16) (R:=260548109566248657844217083448832) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=350000) (a:=3000) (b:=19) (R:=15210322230392632887215483239581) (by decide +kernel)).ge⟩
def plan14 : Page := ⟨88021,28892,350000,20,23,37900560,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd14_0 : plan14.spurDiagStamped 0 21135 261781089912604234955370292 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6db6d910502490820502484484104420892504512520dfbb8d)],
[(3142,0x3b6db6db204908828108905028124924a0512506122dafb7b)],
tq 1 0x8054bdb6db6d8840a0f1d108124908208128141125128a6a9db32f92690dd8ef3,
tq 1 0x4028bedb6db621040220924905024a04a08945166dda5a8588c2664ef3,
tq 2 0x2490884112494184522d87764cc801804f3db6db6d9021024905008844208944a623d94a49eaf3bccef3,
tq 2 0x94092492510c24515b9d7d96401009abb6db6db10420420490820504515c1d7e20e4d23bccef3,
tq 2 0x24208221128a294df57e4d004025bedb6db6209048402081282543d611c6af53bccef3,
tq 3 0x3e921108945243e9b87c0080499db6db6c41042009249495d3898b1183bccef3,
tq 3 0x194044860e3f3f8320040250edb6db6031d06ce410483a5d009a773b3bccef3,
tq 3 0x1349088a72a1180e011b76db6d8102db9249cae1339a23bccef3,
tq 3 0x34000d40870c01a0076db604fc358b337f3bcd3d3,
tq 2 0x40001806d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit14 : plan14.spurDStamp 0 plan14.stop 261781089912604234955370292 :=
  Page.spurDStamp.diag pd14_0 (by decide +kernel)
def b14 : Book := ⟨plan14,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,247323317032094146489791178211040,443663901883923216,261781089912604234955370292,2359630639620014234627444825529⟩
theorem c14 : b14.Checked :=
  ⟨valid88021_64474,audit14.audit,flow6_ok.price (A:=2000692433) (B:=350000) (a:=901) (b:=20) (R:=247323317032094146489791178211040) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=350000) (a:=3000) (b:=23) (R:=14157783837720085407764668953177) (by decide +kernel)).ge⟩
def plan15 : Page := ⟨88021,28892,360000,24,24,37895560,1042,46928,3078,59,4,1397,3520,14671⟩
private theorem pd15_0 : plan15.spurDiagStamped 0 21135 276451729203830559413736320 :=
  Page.spurDiagStamped.spurPackT101 1397 [[(1397,0x76db6db6c4921040924921040940924924924a08941144a2e0fb91)],
[(2794,0xedb6db6c4844128044205024908908844924a0904514dcfb82)],
tq 1 0x402a3edb6db6c1024921024924205024a04a08228308a6bfdb82e505f0a7cdc0,
tq 1 0x4029fedb6db6c4904a145d108124841040a08860a28a68fdad2d55d42050dc0,
tq 1 0x100a17b6db6d81210248409242081282089451653d9fa6db493624dc0,
tq 2 0x4204924a05044948331203b009e7b6db6db120921024204924224a090609d8f23e0be3700dc0,
tq 2 0x140a04a0822514515a3d782a806013576db6db62412412412492422825add79a026333700dc0,
tq 3 0x25492494094512d4a75704a004025bedb6db6208248242048450533d5d9c6ba83700dc0,
tq 3 0x7d21108928a485d363c0140257edb6db6033d0048241249495d389b711d3700dc0,
tq 3 0x6544208a3a9d038c801008f7b6db6c010402483bdd0614f6923700dc0,
tq 4 0x148005324924e79709807008e7b6db6c01157c1293cbf93fa4b3700dc0,
tq 3 0xec858e2907003045c368681ddb6db00ddc570cb4d63701105,
tq 2 0x30080380003ef613701791,
tq 1 0x18069ec2f3de1d,
[(9335,0x1)],
[(7938,0x1)]] (by decide +kernel)
theorem audit15 : plan15.spurDStamp 0 plan15.stop 276451729203830559413736320 :=
  Page.spurDStamp.diag pd15_0 (by decide +kernel)
def b15 : Book := ⟨plan15,x88021_64474,4818,2000692433,901,3000,1026,667,0,810,243054161060878683799991578813248,443663901883923216,276451729203830559413736320,2412012395142406820196074473596⟩
theorem c15 : b15.Checked :=
  ⟨valid88021_64474,audit15.audit,flow6_ok.price (A:=2000692433) (B:=360000) (a:=901) (b:=24) (R:=243054161060878683799991578813248) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=2000692433) (B:=360000) (a:=3000) (b:=24) (R:=14472074370854440921176446841576) (by decide +kernel)).ge⟩
def plan16 : Page := ⟨88021,28892,580000,1,3,40347200,1042,46928,3078,39,4,1571,3827,14671⟩
private theorem pd16_0 : plan16.spurDiagStamped 0 21135 302496840710934733896307708 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x76db024924840a04a05044928a25868a6e6fbab)],
[(3142,0x1db6d8924840a04924a05125129161a6e4bba3)],
tq 1 0x2014176db124204924908924a0912914cb70fdcd2312690dd8ef3,
tq 1 0x804f3db6c1024908204a05124a4514cb6f7dc821988c2664ef3,
tq 2 0x420502502894186524936d65a0740273edb121024921108225128b2936d9dc19f5eaf3bccef3,
tq 2 0x104924925045129265a6b1db998801009abb6d8041024221044a0c965a6b5dba1de4d23bccef3,
tq 2 0x4204a05125148b49b42ed80b200804c3db62102482812822522cb689db09baaf53bccef3,
tq 3 0x53924924a08a48b4d92f68e530040258edb124124205044a49264fda41971183bccef3,
tq 3 0x25492112514534d7ff64c9201802133b6c077a041249090652605d9419f73b3bccef3,
tq 3 0x1061028241a4d65f5f080018468348bdb60421a5d024a0ca59fd7d97b9a23bccef3,
tq 3 0x1c0007124928a4d40f57038007620104844a50fd5d91337f3bcd3d3,
tq 2 0x3a818e8849209e9387400822e40049429d298f6d5c3bcdb30,
tq 1 0x8e0923bcbd08e73912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit16 : plan16.spurDStamp 0 plan16.stop 302496840710934733896307708 :=
  Page.spurDStamp.diag pd16_0 (by decide +kernel)
def b16 : Book := ⟨plan16,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,480527612923811890996206705472752,443663901883923216,302496840710934733896307708,5056458443579070702400283531699⟩
theorem c16 : b16.Checked :=
  ⟨valid88021_64474,audit16.audit,flow6_ok.price (A:=1870678433) (B:=580000) (a:=3001) (b:=1) (R:=480527612923811890996206705472752) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=580000) (a:=6000) (b:=3) (R:=30338750661474424214401701190197) (by decide +kernel)).ge⟩
def plan17 : Page := ⟨88021,28892,580000,4,6,40332200,1042,46928,3078,49,4,1571,3827,14671⟩
private theorem pd17_0 : plan17.spurDiagStamped 0 21135 264150538505490510690269416 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6d8204921041024a0494104504894524df3b8d)],
[(3142,0x76db6c492482812492492494114186196dbfb81)],
tq 1 0x80505db6db12102492110820822504894916bfdba2492690dd8ef3,
tq 1 0x40279edb6c0924840924924925125149169bdb222588c2664ef3,
tq 2 0x12104110822822896524cdbb5032802013876db6081242081249250451452671da8a01eaf3bccef3,
tq 2 0x50249250289451492639d9c97001009cbb6d8824904a293d124928948a63dd9d1fe4d23bccef3,
tq 2 0x140a04941128a2ca5f7d8e158010097bb6d892092420502894525fdd8e9aeaf53bccef3,
tq 3 0x26c908844944a492d2ebdc9a00804abdb6c804084092820ca5abd7c18b1183bccef3,
tq 3 0x4482812824196a73ac64300c0249edb620840204a08a541d6416773b3bccef3,
tq 3 0xee4205128a4a5d421d006c083aedb104821024a4b1d431379a23bccef3,
tq 3 0x32000ca4841227afa246002ed89101c90493e9d1512737f3bcd3d3,
tq 2 0x134208a57324260040048cf2b1ccc8d2d5c3bcdb30,
tq 1 0x3502fc3b06a73912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit17 : plan17.spurDStamp 0 plan17.stop 264150538505490510690269416 :=
  Page.spurDStamp.diag pd17_0 (by decide +kernel)
def b17 : Book := ⟨plan17,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,471317062005736863293347625731008,443663901883923216,264150538505490510690269416,4934917518931980066032616283399⟩
theorem c17 : b17.Checked :=
  ⟨valid88021_64474,audit17.audit,flow6_ok.price (A:=1870678433) (B:=580000) (a:=3001) (b:=4) (R:=471317062005736863293347625731008) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=580000) (a:=6000) (b:=6) (R:=29609505113591880396195697700394) (by decide +kernel)).ge⟩
def plan18 : Page := ⟨88021,28892,580000,7,11,40307200,1042,46928,3078,49,4,1128,3035,14671⟩
private theorem pd18_0 : plan18.spurDiagStamped 0 21135 319746150351131158890302448 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0xedb6db12822744840a04924224224924a2494514516e43b9e)],
[(2256,0xedb6db140921040a0490892492494494512914e1fb97)],
tq 1 0x100a6bb6db608124840a04924844924a2184514526fbdc729cd380574bdb,
tq 1 0x40294edb6d902804420492484484494114192916e3dc22851a01714bdb,
tq 1 0x20145f6db6c0924204924841041124a25148a6c9dbc26160828b4bdb,
tq 2 0x24a0cdd12492c8cc9f00a0bb6db02104092104092812892894916abdb5a3da702f6cbdb,
tq 2 0x4925024924c2a2240279edb6d8824908124908844944964b689dada25ed82f6cbdb,
tq 2 0x124921124941a188d20139f6db624840841024924941848b661da4a023402f6cbdb,
tq 3 0x2484104112512914cb15ecccb8008410250411252487425804ebdb6d8120a18dd104924a051452631d9a20a7a82f6cbdb,
tq 3 0x14092492504894935f3d8c2a806102814104832598781a804c3db6d8920840924844a2525f9d8d9bac102f6cbdb,
tq 4 0x134004d824924a0912cb5add7d26006012c76db620920840a0494525b5d7e1a30782f6cbdb,
tq 4 0x238008f211082252292abeb5118030093fb6db104824124928a561d6b17f4e02f6cbdb,
tq 4 0xf8003e904a08949276ea907c008048ddb6d890100812514f9d5395b9482f6cbdb,
tq 4 0x38000e25024949233e991b00a012476db004e80208409475d359637952f6cbdb,
tq 3 0x178005f088489dfe86c5e00ed80229ba0093d3d1012732d2f6d11e,
tq 3 0xa40029924a2d7cd80a401c04b90002f1cdb8eaec52f6d667,
tq 2 0x40001041177c87082a5d2f6dbb1,
tq 1 0x18065f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit18 : plan18.spurDStamp 0 plan18.stop 319746150351131158890302448 :=
  Page.spurDStamp.diag pd18_0 (by decide +kernel)
def b18 : Book := ⟨plan18,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,462106511087661835590488545989264,443663901883923216,319746150351131158890302448,4732349311186829005419837536231⟩
theorem c18 : b18.Checked :=
  ⟨valid88021_64474,audit18.audit,flow6_ok.price (A:=1870678433) (B:=580000) (a:=3001) (b:=7) (R:=462106511087661835590488545989264) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=580000) (a:=6000) (b:=11) (R:=28394095867120974032519025217389) (by decide +kernel)).ge⟩
def plan19 : Page := ⟨88021,28892,480000,12,15,40287200,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd19_0 : plan19.spurDiagStamped 0 21135 231657468665021743073880968 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x3b6db6d8921024924840a05024940a2114120914da7b79)],
[(3142,0x3b6db6c4204921040924921121124a08a2514d5bb68)],
tq 1 0x80517db6db6249081248410249250250450612681daa2792690dd8ef3,
tq 1 0x804ffdb6db640841024840a049250449451649d9da4988c2664ef3,
tq 2 0x4921108844941209229807634c201804e7db6db624840908140224924a251607d8ea19eaf3bccef3,
tq 2 0x921108224a0912cad6ebd1540300993b6db640920924204925044a5b5d7b9de4d23bccef3,
tq 2 0x4124924941228aa1eb11300300963b6db640840204924225054bd639aeaf53bccef3,
tq 3 0x20c20814120925dea19000300933b6db60482412484114c5d4417f1183bccef3,
tq 3 0x7108828929017460d805008f7b6db6048048402415d1b14f73b3bccef3,
tq 3 0x2c9082261b9bf160020118f6db6040240321ce21139a23bccef3,
tq 3 0x8c00239246ef2404401edb021d791d7c938f737f3bcd3d3,
tq 2 0xc82d0600381c03ed5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit19 : plan19.spurDStamp 0 plan19.stop 231657468665021743073880968 :=
  Page.spurDStamp.diag pd19_0 (by decide +kernel)
def b19 : Book := ⟨plan19,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,363376662448944220413799321353024,443663901883923216,231657468665021743073880968,3677536233227576891624795438497⟩
theorem c19 : b19.Checked :=
  ⟨valid88021_64474,audit19.audit,flow6_ok.price (A:=1870678433) (B:=480000) (a:=3001) (b:=12) (R:=363376662448944220413799321353024) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=480000) (a:=6000) (b:=15) (R:=22065217399365461349748772630985) (by decide +kernel)).ge⟩
def plan20 : Page := ⟨88021,28892,480000,16,21,40257200,1042,46928,3078,59,4,1128,3035,14671⟩
private theorem pd20_0 : plan20.spurDiagStamped 0 21135 296826477737378217372587904 :=
  Page.spurDiagStamped.spurPackT101 1128 [[(1128,0x3b6db6db20492110502492110820814104422504512522dffb8d)],
[(2256,0x3b6db6d8a04924205024844208208208224a08a2514dcfb82)],
tq 1 0x402a6edb6db640924908124924208205028224928a2516cbdbb2e4d380574bdb,
tq 1 0x4029dedb6db640921024924208128124a05125128a6abdb3ab51a01714bdb,
tq 1 0x20148f6db6db124204924204924908908a083091685dab29160828b4bdb,
tq 2 0x90890822211413e014476db6d8840908204841025024a08a091659da1261a702f6cbdb,
tq 2 0x28840a082098ac87009f3b6db6d8920924140221040a08944a625d9523ded82f6cbdb,
tq 2 0x12492422492d0b869009cfb6db6c090492092484094112515e7d8720e3402f6cbdb,
tq 3 0x124908908a08948a595d752a80649089089251686825804cfdb6db6c1024124828044928959dd761ea7a82f6cbdb,
tq 3 0x24908221144a294e75809801a04924928309a330d40269edb6db20092110ee82049251543d611e6c102f6cbdb,
tq 4 0x44001120908924a29264ea308800804a5db6db02090482484114d5d4798b0782f6cbdb,
tq 4 0x3b000ee8204a09143bd24390140246edb6db120120905044bd279674e02f6cbdb,
tq 4 0x6400194221048e273f032004023dedb6d8100820939dcfe9379482f6cbdb,
tq 4 0x520014c205152e638a003008f3b6db6c0023d392bdcca13f7952f6cbdb,
tq 3 0x800020843179087407db6c001abc890cb32d2f6d11e,
tq 3 0x34000d401f0a81a0076035c2f882ec52f6d667,
tq 2 0x40001806a5d2f6dbb1,
tq 1 0x18065f513ee0fa,
[(8589,0x1)]] (by decide +kernel)
theorem audit20 : plan20.spurDStamp 0 plan20.stop 296826477737378217372587904 :=
  Page.spurDStamp.diag pd20_0 (by decide +kernel)
def b20 : Book := ⟨plan20,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,351095927891510850143320548364032,443663901883923216,296826477737378217372587904,3434454383933395618889460941896⟩
theorem c20 : b20.Checked :=
  ⟨valid88021_64474,audit20.audit,flow6_ok.price (A:=1870678433) (B:=480000) (a:=3001) (b:=16) (R:=351095927891510850143320548364032) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=480000) (a:=6000) (b:=21) (R:=20606726303600373713336765651379) (by decide +kernel)).ge⟩
def plan21 : Page := ⟨88021,28892,360000,22,24,40242200,1042,46928,3078,59,4,1397,3520,14671⟩
private theorem pd21_0 : plan21.spurDiagStamped 0 21135 255229359510132960750883840 :=
  Page.spurDiagStamped.spurPackT101 1397 [[(1397,0x3b6db6db040924208140844841040a04a0822494494514df3b8a)],
[(2794,0x3b6db6db624908204921105024924924940a2506114dafb7b)],
tq 1 0x100a77b6db6db121024908124924208141044241144a6addb42cd05f0a7cdc0,
tq 1 0x2014776db6db624840924204924221044228228a67bda8a915d42050dc0,
tq 1 0x2014176db6db624904924124908208144944a63dd9aa61b493624dc0,
tq 2 0xa0494092820c22534430e40273edb6db621024204828124224944a5efd88a260be3700dc0,
tq 2 0x140a04941048945ac2eb88a600804c9db6db6c4824201024908845058dd729ea6333700dc0,
tq 3 0x4792112492896140f5508c01804b1db6db6c09048241248443511d551baba83700dc0,
tq 3 0xee0a04a0c245bd2d0ec0100927b6db6d8804808108246bd2e97f11d3700dc0,
tq 3 0x6524924a377cf80c80100917b6db6c0804045a3a38dcfa96f6923700dc0,
tq 4 0x130004d249237cad89801008e7b6db6d88111c9257cb113fa4b3700dc0,
tq 3 0x1a83ae2206403005c270c83fb6db00a1c490bf4d63701105,
tq 2 0x60100400032f613701791,
tq 1 0x18069ec2f3de1d,
[(9335,0x1)],
[(7938,0x1)]] (by decide +kernel)
theorem audit21 : plan21.spurDStamp 0 plan21.stop 255229359510132960750883840 :=
  Page.spurDStamp.diag pd21_0 (by decide +kernel)
def b21 : Book := ⟨plan21,x88021_64474,4818,1870678433,3001,6000,1026,667,0,860,232620109525049711931293478800544,443663901883923216,255229359510132960750883840,2241603245170547464156010773596⟩
theorem c21 : b21.Checked :=
  ⟨valid88021_64474,audit21.audit,flow6_ok.price (A:=1870678433) (B:=360000) (a:=3001) (b:=22) (R:=232620109525049711931293478800544) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1870678433) (B:=360000) (a:=6000) (b:=24) (R:=13449619471023284784936064641576) (by decide +kernel)).ge⟩
def plan22 : Page := ⟨88021,28892,580000,1,3,43632495,1042,46928,3078,39,4,1571,3827,14671⟩
private theorem pd22_0 : plan22.spurDiagStamped 0 21135 277755373056303252030467492 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6c4924840a0492502886114516524e4fba5)],
[(3142,0x76db124208124924924a09048a48b4e27b9c)],
tq 1 0x804f9db6c420492104104492894586926fddc9a192690dd8ef3,
tq 1 0x2013b76db024840924924a08948a45b6e3dc3a0188c2664ef3,
tq 2 0x4124224925125865266360ede4ca00804dbdb6c1024208125028945165a6c3dbd1e9eaf3bccef3,
tq 2 0x2420820894186526934c4d07c0267edb104921024928228a45b69ddb49c64d23bccef3,
tq 2 0x121108924a44b493669daa158010097bb6d8921021108861245a66ddaa9aeaf53bccef3,
tq 3 0x1424128141225349315ece8a000804abdb640904921045145a631d9d98b1183bccef3,
tq 3 0x23c92492522934bb7b1723802012bf6d88424ba04924a2925e1d8c19373b3bccef3,
tq 3 0xfa8140a4596adbae63d00c380a1d76d81202042451575d749439a23bccef3,
tq 3 0x6a001ac221229a68ea886a00ec410414114ddd5290737f3bcd3d3,
tq 2 0xb242291eae8c8ac030458f2093edd1c0ead5c3bcdb30,
tq 1 0x10411e9caa88273912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit22 : plan22.spurDStamp 0 plan22.stop 277755373056303252030467492 :=
  Page.spurDStamp.diag pd22_0 (by decide +kernel)
def b22 : Book := ⟨plan22,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,421681374740916174646478040118752,443663901883923216,277755373056303252030467492,4400207565921925311864141094199⟩
theorem c22 : b22.Checked :=
  ⟨valid88021_64474,audit22.audit,flow6_ok.price (A:=1653988433) (B:=580000) (a:=6001) (b:=1) (R:=421681374740916174646478040118752) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=580000) (a:=11000) (b:=3) (R:=26401245395531551871184846565197) (by decide +kernel)).ge⟩
def plan23 : Page := ⟨88021,28892,580000,4,7,43612495,1042,46928,3078,49,4,1571,3827,14671⟩
private theorem pd23_0 : plan23.spurDiagStamped 0 21135 252092237100109706307469924 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x1db6db124208124921121108a05141864a6ddfb88)],
[(3142,0xedb6d8840924908205041044a0914516da7b7c)],
tq 1 0x1009ffb6db640908204924921205128a2916b1db723d2690dd8ef3,
tq 1 0x804eddb6d8904924828125028228949168bdaea1988c2664ef3,
tq 2 0x24844208924a2522924cb3b4731002013c76db6013d104921025025045145265dda4221eaf3bccef3,
tq 2 0x24940924a0912916988765c590040264edb64412102492492830ca625d979c64d23bccef3,
tq 2 0x5024924944964b4bb7b0f29802012df6db008124204941128b5e1d881a2af53bccef3,
tq 3 0x4a840940a251652c0eb9924030094bb6d8840204924244a589d7497f1183bccef3,
tq 3 0x106884112522943756480018048ddb6c4821008844a517d5a95b73b3bccef3,
tq 3 0xe21041065237e9ac700080475db600904124a47dd3712b9a23bccef3,
tq 3 0xbc002f825044e5f410b405db10a3c90103a9d0691b37f3bcd3d3,
tq 2 0x2390891f2dc2300700ddc8265cba8d2d5c3bcdb30,
tq 1 0x642303273912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit23 : plan23.spurDStamp 0 plan23.stop 252092237100109706307469924 :=
  Page.spurDStamp.diag pd23_0 (by decide +kernel)
def b23 : Book := ⟨plan23,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,413636189999836097722485964315008,443663901883923216,252092237100109706307469924,4260433831807977349070994846465⟩
theorem c23 : b23.Checked :=
  ⟨valid88021_64474,audit23.audit,flow6_ok.price (A:=1653988433) (B:=580000) (a:=6001) (b:=4) (R:=413636189999836097722485964315008) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=580000) (a:=11000) (b:=7) (R:=25562602990847864094425969078793) (by decide +kernel)).ge⟩
def plan24 : Page := ⟨88021,28892,580000,8,11,43592495,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd24_0 : plan24.spurDiagStamped 0 21135 229754176833797142027472476 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x3b6db6c5008840a0490890884484820912522d6fb6d)],
[(3142,0x3b6db6c4840924921028140a08861128a4d27b5c)],
tq 1 0x8050bdb6db028044204924224224a089489667da4a492690dd8ef3,
tq 1 0x40279edb6d82081210409249249412091635d9922588c2664ef3,
tq 2 0x940924a04a24a289657cf62a5f004026dedb6d820492102492112822525f9d8b1f5eaf3bccef3,
tq 2 0x121040a08925148a5a7d792a806013276db6c100820420820512895add7a1d24d23bccef3,
tq 2 0x140940941128b0a93ac826802012c76db6210081242082091551d649a2af53bccef3,
tq 3 0x224128128228a4d3d4821806012676db604201024224a4ddd499731183bccef3,
tq 3 0x770812504521ce928760080497db6d8041f7a041409445d2697b73b3bccef3,
tq 3 0xca4841066d39e860028047fdb6d9040e48081379cf694b9a23bccef3,
tq 3 0x980026908126e5984c00edb1008265cb58d737f3bcd3d3,
tq 2 0x7682771341d00700c3c51882d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit24 : plan24.spurDStamp 0 plan24.stop 229754176833797142027472476 :=
  Page.spurDStamp.diag pd24_0 (by decide +kernel)
def b24 : Book := ⟨plan24,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,402909277011729328490496529910016,443663901883923216,229754176833797142027472476,4120660097694029386277848598731⟩
theorem c24 : b24.Checked :=
  ⟨valid88021_64474,audit24.audit,flow6_ok.price (A:=1653988433) (B:=580000) (a:=6001) (b:=8) (R:=402909277011729328490496529910016) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=580000) (a:=11000) (b:=11) (R:=24723960586164176317667091592389) (by decide +kernel)).ge⟩
def plan25 : Page := ⟨88021,28892,480000,12,16,43567495,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd25_0 : plan25.spurDiagStamped 0 21135 219340324374257816738605200 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0x76db6db204924205024908908224225044a2522d8bb73)],
[(3142,0x76db6db124204924841024940928225048a2d3bb61)],
tq 1 0x100a23b6db6d9024840924908205041125128a66fda626d2690dd8ef3,
tq 1 0x1009f3b6db6d82042081211050282249452635d98a3d88c2664ef3,
tq 2 0x4921121124944948a4bd3b102f802013876db6d892102110492492504835efd88a01eaf3bccef3,
tq 2 0x24208221128945258fd73290060130f6db6c4124124840924a08a597d749d24d23bccef3,
tq 2 0x92422112824528fead1240300983b6db604842aba049210449527d5b1ceaf53bccef3,
tq 3 0xfa49249283291ba711f0020124f6db6c02009210249499d3a1731183bccef3,
tq 3 0xd64908928f37430cc0500923b6db6082ef2412093ddd0e16f73b3bccef3,
tq 3 0x2982822c5cce14006011cf6db6043572402dbcd19339a23bccef3,
tq 3 0x40001050163c7c08001db6015c0181c7f8eb37f3bcd3d3,
tq 2 0x10000780383ed5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit25 : plan25.spurDStamp 0 plan25.stop 219340324374257816738605200 :=
  Page.spurDStamp.diag pd25_0 (by decide +kernel)
def b25 : Book := ⟨plan25,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,319016311784322064956011337105024,443663901883923216,219340324374257816738605200,3169212263412389901069346689064⟩
theorem c25 : b25.Checked :=
  ⟨valid88021_64474,audit25.audit,flow6_ok.price (A:=1653988433) (B:=480000) (a:=6001) (b:=12) (R:=319016311784322064956011337105024) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=480000) (a:=11000) (b:=16) (R:=19015273580474339406416080134384) (by decide +kernel)).ge⟩
def plan26 : Page := ⟨88021,28892,350000,17,21,43542495,1042,46928,3078,59,4,1571,3827,14671⟩
private theorem pd26_0 : plan26.spurDiagStamped 0 21135 192439486564548974453562780 :=
  Page.spurDiagStamped.spurPackT101 1571 [[(1571,0xedb6db6d8924841024844205024a04a08925128a4d97b75)],
[(3142,0x1db6db6d8208121040924908841044241128a2d3bb61)],
tq 1 0x80511db6db6d88409248281089082089250618667da4a792690dd8ef3,
tq 1 0x1009f3b6db6d8840841024205025028928a625d9523d88c2664ef3,
tq 2 0x24908841124a0c3252e4ec08b800804f1db6db6d80df4412412484104104895cfd81a39eaf3bccef3,
tq 2 0x4921121128309255bd6794001009a7b6db6d8824843a3a20924860a565d691fe4d23bccef3,
tq 2 0x10492492522532f51c440040252edb6db10490102104104d7d48996af53bccef3,
tq 3 0x87039d121141206e8d8860080487db6db604040124241dd1c95b1183bccef3,
tq 3 0x2c9050460f9bc16002012576db6d8047419b904131dce098373b3bccef3,
tq 3 0x1049191c843a0380461db6db6218b81b1c8a91b9a23bccef3,
tq 3 0x30000c81a06003b6d81286f37f3bcd3d3,
tq 2 0x40001806d5c3bcdb30,
tq 1 0x180673912ae28e,
[(8470,0x1)]] (by decide +kernel)
theorem audit26 : plan26.spurDStamp 0 plan26.stop 192439486564548974453562780 :=
  Page.spurDStamp.diag pd26_0 (by decide +kernel)
def b26 : Book := ⟨plan26,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,210491802638097960822780058178784,443663901883923216,192439486564548974453562780,1984745229138989056345724049396⟩
theorem c26 : b26.Checked :=
  ⟨valid88021_64474,audit26.audit,flow6_ok.price (A:=1653988433) (B:=350000) (a:=6001) (b:=17) (R:=210491802638097960822780058178784) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=350000) (a:=11000) (b:=21) (R:=11908471374833934338074344296379) (by decide +kernel)).ge⟩
def plan27 : Page := ⟨88021,28892,360000,22,24,43527495,1042,46928,3078,59,4,1397,3520,14671⟩
private theorem pd27_0 : plan27.spurDiagStamped 0 21135 229333590051269590400541696 :=
  Page.spurDiagStamped.spurPackT101 1397 [[(1397,0x1db6db6d8204924208124921041041028844a0894514dcbb81)],
[(2794,0x1db6db6d8a01108124908204924924940a24a2520d7fb71)],
tq 1 0x8052fdb6db6d88281088281088410282082282418693daeaa905f0a7cdc0,
tq 1 0x80511db6db6d8844124204924841041045048365fda22795d42050dc0,
tq 1 0x1009f3b6db6d8908120a04208140928861261dd9323db493624dc0,
tq 2 0x24924224925125230fc3b009b7b6db6d882420420490820822515cbd80a0e0be3700dc0,
tq 2 0x49242211282451559d67278060130f6db6db0241210082049289563d689d26333700dc0,
tq 3 0x44a0492820c249a7a9122002012976db6db20412084092494dfd4a1a2ba83700dc0,
tq 3 0x1c4205044a421d1e360140246edb6db0241041210431d2196711d3700dc0,
tq 3 0x5f01124998e7405e00804b1db6db6c42bf24717450ba349cea9bb6923700dc0,
tq 4 0x8c002390479726a230040236edb6db023e40205c9e127a4b3700dc0,
tq 3 0x35011c2c8680103c0c0776db603fc320b34d63701105,
tq 2 0x60100400032f613701791,
tq 1 0x18069ec2f3de1d,
[(9335,0x1)],
[(7938,0x1)]] (by decide +kernel)
theorem audit27 : plan27.spurDStamp 0 plan27.stop 229333590051269590400541696 :=
  Page.spurDStamp.diag pd27_0 (by decide +kernel)
def b27 : Book := ⟨plan27,x88021_64474,4818,1653988433,6001,11000,1026,667,0,930,204399766626894548713042841012544,443663901883923216,229333590051269590400541696,1957587995217448537422571273596⟩
theorem c27 : b27.Checked :=
  ⟨valid88021_64474,audit27.audit,flow6_ok.price (A:=1653988433) (B:=360000) (a:=6001) (b:=22) (R:=204399766626894548713042841012544) (by decide +kernel),
  tail88021,by decide +kernel,
  le_trans (by decide +kernel) (yield6_ok.price (A:=1653988433) (B:=360000) (a:=11000) (b:=24) (R:=11745527971304691224535427641576) (by decide +kernel)).ge⟩
theorem schedule : Lane 1026 1042 667 0 :=
  ⟨(Row.extend 12 (Row.extend 6 (Row.extend 3 (Row.single c0) (Row.single c1)) (Row.extend 9 (Row.single c2) (Row.single c3))) (Row.extend 19 (Row.extend 15 (Row.single c4) (Row.single c5)) (Row.extend 23 (Row.single c6) (Row.single c7)))),
    (Row.extend 12 (Row.extend 6 (Row.extend 3 (Row.single c8) (Row.single c9)) (Row.extend 9 (Row.single c10) (Row.single c11))) (Row.extend 19 (Row.extend 15 (Row.single c12) (Row.single c13)) (Row.extend 23 (Row.single c14) (Row.single c15)))),
    (Row.extend 11 (Row.extend 3 (Row.single c16) (Row.extend 6 (Row.single c17) (Row.single c18))) (Row.extend 15 (Row.single c19) (Row.extend 21 (Row.single c20) (Row.single c21)))),
    (Row.extend 11 (Row.extend 3 (Row.single c22) (Row.extend 7 (Row.single c23) (Row.single c24))) (Row.extend 16 (Row.single c25) (Row.extend 21 (Row.single c26) (Row.single c27))))⟩
end Iris71.Geo.Radial.Sextic.Wide.Catalog

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h m : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem six7117 (hl : 1026 ≤ h) (hu : h ≤ 1042) (low : 667 ≤ m) (far : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he24 : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧
      h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (sharp : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Sextic.Catalog.Price6 g s U₀ h m := by
  have he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧
      h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h := by omega
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  by_cases hor : Wide.Orthogonal F H
  · exact Wide.Catalog.Lane.price hor Wide.Catalog.schedule hl hu low far hx hy ha ha' hb hb' on₀
      (samples72 ch agree he (by omega) (by omega) hs) (weight_nn72 h) (weight_ceiling (by omega))
      hs ch agree he sharp law graph light (weight_rate h).le
  have narrow := Wide.Catalog.small_price hor (by omega) (by omega) hx hy ha' hb' on₀ hs ch agree he24 law graph light
  refine lt_of_lt_of_le narrow (Nat.mul_le_mul_right _ ?_)
  unfold Catalog.charge
  split_ifs <;> omega
end Iris71.Geo.Radial.Sextic

