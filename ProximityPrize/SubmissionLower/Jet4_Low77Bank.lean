import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Jet4_Low77Coeff
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_Rank

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low
open MvPolynomial

variable {σ : Type*}

/-- Monomial order refining a nonnegative integer weight, with any monomial
order breaking ties. Graphing both coordinates keeps the comparison injective
even when a variable has zero weight. -/
noncomputable def weightOrder (w : σ → ℕ) (m : MonomialOrder σ) : MonomialOrder σ :=
  let h : (σ →₀ ℕ) →+ ℕ ×ₗ m.syn :=
    (toLexAddEquiv _).toAddMonoidHom.comp ((Finsupp.weight w).prod m.toSyn.toAddMonoidHom)
  let e := AddEquiv.ofLeftInverse' h (g := fun a => m.toSyn.symm (ofLex a).2)
    (fun x => m.toSyn.symm_apply_apply x)
  { syn := AddMonoidHom.mrange h
    toSyn := e
    toSyn_monotone := by
      intro a b hab
      change toLex (Finsupp.weight w a,m.toSyn a) ≤ toLex (Finsupp.weight w b,m.toSyn b)
      rw [Prod.Lex.toLex_le_toLex]
      have hw : Finsupp.weight w a ≤ Finsupp.weight w b := by
        conv_rhs => rw [← tsub_add_cancel_of_le hab, map_add]
        exact Nat.le_add_left _ _
      rcases hw.lt_or_eq with hl | he
      · exact Or.inl hl
      · exact Or.inr ⟨he,m.toSyn_monotone hab⟩ }

theorem weight_degree (w : σ → ℕ) (m : MonomialOrder σ) {k : Type*} [Field k]
    (f : MvPolynomial σ k) : Finsupp.weight w ((weightOrder w m).degree f) = f.weightedTotalDegree w := by
  by_cases hf : f = 0
  · simp [hf, weightedTotalDegree_zero]
  apply le_antisymm (le_weightedTotalDegree w ((weightOrder w m).degree_mem_support hf))
  apply Finset.sup_le
  intro x hx
  have h := (weightOrder w m).le_degree hx
  change toLex (Finsupp.weight w x, m.toSyn x) ≤ toLex (Finsupp.weight w ((weightOrder w m).degree f), m.toSyn ((weightOrder w m).degree f)) at h
  exact (Prod.Lex.toLex_le_toLex.mp h).elim (fun h => h.le) (fun h => h.1.le)


theorem weight_mul (w : σ → ℕ) (m : MonomialOrder σ) {k : Type*} [Field k]
    {a b : MvPolynomial σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w := by
  rw [← weight_degree w m, (weightOrder w m).degree_mul ha hb, map_add,
    weight_degree, weight_degree]

theorem weight_pow (w : σ → ℕ) (m : MonomialOrder σ) {k : Type*} [Field k]
    {a : MvPolynomial σ k} (ha : a ≠ 0) (s : ℕ) :
    (a^s).weightedTotalDegree w = s * a.weightedTotalDegree w := by
  induction s with
  | zero => simp [MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]
  | succ s ih => rw [pow_succ, weight_mul w m (pow_ne_zero _ ha) ha, ih, Nat.succ_mul]

end Koala6977.Low

set_option autoImplicit false

namespace Koala6977.Low

open MvPolynomial
open scoped Polynomial

variable {σ k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Pick one leading-term order for each last-variable slice. After dividing
its leading coefficient by the prescribed common factor, only the displayed
quotient exponents need coefficient coordinates. -/
theorem finrank_slices (e : A ≃ₐ[k] Polynomial (MvPolynomial σ k)) (V : Submodule k A)
    (T : ℕ) (top : ∀ f ∈ V, (e f).natDegree ≤ T)
    (ord : Fin (T+1) → MonomialOrder σ) (D : Fin (T+1) → MvPolynomial σ k)
    (S : Fin (T+1) → Finset (σ →₀ ℕ))
    (hdiv : ∀ f ∈ V, f ≠ 0 → ∀ t : Fin (T+1), (e f).natDegree = t.val →
      D t ∣ (e f).leadingCoeff)
    (hS : ∀ f ∈ V, f ≠ 0 → ∀ t : Fin (T+1), (e f).natDegree = t.val →
      ∀ q : MvPolynomial σ k, (e f).leadingCoeff = D t * q → (ord t).degree q ∈ S t) :
    Module.finrank k V ≤ ∑ t, (S t).card := by
  classical
  let coord (t : Fin (T+1)) (n : σ →₀ ℕ) : V →ₗ[k] k :=
    (MvPolynomial.lcoeff k ((ord t).degree (D t) + n)).comp
      (((Polynomial.lcoeff (MvPolynomial σ k) t.val).restrictScalars k).comp
        (e.toLinearMap.comp V.subtype))
  let ev : V →ₗ[k] ((i : (t : Fin (T+1)) × ↥(S t)) → k) :=
    LinearMap.pi fun i => coord i.1 i.2.val
  have hinj : Function.Injective ev := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hzero
    by_contra hne
    have hx : (x : A) ≠ 0 := fun h => hne (Subtype.ext h)
    let t : Fin (T+1) := ⟨(e (x : A)).natDegree, Nat.lt_succ_of_le (top _ x.2)⟩
    obtain ⟨q,hq⟩ := hdiv x x.2 hx t rfl
    have hLC : (e (x : A)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hx)
    have hD : D t ≠ 0 := fun h => hLC (by rw [hq,h,zero_mul])
    have hq0 : q ≠ 0 := fun h => hLC (by rw [hq,h,mul_zero])
    let idx : (t : Fin (T+1)) × ↥(S t) := ⟨t,(ord t).degree q,hS x x.2 hx t rfl q hq⟩
    have h := congrFun hzero idx
    change ((e (x : A)).coeff t.val).coeff ((ord t).degree (D t) + (ord t).degree q) = 0 at h
    change (e (x : A)).leadingCoeff.coeff _ = 0 at h
    rw [hq, ← (ord t).degree_mul hD hq0] at h
    exact (ord t).coeff_degree_ne_zero_iff.mpr (mul_ne_zero hD hq0) h
  have bound := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_coe] using bound

end Koala6977.Low
namespace Koala6977.Low.Bank

open Koala6977.Low.Last MvPolynomial

abbrev E3 := Fin 3 →₀ ℕ
abbrev E4 := Fin 4 →₀ ℕ

noncomputable def join (t : ℕ) (v : E3) : E4 :=
  Finsupp.equivMapDomain (finSuccEquivLast (n := 3)).symm (v.optionElim t)

@[simp] theorem join_cast (t : ℕ) (v : E3) (i : Fin 3) :
    join t v i.castSucc = v i := by
  rw [join, Finsupp.equivMapDomain_symm_apply, finSuccEquivLast_castSucc]
  simp

@[simp] theorem join_last (t : ℕ) (v : E3) : join t v 3 = t := by
  change join t v (Fin.last 3) = t
  rw [join, Finsupp.equivMapDomain_symm_apply, finSuccEquivLast_last]
  simp

theorem coeff_pres {k : Type*} [Field k] (f : Row k) (t : ℕ) (v : E3) :
    ((pres f).coeff t).coeff v = f.coeff (join t v) := by
  rw [pres, AlgEquiv.trans_apply, optionEquivLeft_coeff_coeff, renameEquiv_apply]
  convert coeff_rename_mapDomain (finSuccEquivLast (n := 3)) (finSuccEquivLast (n := 3)).injective f (join t v) using 2
  ext a
  simp [join,Finsupp.mapDomain_equiv_apply]

/-- Inverse form of the taper. The degree-28799 interval is present at every allowed index. -/
def maxTotal (d : ℕ) := min 32160 (max 28799 ((1041100 - 25*d)/26))

theorem inv_taper {x d : ℕ} (hB : x ≤ 32160) (hJ : d ≤ 13920) :
    d ≤ (if x < 28800 then 13920 else (1041100-26*x)/25) ↔ x ≤ maxTotal d := by
  unfold maxTotal
  split_ifs <;> omega

def tot (m : E3) := m 0 + m 1 + m 2
def idx (m : E3) := m 1 + 2*m 2
def dep (m : E3) := m 1 + m 2

abbrev wB : Fin 3 → ℕ := fun _ => 1
abbrev wJ : Fin 3 → ℕ := fun i => i.val
abbrev wD : Fin 3 → ℕ := ![0,1,1]

theorem weights (m : E3) :
    m.weight wB = tot m ∧ m.weight wJ = idx m ∧ m.weight wD = dep m := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, wB,wJ,wD,tot,idx,dep]
  omega

def Physical (m : E4) : Prop :=
  m.weight (1 : Fin 4 → ℕ) ≤ 32160 ∧ m.weight (fun i => i.val) ≤ 13920 ∧
    m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤
      (if m.weight (1 : Fin 4 → ℕ) < 28800 then 13920 else (1041100-26*m.weight (1 : Fin 4 → ℕ))/25)

theorem physical_slice {t : ℕ} {m : E3} (hm : Physical (join t m)) :
    tot m+t ≤ 32160 ∧ idx m+3*t ≤ 13920 ∧ t ≤ 4320 ∧
      dep m+t ≤ 13920 ∧ tot m+t ≤ maxTotal (dep m+t) := by
  have h0 : join t m 0 = m 0 := join_cast t m 0
  have h1 : join t m 1 = m 1 := join_cast t m 1
  have h2 : join t m 2 = m 2 := join_cast t m 2
  have hB : (join t m).weight (1 : Fin 4 → ℕ) = tot m+t := by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four,h0,h1,h2,tot]
  have hJ : (join t m).weight (fun i => i.val) = idx m+3*t := by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four,h0,h1,h2,idx]
    omega
  obtain ⟨hb,hj,ht,hd⟩ := hm
  simp only [hB,hJ,h1,h2,join_last] at *
  have hu : dep m+t ≤ 13920 := by unfold dep; unfold idx at hj; omega
  exact ⟨hb,hj,ht,hu,(inv_taper hb hu).mp hd⟩


theorem maxTotal_antitone : Antitone maxTotal := by
  intro a b hab
  unfold maxTotal
  omega

/-- Four tests on the quotient exponent, written using additive charges so
that a negative available budget gives the empty set. -/
def Fits (off qs bs js : ℕ) (m : E3) : Prop :=
  dep m+off ≤ 13920 ∧ tot m+bs ≤ 32160 ∧ idx m+js ≤ 13920 ∧
    tot m+qs ≤ maxTotal (dep m+off)

theorem quotient_fits {k : Type*} [Field k] (m : MonomialOrder (Fin 3))
    {a q : Coeff k} (ha : a ≠ 0) (hq : q ≠ 0) {t off qs bs js : ℕ}
    (phys : ∀ n ∈ (a*q).support, Physical (join t n))
    (hb : bs ≤ t+a.weightedTotalDegree wB) (hj : js ≤ 3*t+a.weightedTotalDegree wJ)
    (ho : off ≤ t+dep (m.degree a)) (hs : qs ≤ t+tot (m.degree a)) :
    Fits off qs bs js (m.degree q) := by
  let c := a*q
  have hc : c ≠ 0 := mul_ne_zero ha hq
  have hB := (physical_slice (phys _ ((weightOrder wB m).degree_mem_support hc))).1
  have hJ := (physical_slice (phys _ ((weightOrder wJ m).degree_mem_support hc))).2.1
  rw [← (weights _).1, weight_degree, weight_mul wB m ha hq] at hB
  rw [← (weights _).2.1, weight_degree, weight_mul wJ m ha hq] at hJ
  have hbq := le_weightedTotalDegree wB (m.degree_mem_support hq)
  have hjq := le_weightedTotalDegree wJ (m.degree_mem_support hq)
  rw [(weights _).1] at hbq
  rw [(weights _).2.1] at hjq
  have hd := (physical_slice (phys _ (m.degree_mem_support hc))).2.2.2
  rw [m.degree_mul ha hq] at hd
  have addB : tot (m.degree a + m.degree q) = tot (m.degree a) + tot (m.degree q) := by
    simp only [← (weights _).1, map_add]
  have addD : dep (m.degree a + m.degree q) = dep (m.degree a) + dep (m.degree q) := by
    simp only [← (weights _).2.2, map_add]
  rw [addB,addD] at hd
  have hanti := maxTotal_antitone (show dep (m.degree q)+off ≤ dep (m.degree a)+dep (m.degree q)+t by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

noncomputable abbrev tie : MonomialOrder (Fin 3) := MonomialOrder.lex

/-- A monomial of largest differentiated-variable degree has at least half
the largest index, rounded up before taking any power of the divisor. -/
theorem dep_lower {k : Type*} [Field k] {a : Coeff k} (ha : a ≠ 0) :
    (a.weightedTotalDegree wJ + 1)/2 ≤ a.weightedTotalDegree wD := by
  let n := (weightOrder wJ tie).degree a
  have he : idx n = a.weightedTotalDegree wJ := ((weights n).2.1).symm.trans (weight_degree wJ tie a)
  have hu := le_weightedTotalDegree wD ((weightOrder wJ tie).degree_mem_support ha)
  change Finsupp.weight wD n ≤ _ at hu
  rw [(weights n).2.2] at hu
  have hx : idx n ≤ 2*dep n := by unfold idx dep; omega
  omega

def offset (byDep : Bool) (t s j : ℕ) := if byDep then t+s*((j+1)/2) else t
def shift (byDep : Bool) (t s b j : ℕ) := if byDep then t+s*((j+1)/2) else t+s*b
noncomputable def sliceOrd (byDep : Bool) := weightOrder (if byDep then wD else wB) tie

theorem power_quotient_fits {k : Type*} [Field k] {a q : Coeff k}
    (ha : a ≠ 0) (hq : q ≠ 0) (t s b j : ℕ) (byDep : Bool)
    (hb : b ≤ a.weightedTotalDegree wB) (hj : j ≤ a.weightedTotalDegree wJ)
    (phys : ∀ n ∈ (a^s*q).support, Physical (join t n)) :
    Fits (offset byDep t s j) (shift byDep t s b j) (t+s*b) (3*t+s*j) ((sliceOrd byDep).degree q) := by
  apply quotient_fits _ (pow_ne_zero s ha) hq phys
  · rw [weight_pow wB tie ha]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  · rw [weight_pow wJ tie ha]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _
  all_goals
    cases byDep <;> simp only [offset,shift,sliceOrd,Bool.false_eq_true,↓reduceIte,
      MonomialOrder.degree_pow, ← (weights _).2.2, ← (weights _).1, map_nsmul, nsmul_eq_mul]
  · omega
  · rw [weight_degree]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.div_le_div_right (Nat.add_le_add_right hj 1)).trans (dep_lower ha))) _
  · rw [weight_degree]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  · have hd : dep ((weightOrder wD tie).degree a) ≤ tot ((weightOrder wD tie).degree a) := by
      unfold dep tot; omega
    rw [← (weights _).2.2,weight_degree,← (weights _).1] at hd
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (((Nat.div_le_div_right (Nat.add_le_add_right hj 1)).trans (dep_lower ha)).trans hd)) _


def zLength (js d : ℕ) := min (d+1) (13921-(js+d))
def xLength (off qs bs d : ℕ) :=
  min (32161-(bs+d)) (maxTotal (off+d)+1-(qs+d))

def countSlice (off qs bs js : ℕ) :=
  ∑ d ∈ Finset.range (13921-off), zLength js d * xLength off qs bs d

private def grid (off qs bs js : ℕ) : Finset ((_d : ℕ) × (ℕ × ℕ)) :=
  (Finset.range (13921-off)).sigma fun d =>
    (Finset.range (zLength js d)).product (Finset.range (xLength off qs bs d))

private noncomputable def decode (p : (_d : ℕ) × (ℕ × ℕ)) : E3 :=
  Finsupp.equivFunOnFinite.symm ![p.2.2,p.1-p.2.1,p.2.1]

noncomputable def allowed (off qs bs js : ℕ) := (grid off qs bs js).image decode

theorem allowed_of_fits {off qs bs js : ℕ} {v : E3} (hv : Fits off qs bs js v) :
    v ∈ allowed off qs bs js := by
  have ⟨hd,hb,hj,ht⟩ := hv
  apply Finset.mem_image.mpr
  refine ⟨⟨dep v,v 2,v 0⟩,?_,?_⟩
  · apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_range.mpr
      change dep v < 13921-off
      omega
    · apply Finset.mem_product.mpr
      change v 2 ∈ Finset.range (zLength js (dep v)) ∧ v 0 ∈ Finset.range (xLength off qs bs (dep v))
      simp only [Finset.mem_range,zLength,xLength]
      rw [Nat.add_comm off]
      unfold tot idx dep at *
      omega
  · ext i
    fin_cases i <;> simp [decode,dep]

theorem card_allowed_le (off qs bs js : ℕ) : (allowed off qs bs js).card ≤ countSlice off qs bs js := by
  exact Finset.card_image_le.trans (le_of_eq (by simp [grid,countSlice,Finset.card_sigma]))

/-- End-to-end numerical rank interface. Either monomial order may be chosen
independently at each last-variable degree. -/
theorem rank_bound {k : Type*} [Field k] (V : Submodule k (Row k))
    (phys : ∀ f ∈ V, ∀ n ∈ f.support, Physical n)
    (a : Coeff k) (ha : a ≠ 0) (r b j : ℕ)
    (hb : b ≤ a.weightedTotalDegree wB) (hj : j ≤ a.weightedTotalDegree wJ)
    (hdiv : ∀ f ∈ V, f ≠ 0 → a^(r-f.degreeOf 3) ∣ (pres f).leadingCoeff)
    (byDep : Fin 4321 → Bool) :
    Module.finrank k V ≤ ∑ t : Fin 4321,
      let s := r-t.val
      countSlice (offset (byDep t) t s j) (shift (byDep t) t s b j) (t.val+s*b) (3*t.val+s*j) := by
  classical
  let sel (t : Fin 4321) :=
    allowed (offset (byDep t) t (r-t.val) j) (shift (byDep t) t (r-t.val) b j)
      (t.val+(r-t.val)*b) (3*t.val+(r-t.val)*j)
  apply le_trans (finrank_slices pres V 4320 (fun f hf => by
    rw [pres_degree,degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (phys f hf m hm).2.2.1)
    (fun t => sliceOrd (byDep t)) (fun t => a^(r-t.val)) sel ?_ ?_)
  · exact Finset.sum_le_sum fun t _ => card_allowed_le _ _ _ _
  · intro f hf hf0 t ht
    simpa [← ht] using hdiv f hf hf0
  · intro f hf hf0 t ht q hq
    have hnv : (pres f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hf0)
    have hq0 : q ≠ 0 := fun h => hnv (by rw [hq,h,mul_zero])
    apply allowed_of_fits
    apply power_quotient_fits ha hq0 _ _ _ _ _ hb hj
    intro n hn
    apply phys f hf
    rw [MvPolynomial.mem_support_iff,← coeff_pres f t.val,← ht,Polynomial.coeff_natDegree,hq]
    exact MvPolynomial.mem_support_iff.mp hn

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank

open MvPolynomial Finset
open Koala6978.Jet4.Subcase2bCore

/-- Grid entries are indexed by differentiated degree, the second-coordinate
exponent, and the zeroth-coordinate exponent. -/
private theorem grid_spec {off qs bs js : ℕ} {x : (_d : ℕ) × (ℕ × ℕ)}
    (hx : x ∈ grid off qs bs js) :
    x.1 < 13921-off ∧ x.2.1 < zLength js x.1 ∧ x.2.2 < xLength off qs bs x.1 := by
  obtain ⟨hd,ha⟩ := mem_sigma.mp hx
  obtain ⟨hz,hq⟩ := mem_product.mp ha
  exact ⟨mem_range.mp hd,mem_range.mp hz,mem_range.mp hq⟩

private def encode (v : E3) : (_d : ℕ) × (ℕ × ℕ) := ⟨dep v,v 2,v 0⟩

private theorem decode_coords (x : (_d : ℕ) × (ℕ × ℕ)) :
    decode x 0=x.2.2 ∧ decode x 1=x.1-x.2.1 ∧ decode x 2=x.2.1 := by
  simp [decode]

private theorem encode_decode {off qs bs js : ℕ} {x : (_d : ℕ) × (ℕ × ℕ)}
    (hx : x ∈ grid off qs bs js) : encode (decode x) = x := by
  obtain ⟨hd,hz,hq⟩ := grid_spec hx
  have ⟨h0,h1,h2⟩ := decode_coords x
  have hz' : x.2.1 ≤ x.1 := by unfold zLength at hz; omega
  simp [encode,dep,h0,h1,h2,Nat.sub_add_cancel hz']

theorem card_allowed (off qs bs js : ℕ) : (allowed off qs bs js).card = countSlice off qs bs js := by
  unfold allowed
  rw [card_image_of_injOn]
  · simp [grid,countSlice,card_sigma]
  · intro p hp q hq h
    exact (encode_decode hp).symm.trans ((congrArg encode h).trans (encode_decode hq))

theorem fits_of_allowed {off qs bs js : ℕ} {v : E3} (hv : v ∈ allowed off qs bs js) :
    Fits off qs bs js v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hd,hz,hq⟩ := grid_spec hx
  have ⟨h0,h1,h2⟩ := decode_coords x
  unfold zLength at hz
  unfold xLength at hq
  have hz' : x.2.1 ≤ x.1 := by omega
  simp only [Fits,dep,idx,tot,h0,h1,h2,Nat.sub_add_cancel hz']
  rw [Nat.add_comm off] at hq
  omega

theorem countSlice_anti {o₁ o₂ q₁ q₂ b₁ b₂ j₁ j₂ : ℕ}
    (ho : o₁ ≤ o₂) (hq : q₁ ≤ q₂) (hb : b₁ ≤ b₂) (hj : j₁ ≤ j₂) :
    countSlice o₂ q₂ b₂ j₂ ≤ countSlice o₁ q₁ b₁ j₁ := by
  rw [← card_allowed,← card_allowed]
  apply card_le_card
  intro v hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits_of_allowed hv
  apply allowed_of_fits
  have hcap := maxTotal_antitone (show dep v+o₁ ≤ dep v+o₂ by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem join_weights (t : ℕ) (v : E3) :
    (join t v).weight (1 : Fin 4 → ℕ) = tot v+t ∧
    (join t v).weight (fun i : Fin 4 => i.val) = idx v+3*t ∧
    join t v 1+join t v 2+t=dep v+t := by
  have h0 : join t v 0 = v 0 := join_cast t v 0
  have h1 : join t v 1 = v 1 := join_cast t v 1
  have h2 : join t v 2 = v 2 := join_cast t v 2
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four,h0,h1,h2,tot,idx,dep]
  omega

theorem join_physical_of_box {t B J : ℕ} {v : E3} (hb : B ≤ 32160) (hj : J ≤ 13920)
    (ht : t ≤ 4320) (hv : v ∈ allowed t t (32160-B+t) (13920-J+3*t)) :
    Physical (join t v) ∧ join t v ∈ Box4Support B J 4320 := by
  have ⟨h₁,h₂,h₃,h₄⟩ := fits_of_allowed hv
  have ⟨hwB,hwJ,hwD⟩ := join_weights t v
  have hhB : tot v+t ≤ B := by omega
  have hhJ : idx v+3*t ≤ J := by omega
  constructor
  · unfold Physical
    rw [hwB,hwJ,join_last,hwD]
    exact ⟨hhB.trans hb,hhJ.trans hj,ht,(inv_taper (hhB.trans hb) h₁).mpr h₄⟩
  · change (join t v).sum (fun _ n => n) ≤ B ∧ (join t v).sum (fun i n => i.val*n) ≤ J ∧ _ ≤ _
    have wb : (join t v).sum (fun _ n => n) = (join t v).weight (1 : Fin 4 → ℕ) := by
      simp [Finsupp.weight_apply,Finsupp.sum_fintype]
    have wj : (join t v).sum (fun i n => i.val*n) = (join t v).weight (fun i : Fin 4 => i.val) := by
      simp [Finsupp.weight_apply,Finsupp.sum_fintype,mul_comm]
    rw [wb,wj,hwB,hwJ,join_last]
    exact ⟨hhB,hhJ,ht⟩

noncomputable def deleted (ts : Finset ℕ) (B J : ℕ) : Finset E4 :=
  (ts.sigma fun t => allowed t t (32160-B+t) (13920-J+3*t)).image (fun p => join p.1 p.2)

theorem deleted_card (ts : Finset ℕ) (B J : ℕ) :
    (deleted ts B J).card = ∑ t ∈ ts, countSlice t t (32160-B+t) (13920-J+3*t) := by
  unfold deleted
  rw [card_image_of_injOn]
  · simp only [card_sigma,card_allowed]
  · rintro ⟨u,x⟩ _ ⟨v,y⟩ _ h
    have huv : u=v := by simpa using congrArg (fun p : E4 => p 3) h
    subst v
    have hxy : x=y := by ext i; simpa using congrArg (fun p : E4 => p i.castSucc) h
    subst y
    rfl

theorem deleted_spec {ts : Finset ℕ} {B J : ℕ} (hb : B ≤ 32160) (hj : J ≤ 13920)
    (ht : ∀ t ∈ ts, t ≤ 4320) {n : E4} (hn : n ∈ deleted ts B J) :
    Physical n ∧ n ∈ Box4Support B J 4320 ∧ n 3 ∈ ts := by
  obtain ⟨⟨t,v⟩,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨hts,hv⟩ := mem_sigma.mp hp
  obtain ⟨hphys,hbox⟩ := join_physical_of_box hb hj (ht t hts) hv
  exact ⟨hphys,hbox,by simpa using hts⟩

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank

open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Row4Bank24000

noncomputable def firstThree (n : E4) : E3 :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => n i.castSucc)

theorem join_firstThree (n : E4) : join (n 3) (firstThree n) = n := by
  ext i
  induction i using Fin.lastCases with
  | last => exact join_last _ _
  | cast i => exact join_cast _ _ i

theorem deleted_all_at (ts : Finset ℕ) (hts : ∀ t ∈ ts, t ≤ 4320) :
    deleted ts 32160 13920 = jetColumns24000.filter (fun n => n 3 ∈ ts) := by
  ext n
  constructor
  · intro hn
    have ⟨hp,_,ht⟩ := deleted_spec (by decide) (by decide) hts hn
    exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hp,ht⟩
  · intro hn
    have ⟨hcol,ht⟩ := mem_filter.mp hn
    have hphys : Physical n := jetExponents24000_finite.mem_toFinset.mp hcol
    have h := physical_slice ((join_firstThree n).symm ▸ hphys)
    apply mem_image.mpr
    refine ⟨⟨n 3,firstThree n⟩,mem_sigma.mpr ⟨ht,?_⟩,join_firstThree n⟩
    apply allowed_of_fits
    simpa only [Fits,Nat.sub_self,Nat.zero_add] using
      And.intro h.2.2.2.1 (And.intro h.1 (And.intro h.2.1 h.2.2.2.2))

def fullSlice (t : Nat) := countSlice t t t (3*t)

theorem full_card : (∑ t ∈ range 4321, fullSlice t) = 1911342284634230 := by
  have h := deleted_card (range 4321) 32160 13920
  rw [deleted_all_at _ (fun t ht => by have := mem_range.mp ht; omega)] at h
  have hf : jetColumns24000.filter (fun n => n 3 ∈ range 4321) = jetColumns24000 := by
    apply filter_true_of_mem
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (jetExponents24000_finite.mem_toFinset.mp hn).2.2.1)
  rw [hf,jetColumns24000_card] at h
  simpa [fullSlice] using h.symm

/-- Reachable initial total-degree and index boxes for the physical low prefix. -/
theorem full_low_card {r : Nat} (hr : r ≤ 4321) :
    (∑ t ∈ range r, fullSlice t) = (jetColumns24000.filter (fun n => n 3 < r)).card := by
  have h := deleted_card (range r) 32160 13920
  rw [deleted_all_at _ (by intro t ht;have := mem_range.mp ht;omega)] at h
  simpa [fullSlice] using h.symm

theorem Ico_full_complement {r : Nat} (hr : r ≤ 4321) :
    (∑ t ∈ Ico r 4321, fullSlice t) =
    1911342284634230 - (jetColumns24000.filter (fun n => n 3 < r)).card := by
  have h := sum_range_add_sum_Ico fullSlice hr
  rw [full_card,full_low_card hr] at h
  omega

end Koala6977.Low.Bank
